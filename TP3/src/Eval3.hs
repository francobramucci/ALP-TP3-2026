module Eval3
  ( eval
  , Env
  )
where

import           AST
import           Monads
import qualified Data.Map.Strict               as M
import           Data.Maybe
import           Data.Strict.Tuple
import           Control.Monad                  ( liftM
                                                , ap
                                                )
import           PPLis                          ( renderComm
                                                , renderExp
                                                )

-- Entornos
type Env = M.Map Variable Int

-- Entorno nulo
initEnv :: Env
initEnv = M.empty

-- Ejercicio 3.a: Proponer una nueva mónada que
-- lleve una traza de ejecución (además de manejar errores y estado).
-- y dar su instancia de mónada. Llamarla |StateErrorTrace|.
newtype StateErrorTrace a =
  StateErrorTrace { runStateErrorTrace :: Env -> Either Error (Pair (Pair a Trace) Env) }

-- Trace es una String y Haskell ya implementa la instancia de Monoid para String.
instance Monad StateErrorTrace where
  return x = StateErrorTrace (\s -> Right ((x :!: mempty) :!: s))
  m >>= f = StateErrorTrace (\s ->
    case runStateErrorTrace m s of
      Right ((v :!: t) :!: s') ->
        case runStateErrorTrace (f v) s' of
          Right ((v' :!: t') :!: s'') -> Right ((v' :!: mappend t t') :!: s'')
          Left err                    -> Left err
      Left err -> Left err)

instance Functor StateErrorTrace where
  fmap = liftM

instance Applicative StateErrorTrace where
  pure  = return
  (<*>) = ap

-- Ejercicio 3.c: Dar una instancia de MonadTrace para StateErrorTrace.
instance MonadTrace StateErrorTrace where
  store tr = StateErrorTrace (\s -> Right ((() :!: tr) :!: s))

-- Ejercicio 3.d: Dar una instancia de MonadError para StateErrorTrace.
instance MonadError StateErrorTrace where
  throw err = StateErrorTrace (\s -> Left err)

-- Ejercicio 3.e: Dar una instancia de MonadState para StateErrorTrace.
instance MonadState StateErrorTrace where
  lookfor k = StateErrorTrace (\s ->
    case M.lookup k s of
      Just v  -> Right ((v :!: mempty) :!: s)
      Nothing -> Left UndefVar)
  update k v = StateErrorTrace (\s -> Right ((() :!: mempty) :!: M.insert k v s))

-- Ejercicio 3.f: Implementar el evaluador utilizando la monada StateErrorTrace.
-- Evalua un programa en el estado nulo
eval :: Comm -> Either Error (Env, Trace)
eval p = case runStateErrorTrace (stepCommStar p) initEnv of
  Right ((_ :!: t) :!: s) -> Right (s, t)
  Left err                -> Left err

-- Evalua multiples pasos de un comando, hasta alcanzar un Skip
stepCommStar :: (MonadTrace m, MonadState m, MonadError m) => Comm -> m ()
stepCommStar Skip = return ()
stepCommStar c    = stepComm c >>= \c' -> stepCommStar c'

-- Evalua un paso de un comando
stepComm :: (MonadTrace m, MonadState m, MonadError m) => Comm -> m Comm
stepComm Skip = do
  store "Skip | "
  return Skip
stepComm (Let x e) = do
  v <- evalExp e
  update x v
  store ("Let " ++ x ++ " = " ++ show v ++ " | ")
  return Skip
stepComm (Seq Skip c1) = return c1
stepComm (Seq c0 c1) = do
  c0' <- stepComm c0
  return (Seq c0' c1)
stepComm (IfThenElse b c0 c1) = do
  v <- evalExp b
  let bs  = renderExp b
      c0s = renderComm c0
      c1s = renderComm c1
  store ("if " ++ bs ++ " then " ++ c0s ++ " else " ++ c1s ++ " | ")
  if v
    then do
      return c0
    else do
      return c1
stepComm (Repeat b c) = do
  store ("Repeat " ++ renderComm c ++ " until " ++ renderExp b ++ " | ")
  return (Seq c (IfThenElse b Skip (Repeat b c)))

-- Evalua una expresion
evalExp :: (MonadTrace m, MonadState m, MonadError m) => Exp a -> m a
evalExp (Const nv) = do
  store ("Se evaluo la constante " ++ show nv ++ " | ")
  return nv
evalExp (Var x) = do
  store ("Se busco la variable " ++ x ++ " | ")
  lookfor x
evalExp (UMinus e) = do
  x <- evalExp e
  store ("Se calculo el opuesto de " ++ show x ++ " | ")
  return (-x)
evalExp (Plus e0 e1)  = evalBinOp "+" e0 e1 (+)
evalExp (Minus e0 e1) = evalBinOp "-" e0 e1 (-)
evalExp (Times e0 e1) = evalBinOp "*" e0 e1 (*)
evalExp (Div e0 e1) = do
  v1 <- evalExp e1
  if v1 == 0
    then throw DivByZero
    else do
      v0 <- evalExp e0
      let res = div v0 v1
      store ("Se evaluo " ++ show v0 ++ " / " ++ show v1 ++ " = " ++ show res ++ " | ")
      return res
evalExp (VarInc x) = do
  old <- lookfor x
  let new = old + 1
  update x new
  store ("Se incremento la variable " ++ x ++ " a " ++ show new ++ " | ")
  return new
evalExp (VarDec x) = do
  old <- lookfor x
  let new = old - 1
  update x new
  store ("Se decremento la variable " ++ x ++ " a " ++ show new ++ " | ")
  return new
evalExp BTrue = do
  store "Se evaluo la constante True | "
  return True
evalExp BFalse = do
  store "Se evaluo la constante False | "
  return False
evalExp (Lt e0 e1)  = evalBinOp "<"  e0 e1 (<)
evalExp (Gt e0 e1)  = evalBinOp ">"  e0 e1 (>)
evalExp (Eq e0 e1)  = evalBinOp "==" e0 e1 (==)
evalExp (NEq e0 e1) = evalBinOp "!=" e0 e1 (/=)
evalExp (And p0 p1) = evalBinOp "&&" p0 p1 (&&)
evalExp (Or p0 p1)  = evalBinOp "||" p0 p1 (||)
evalExp (Not p) = do
  x <- evalExp p
  store ("Se calculo la negacion de " ++ show x ++ " | ")
  return (not x)

evalBinOp :: (MonadTrace m, MonadState m, MonadError m, Show a, Show b)
          => String -> Exp a -> Exp a -> (a -> a -> b) -> m b
evalBinOp opSym e0 e1 op = do
  v0 <- evalExp e0
  v1 <- evalExp e1
  let res = v0 `op` v1
  store ("Se evaluo " ++ show v0 ++ " " ++ opSym ++ " " ++ show v1 ++ " = " ++ show res ++ " | ")
  return res
