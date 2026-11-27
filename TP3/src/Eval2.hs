module Eval2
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

-- Entornos
type Env = M.Map Variable Int

-- Entorno nulo
initEnv :: Env
initEnv = M.empty

-- Mónada estado, con manejo de errores
newtype StateError a =
  StateError { runStateError :: Env -> Either Error (Pair a Env) }


-- Para calmar al GHC
instance Functor StateError where
  fmap = liftM

instance Applicative StateError where
  pure  = return
  (<*>) = ap

-- Ejercicio 2.a: Dar una instancia de Monad para StateError:
instance Monad StateError where
  return x = StateError (\s -> Right (x :!: s))
  m >>= f = StateError (\s -> case (runStateError m s) of
                                   Right (v :!: s') -> runStateError (f v) s'
                                   Left err         -> Left err
                       )

-- Ejercicio 2.b: Dar una instancia de MonadError para StateError:
instance MonadError StateError where
  throw err = StateError (\s -> Left err)

-- Ejercicio 2.c: Dar una instancia de MonadState para StateError:
instance MonadState StateError where
  lookfor k = StateError (\s -> case (M.lookup k s) of
                                     Just v -> Right (v :!: s)
                                     _      -> Left UndefVar
                         )
  update k v = StateError (\s -> Right (() :!: M.insert k v s))

-- Ejercicio 2.d: Implementar el evaluador utilizando la monada StateError.
-- Evalua un programa en el estado nulo
eval :: Comm -> Either Error Env
eval p = case (runStateError (stepCommStar p) initEnv) of
              Right (v :!: s) -> Right s
              Left err -> Left err

-- Evalua multiples pasos de un comando, hasta alcanzar un Skip
stepCommStar :: (MonadState m, MonadError m) => Comm -> m ()
stepCommStar Skip = return ()
stepCommStar c    = stepComm c >>= \c' -> stepCommStar c'

-- Evalua un paso de un comando
stepComm :: (MonadState m, MonadError m) => Comm -> m Comm
stepComm Skip = return Skip
stepComm (Let x e) = do v <- evalExp e
                        update x v
                        return Skip
stepComm (Seq Skip c1) = return c1
stepComm (Seq c0 c1) = do c0' <- stepComm c0
                          return (Seq c0' c1)
stepComm (IfThenElse b c0 c1) = do v <- evalExp b
                                   return (if v then c0 else c1)
stepComm (Repeat b c) = return (Seq c (IfThenElse b Skip (Repeat b c)))

-- Evalua una expresion
evalExp :: (MonadState m, MonadError m) => Exp a -> m a
evalExp (Const nv) = return nv;
evalExp (Var x) = lookfor x;
evalExp (UMinus e) = evalExp e >>= (\x -> return (-x))
evalExp (Plus e0 e1) = evalBinOp e0 e1 (+)
evalExp (Minus e0 e1) = evalBinOp e0 e1 (-)
evalExp (Times e0 e1) = evalBinOp e0 e1 (*)
evalExp (Div e0 e1) = do v1 <- evalExp e1                      -- Evaluo primero el denominador 
                         if v1 == 0 then throw DivByZero       -- para no evaluar el numerador en vano
                                    else do v0 <- evalExp e0   -- si el denominador es 0
                                            return (div v0 v1)
evalExp (VarInc x) = do old <- lookfor x
                        let new = old + 1
                        update x new
                        return new
evalExp (VarDec x) = do old <- lookfor x
                        let new = old - 1
                        update x new
                        return new
evalExp BTrue = return True
evalExp BFalse = return False
evalExp (Lt e0 e1) = evalBinOp e0 e1 (<)
evalExp (Gt e0 e1) = evalBinOp e0 e1 (>)
evalExp (Eq e0 e1) = evalBinOp e0 e1 (==)
evalExp (NEq e0 e1) = evalBinOp e0 e1 (/=)
evalExp (And p0 p1) = evalBinOp p0 p1 (&&)
evalExp (Or p0 p1) = evalBinOp p0 p1 (||)
evalExp (Not p) = evalExp p >>= (\x -> return (not x))

evalBinOp :: (MonadState m, MonadError m) => Exp a -> Exp a -> (a -> a -> b) -> m b
evalBinOp e0 e1 op = do v0 <- evalExp e0
                        v1 <- evalExp e1
                        return (v0 `op` v1)

