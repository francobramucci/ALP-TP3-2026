module Eval1
  ( eval
  , Env
  )
where

import           AST
import           Monads
import qualified Data.Map.Strict               as M
import           Data.Maybe
import           Prelude                 hiding ( fst
                                                , snd
                                                )
import           Data.Strict.Tuple
import           Control.Monad                  ( liftM
                                                , ap
                                                )

-- Entornos
type Env = M.Map Variable Int

-- Entorno nulo
initEnv :: Env
initEnv = M.empty

-- Mónada estado
newtype State a = State { runState :: Env -> Pair a Env }

instance Monad State where
  return x = State (\s -> (x :!: s))
  m >>= f = State (\s -> let (v :!: s') = runState m s in runState (f v) s')

-- Para calmar al GHC
instance Functor State where
  fmap = liftM

instance Applicative State where
  pure  = return
  (<*>) = ap

instance MonadState State where
  lookfor v = State (\s -> (lookfor' v s :!: s))
    where lookfor' v s = fromJust $ M.lookup v s
  update v i = State (\s -> (() :!: update' v i s)) where update' = M.insert

-- Ejercicio 1.b: Implementar el evaluador utilizando la monada State

-- Evalua un programa en el estado nulo
eval :: Comm -> Env
eval p = snd (runState (stepCommStar p) initEnv)

-- Evalua multiples pasos de un comando, hasta alcanzar un Skip
stepCommStar :: MonadState m => Comm -> m ()
stepCommStar Skip = return ()
stepCommStar c    = stepComm c >>= \c' -> stepCommStar c'

-- Evalua un paso de un comando
stepComm :: MonadState m => Comm -> m Comm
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
evalExp :: MonadState m => Exp a -> m a
evalExp (Const nv) = return nv;
evalExp (Var x) = lookfor x;
evalExp (UMinus e) = evalExp e >>= (\x -> return (-x))
evalExp (Plus e0 e1) = evalBinOp e0 e1 (+)
evalExp (Minus e0 e1) = evalBinOp e0 e1 (-)
evalExp (Times e0 e1) = evalBinOp e0 e1 (*)
evalExp (Div e0 e1) = evalBinOp e0 e1 (div)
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

evalBinOp :: MonadState m => Exp a -> Exp a -> (a -> a -> b) -> m b
evalBinOp e0 e1 op = do v0 <- evalExp e0
                        v1 <- evalExp e1
                        return (v0 `op` v1)




