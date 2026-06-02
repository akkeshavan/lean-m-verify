import LeanMVerify.IR.Syntax
import LeanMVerify.IR.Semantics

/-!
# IMP + Pointers IR

A minimal imperative language with heap operations, suitable for modelling
unsafe Rust / C programs.

Module hierarchy:
  Syntax    — `Val`, `Expr`, `Stmt`, `State`, `VarEnv`
  Semantics — `evalExpr`, `exec` (fuelled), `BigStep` (relational)
-/
