import LeanMVerify.Analyser.Domain

/-!
# Abstract Semantics (Transfer Functions)

This file defines how expressions and statements are interpreted in the
abstract domain, giving a **sound over-approximation** of the concrete
execution.

## Abstract expression evaluation

`evalAbsExpr : AbsEnv → Expr → AbsVal`

## Abstract statement transfer function

`transferStmt : AbsEnv → Stmt → AbsEnv`

Returns the abstract environment *after* the statement, assuming the
*input* environment is the one supplied.  Memory-manipulating statements
(load, store, alloc, free) are modelled conservatively: they do not change
the abstract variable environment (variable values are unchanged or set to ⊤).

## Fixpoint iteration for while loops

`fixpointWhile : Nat → AbsEnv → Expr → Stmt → AbsEnv`

Iterates with widening to ensure termination.
-/

namespace LeanMVerify.Analyser

open LeanMVerify.IR

-- ===========================================================================
-- Section 1: Abstract expression evaluation
-- ===========================================================================

/-- Evaluate an expression in the abstract domain.
    Every case is a sound over-approximation of `evalExpr`. -/
def evalAbsExpr (env : AbsEnv) : Expr → AbsVal
  | .lit n        => .int (.singleton n)
  | .blit b       => .bool (.ofBool b)
  | .null         => .ptr
  | .var x        => env.get x
  | .add e1 e2    =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .int a, .int b => .int (a.add b)
      | .bot, _ | _, .bot => .bot
      | _, _ => .top
  | .sub e1 e2    =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .int a, .int b => .int (a.sub b)
      | .bot, _ | _, .bot => .bot
      | _, _ => .top
  | .mul e1 e2    =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .int a, .int b => .int (a.mul b)
      | .bot, _ | _, .bot => .bot
      | _, _ => .top
  | .div e1 e2    =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .int a, .int b => .int (a.div b)
      | .bot, _ | _, .bot => .bot
      | _, _ => .top
  | .eq e1 e2     =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .bot, _ | _, .bot => .bot
      | .int (.interval a b), .int (.interval c d) =>
          -- Definitely true if intervals are identical singletons
          if a == b && a == c && c == d then .bool .tt
          -- Definitely false if intervals are disjoint
          else if b < c || d < a then .bool .ff
          else .bool .top
      | _, _ => .bool .top
  | .lt e1 e2     =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .bot, _ | _, .bot => .bot
      | .int (.interval _ b), .int (.interval c _) =>
          if b < c then .bool .tt       -- definitely less
          else .bool .top
      | _, _ => .bool .top
  | .not e        =>
      match evalAbsExpr env e with
      | .bool b => .bool (b.neg)
      | .bot    => .bot
      | _       => .bool .top
  | .and e1 e2    =>
      match evalAbsExpr env e1, evalAbsExpr env e2 with
      | .bool a, .bool b => .bool (a.and_ b)
      | .bot, _ | _, .bot => .bot
      | _, _ => .bool .top
  | .ptrAdd _ _   => .ptr    -- pointer arithmetic: result is a pointer
  | .intToPtr _   => .ptr
  | .ptrToInt _   => .int .top   -- unknown offset

-- ===========================================================================
-- Section 2: Abstract statement transfer functions
-- ===========================================================================

/-- Check whether a division expression might have a zero divisor.
    Returns `true` if division by zero is DEFINITELY safe (divisor ≠ 0). -/
def divisorSafe (env : AbsEnv) (e2 : Expr) : Bool :=
  match evalAbsExpr env e2 with
  | .int (.interval lo hi) => ¬(lo ≤ 0 ∧ 0 ≤ hi)
  | _ => false

/-- Check whether an assertion expression is definitely true. -/
def assertDefinitelyTrue (env : AbsEnv) (e : Expr) : Bool :=
  match evalAbsExpr env e with
  | .bool .tt => true
  | _ => false

mutual

/-- The transfer function for a single statement.
    Returns the abstract environment after the statement.

    Memory operations (load, store, alloc, free) are sound but imprecise:
    - `load x ptr n`: `x` gets `⊤` (we don't track memory abstractly)
    - `store/alloc/free`: no variable changes (conservative) -/
def transferStmt (env : AbsEnv) : Stmt → AbsEnv
  | .skip        => env
  | .assign x e  => env.set x (evalAbsExpr env e)
  | .load x _ _  => env.set x .top   -- memory content unknown abstractly
  | .store _ _ _ => env               -- stores don't change variables
  | .alloc x _   => env.set x .ptr   -- result is some pointer
  | .free _      => env               -- free doesn't change variables
  | .assert_ _   => env               -- assertions don't change variables
  | .seq s1 s2   => transferStmt (transferStmt env s1) s2
  | .ite cond sthen selse =>
      -- Join the results of both branches
      let v := evalAbsExpr env cond
      let envThen : AbsEnv :=
        match v with
        | .bool .ff => AbsEnv.bot   -- false branch: then is dead
        | _         => transferStmt env sthen
      let envElse : AbsEnv :=
        match v with
        | .bool .tt => AbsEnv.bot   -- true branch: else is dead
        | _         => transferStmt env selse
      envThen.join envElse
  | .while_ _ _ =>
      -- Conservative: after the loop every variable is widened to ⊤.
      -- A more precise treatment would invoke `fixpointWhile` (retained below)
      -- and prove its convergence; the current choice prioritises simplicity
      -- and soundness over precision.
      AbsEnv.top

/-- Fixpoint iteration for while loops with widening.
    Iterates at most `fuel` times, widening at each step. -/
def fixpointWhile : Nat → AbsEnv → Expr → Stmt → AbsEnv
  | 0, env, _, _ => env.join AbsEnv.top   -- no more iterations → go to top
  | (n + 1), env, cond, body =>
      -- One unrolling of the loop body (if condition might be true)
      let bodyEnv : AbsEnv :=
        match evalAbsExpr env cond with
        | .bool .ff => AbsEnv.bot          -- loop never executes
        | _         => transferStmt env body
      -- Widen with the previous environment
      let next := widenEnv env bodyEnv
      -- Check convergence (simplified: run n more steps)
      let afterLoop : AbsEnv :=
        match evalAbsExpr next cond with
        | .bool .ff => next               -- loop has stabilised with false cond
        | _         => fixpointWhile n next cond body
      -- After the loop: condition is false (over-approximation)
      afterLoop

end

-- ===========================================================================
-- Section 3: Abstract UB check
-- ===========================================================================

/-- Conservative UB analysis for expressions: returns `true` if the
    expression is definitely free of UB (e.g. no division by zero). -/
def exprSafe (env : AbsEnv) : Expr → Bool
  | .lit _      | .blit _ | .null | .var _ => true
  | .add e1 e2  | .sub e1 e2 | .mul e1 e2 =>
      exprSafe env e1 && exprSafe env e2
  | .div e1 e2  =>
      exprSafe env e1 && exprSafe env e2 && divisorSafe env e2
  | .eq e1 e2   | .lt e1 e2 | .and e1 e2 =>
      exprSafe env e1 && exprSafe env e2
  | .not e      => exprSafe env e
  | .ptrAdd e1 e2 => exprSafe env e1 && exprSafe env e2
  | .intToPtr e | .ptrToInt e => exprSafe env e

/-- Conservative UB analysis for statements.
    Returns `true` if the analyser can prove no UB will occur.

    Memory operations (`load`, `store`, `free`) and loops (`while_`) are
    deliberately not certified by the base interval domain: memory UB
    (out-of-bounds, use-after-free, uninit read) requires pointer-bounds
    tracking (see `PtrDomain`), and loop UB-freedom requires invariant
    discovery.  `alloc` is genuinely UB-free in the present model
    (its return type is `Memory × Ptr`, not `MemResult`) and therefore
    remains certifiable. -/
def stmtSafe (env : AbsEnv) : Stmt → Bool
  | .skip        => true
  | .assign _ e  => exprSafe env e
  | .load _ _ _  => false  -- memory UB not tracked by the base domain
  | .store _ _ _ => false  -- memory UB not tracked by the base domain
  | .alloc _ n   => exprSafe env n
  | .free _      => false  -- memory UB not tracked by the base domain
  | .assert_ e   => exprSafe env e && assertDefinitelyTrue env e
  | .seq s1 s2   =>
      stmtSafe env s1 &&
      stmtSafe (transferStmt env s1) s2
  | .ite cond sthen selse =>
      exprSafe env cond &&
      stmtSafe env sthen &&
      stmtSafe env selse
  | .while_ _ _  => false  -- loop UB-freedom requires invariant discovery

end LeanMVerify.Analyser
