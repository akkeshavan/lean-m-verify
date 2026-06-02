import LeanMVerify.IR.Syntax
import LeanMVerify.Memory.Operations
import LeanMVerify.Memory.Encoding

/-!
# IR Operational Semantics

Big-step semantics for the IMP+Pointers language defined in `IR/Syntax.lean`.

## Outcomes

| Constructor | Meaning |
|-------------|---------|
| `ok s`      | Normal termination in state `s` |
| `ub k`      | Undefined behaviour of kind `k` (from the memory model) |
| `err msg`   | Well-typed error (e.g. division by zero, type mismatch) |
| `timeout`   | Fuel ran out (while loop ran too long) |

## Fuel

The `exec` function is structurally recursive on a `fuel : Nat` argument so
that Lean's termination checker accepts it.  The `BigStep` relation existentially
quantifies fuel, providing the standard "there exists enough fuel" semantics.
-/

namespace LeanMVerify.IR

open LeanMVerify.Memory

-- ---------------------------------------------------------------------------
-- Execution outcome
-- ---------------------------------------------------------------------------

/-- The result of executing a statement. -/
inductive Outcome where
  | ok      (s : State)
  | ub      (k : UBKind)
  | err     (msg : String)
  | timeout

-- ---------------------------------------------------------------------------
-- Lift MemResult to Outcome
-- ---------------------------------------------------------------------------

/-- Lift a `MemResult α` together with a continuation into an `Outcome`. -/
@[inline]
def liftMR {α : Type} (r : MemResult α) (k : α → Outcome) : Outcome :=
  match r with
  | .ok a    => k a
  | .ub kind => .ub kind
  | .err msg => .err msg

-- ---------------------------------------------------------------------------
-- Expression evaluation (pure)
-- ---------------------------------------------------------------------------

/-- Evaluate a pure expression.  Returns a `MemResult Val` so that
    errors (bad variable lookup, div-by-zero) propagate uniformly. -/
def evalExpr (env : VarEnv) : Expr → MemResult Val
  | .lit n        => .ok (.int n)
  | .blit b       => .ok (.bool b)
  | .null         => .ok (.ptr Ptr.null)
  | .var x        =>
      match env.get x with
      | some v => .ok v
      | none   => .err s!"undefined variable '{x}'"
  | .add e1 e2    => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .int a, .int b => .ok (.int (a + b))
      | _, _ => .err "add: expected integers"
  | .sub e1 e2    => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .int a, .int b => .ok (.int (a - b))
      | _, _ => .err "sub: expected integers"
  | .mul e1 e2    => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .int a, .int b => .ok (.int (a * b))
      | _, _ => .err "mul: expected integers"
  | .div e1 e2    => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .int _, .int 0 => .ub .divisionByZero
      | .int a, .int b => .ok (.int (a / b))
      | _, _ => .err "div: expected integers"
  | .eq e1 e2     => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .int  a, .int  b => .ok (.bool (a == b))
      | .bool a, .bool b => .ok (.bool (a == b))
      | .ptr  a, .ptr  b => .ok (.bool (a == b))
      | _, _ => .err "eq: type mismatch"
  | .lt e1 e2     => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .int a, .int b => .ok (.bool (a < b))
      | _, _ => .err "lt: expected integers"
  | .not e        => do
      let v ← evalExpr env e
      match v with
      | .bool b => .ok (.bool (!b))
      | _ => .err "not: expected boolean"
  | .and e1 e2    => do
      let v1 ← evalExpr env e1
      let v2 ← evalExpr env e2
      match v1, v2 with
      | .bool a, .bool b => .ok (.bool (a && b))
      | _, _ => .err "and: expected booleans"
  | .ptrAdd p off => do
      let vp ← evalExpr env p
      let vo ← evalExpr env off
      match vp, vo with
      | .ptr q, .int n => .ok (.ptr (Ptr.add q n))
      | _, _ => .err "ptrAdd: expected (ptr, int)"
  | .intToPtr _   => .err "intToPtr: requires provenance (unsupported)"
  | .ptrToInt e   => do
      let v ← evalExpr env e
      match v with
      | .ptr p => .ok (.int (Int.ofNat p.offset))
      | _ => .err "ptrToInt: expected pointer"

-- ---------------------------------------------------------------------------
-- Fuelled big-step execution
-- ---------------------------------------------------------------------------

/-- Execute a statement with a fuel counter.  All three arguments
    (`fuel`, `state`, `stmt`) participate in pattern matching so that
    Lean can verify structural termination. -/
def exec : Nat → State → Stmt → Outcome
  | _, s, .skip =>
      .ok s
  | _, s, .assign x e =>
      liftMR (evalExpr s.env e) fun v => .ok (s.setVar x v)
  | _, s, .load x ptrExpr n =>
      liftMR (evalExpr s.env ptrExpr) fun vp =>
      match vp with
      | .ptr p =>
          liftMR (Memory.loadNat s.mem p n) fun nat_val =>
            .ok (s.setVar x (.int (Int.ofNat nat_val)))
      | _ => .err "load: expected pointer"
  | _, s, .store ptrExpr valExpr n =>
      liftMR (evalExpr s.env ptrExpr) fun vp =>
      liftMR (evalExpr s.env valExpr) fun vv =>
      match vp, vv with
      | .ptr p, .int i =>
          liftMR (Memory.storeNat s.mem p i.toNat n) fun m' =>
            .ok (s.setMem m')
      | _, _ => .err "store: expected (ptr, int)"
  | _, s, .alloc x szExpr =>
      liftMR (evalExpr s.env szExpr) fun vs =>
      match vs with
      | .int n =>
          if 0 ≤ n then
            let (m', p) := Memory.alloc s.mem n.toNat
            .ok (s.setVar x (.ptr p) |>.setMem m')
          else .err "alloc: negative size"
      | _ => .err "alloc: size must be an integer"
  | _, s, .free ptrExpr =>
      liftMR (evalExpr s.env ptrExpr) fun vp =>
      match vp with
      | .ptr p => liftMR (Memory.free s.mem p) fun m' => .ok (s.setMem m')
      | _ => .err "free: expected pointer"
  | fuel, s, .seq s1 s2 =>
      match exec fuel s s1 with
      | .ok s' => exec fuel s' s2
      | other  => other
  | fuel, s, .ite cond sthen selse =>
      liftMR (evalExpr s.env cond) fun vc =>
      match vc with
      | .bool true  => exec fuel s sthen
      | .bool false => exec fuel s selse
      | _ => .err "ite: condition must be boolean"
  | 0, _s, .while_ _cond _body =>
      .timeout
  | (n + 1), s, .while_ cond body =>
      liftMR (evalExpr s.env cond) fun vc =>
      match vc with
      | .bool false => .ok s
      | .bool true  =>
          match exec n s body with
          | .ok s' => exec n s' (.while_ cond body)
          | other  => other
      | _ => .err "while: condition must be boolean"
  | _, s, .assert_ cond =>
      liftMR (evalExpr s.env cond) fun vc =>
      match vc with
      | .bool true  => .ok s
      | .bool false => .ub .nullDeref   -- assert failure treated as UB
      | _ => .err "assert: condition must be boolean"

-- ---------------------------------------------------------------------------
-- Big-step relation (Prop-level)
-- ---------------------------------------------------------------------------

/-- The big-step relation: `BigStep s stmt out` holds when executing `stmt`
    in state `s` produces outcome `out` for some sufficient fuel. -/
def BigStep (s : State) (stmt : Stmt) (out : Outcome) : Prop :=
  ∃ fuel, exec fuel s stmt = out

-- ---------------------------------------------------------------------------
-- Reduction lemmas
-- ---------------------------------------------------------------------------

@[simp] theorem exec_skip (fuel : Nat) (s : State) :
    exec fuel s .skip = .ok s := by simp [exec]

@[simp] theorem exec_assign (fuel : Nat) (s : State) (x : String) (e : Expr) :
    exec fuel s (.assign x e) =
      liftMR (evalExpr s.env e) fun v => .ok (s.setVar x v) := by simp [exec]

@[simp] theorem exec_seq (fuel : Nat) (s : State) (s1 s2 : Stmt) :
    exec fuel s (.seq s1 s2) =
      match exec fuel s s1 with
      | .ok s' => exec fuel s' s2
      | other  => other := by simp [exec]

theorem exec_ite_true (fuel : Nat) (s : State) (sthen selse : Stmt)
    (e : Expr) (hc : evalExpr s.env e = .ok (.bool true)) :
    exec fuel s (.ite e sthen selse) = exec fuel s sthen := by
  simp [exec, liftMR, hc]

theorem exec_ite_false (fuel : Nat) (s : State) (sthen selse : Stmt)
    (e : Expr) (hc : evalExpr s.env e = .ok (.bool false)) :
    exec fuel s (.ite e sthen selse) = exec fuel s selse := by
  simp [exec, liftMR, hc]

theorem exec_while_zero (s : State) (cond : Expr) (body : Stmt) :
    exec 0 s (.while_ cond body) = .timeout := by simp [exec]

theorem exec_while_false (n : Nat) (s : State) (cond : Expr) (body : Stmt)
    (hc : evalExpr s.env cond = .ok (.bool false)) :
    exec (n + 1) s (.while_ cond body) = .ok s := by
  simp [exec, liftMR, hc]

-- ---------------------------------------------------------------------------
-- Fuel monotonicity (sorry: requires induction on Stmt)
-- ---------------------------------------------------------------------------

/-- Adding fuel preserves non-timeout outcomes. -/
theorem exec_mono_fuel (s : State) (stmt : Stmt) (out : Outcome)
    (fuel : Nat) (h : exec fuel s stmt = out) (hnt : out ≠ .timeout) :
    ∀ fuel' ≥ fuel, exec fuel' s stmt = out := by
  -- Step 1: one-step strengthening: exec n = o (non-timeout) → exec (n+1) = o.
  suffices step : ∀ (n : Nat) (st : Stmt) (t : State) (o : Outcome),
      exec n t st = o → o ≠ .timeout → exec (n + 1) t st = o by
    intro fuel' hge
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = fuel + k := ⟨fuel' - fuel, by omega⟩
    induction k with
    | zero      => simp [h]
    | succ k' ih_k =>
        have hk := step _ stmt s _ (ih_k (by omega)) hnt
        simp only [Nat.add_succ]; exact hk
  -- Step 2: prove the one-step lemma by induction on fuel, then on stmt.
  intro n
  induction n with
  -- ── Base case: fuel = 0 ─────────────────────────────────────────────────
  | zero =>
    intro st
    induction st with
    | skip | assign _ _ | load _ _ _ | store _ _ _ | alloc _ _ | free _ | assert_ _ =>
        intro t o hh _; simp [exec] at *; exact hh
    | seq s1 s2 ih1 ih2 =>
        intro t o hh hnt
        cases h1 : exec 0 t s1 with
        | ok t'   =>
            simp [exec, h1] at hh
            have h1' := ih1 t (.ok t') h1 (by intro hc; cases hc)
            have h2' := ih2 t' o hh hnt
            simp [exec, h1', h2']
        | ub k    =>
            simp [exec, h1] at hh
            have h1' := ih1 t (.ub k) h1 (by intro hc; cases hc)
            simp [exec, h1']; exact hh
        | err msg =>
            simp [exec, h1] at hh
            have h1' := ih1 t (.err msg) h1 (by intro hc; cases hc)
            simp [exec, h1']; exact hh
        | timeout =>
            simp [exec, h1] at hh; exact absurd hh.symm hnt
    | ite ce st se ih_then ih_else =>
        intro t o hh hnt
        cases heval : evalExpr t.env ce with
        | ok vc =>
            cases vc with
            | bool b =>
                cases b with
                | true  =>
                    simp [exec, liftMR, heval] at hh ⊢
                    exact ih_then t o hh hnt
                | false =>
                    simp [exec, liftMR, heval] at hh ⊢
                    exact ih_else t o hh hnt
            | int _ | ptr _ =>
                simp [exec, liftMR, heval] at hh ⊢; exact hh
        | ub _  => simp [exec, liftMR, heval] at hh ⊢; exact hh
        | err _ => simp [exec, liftMR, heval] at hh ⊢; exact hh
    | while_ _ _ _ =>
        intro t o hh hnt; simp [exec] at hh; exact absurd hh.symm hnt
  -- ── Inductive case: fuel = n + 1 ────────────────────────────────────────
  | succ n ih_outer =>
    -- ih_outer : ∀ st t o, exec n t st = o → o ≠ timeout → exec (n+1) t st = o
    intro st
    induction st with
    | skip | assign _ _ | load _ _ _ | store _ _ _ | alloc _ _ | free _ | assert_ _ =>
        intro t o hh _; simp [exec] at *; exact hh
    | seq s1 s2 ih1 ih2 =>
        intro t o hh hnt
        cases h1 : exec (n + 1) t s1 with
        | ok t'   =>
            simp [exec, h1] at hh
            have h1' := ih1 t (.ok t') h1 (by intro hc; cases hc)
            have h2' := ih2 t' o hh hnt
            simp [exec, h1', h2']
        | ub k    =>
            simp [exec, h1] at hh
            have h1' := ih1 t (.ub k) h1 (by intro hc; cases hc)
            simp [exec, h1']; exact hh
        | err msg =>
            simp [exec, h1] at hh
            have h1' := ih1 t (.err msg) h1 (by intro hc; cases hc)
            simp [exec, h1']; exact hh
        | timeout =>
            simp [exec, h1] at hh; exact absurd hh.symm hnt
    | ite ce st se ih_then ih_else =>
        intro t o hh hnt
        cases heval : evalExpr t.env ce with
        | ok vc =>
            cases vc with
            | bool b =>
                cases b with
                | true  =>
                    simp [exec, liftMR, heval] at hh ⊢
                    exact ih_then t o hh hnt
                | false =>
                    simp [exec, liftMR, heval] at hh ⊢
                    exact ih_else t o hh hnt
            | int _ | ptr _ =>
                simp [exec, liftMR, heval] at hh ⊢; exact hh
        | ub _  => simp [exec, liftMR, heval] at hh ⊢; exact hh
        | err _ => simp [exec, liftMR, heval] at hh ⊢; exact hh
    | while_ ce body _ih_body =>
        -- exec (n+1) uses exec n internally; exec (n+2) uses exec (n+1).
        -- Use ih_outer (step at fuel n) to lift the inner calls.
        intro t o hh hnt
        cases heval : evalExpr t.env ce with
        | ok vc =>
            cases vc with
            | bool b =>
                cases b with
                | false =>
                    -- Both (n+1) and (n+2) return .ok t when cond = false.
                    simp [exec, liftMR, heval] at hh ⊢; exact hh
                | true =>
                    -- exec (n+1) body-true: uses exec n for body and while_.
                    -- Case-split on exec n t body.
                    cases hb : exec n t body with
                    | ok t'   =>
                        -- hh : exec (n+1) t (while_ ce body) = o
                        -- after simp → exec n t' (while_ ce body) = o
                        simp [exec, liftMR, heval, hb] at hh
                        -- Lift body and while_ calls by one step via ih_outer.
                        have hb' := ih_outer body t (.ok t') hb (by intro hc; cases hc)
                        have hw' := ih_outer (.while_ ce body) t' o hh hnt
                        -- exec (n+2) uses exec (n+1): hb' and hw' give the result.
                        simp [exec, liftMR, heval, hb', hw']
                    | ub k    =>
                        simp [exec, liftMR, heval, hb] at hh
                        have hb' := ih_outer body t (.ub k) hb (by intro hc; cases hc)
                        simp [exec, liftMR, heval, hb']; exact hh
                    | err msg =>
                        simp [exec, liftMR, heval, hb] at hh
                        have hb' := ih_outer body t (.err msg) hb (by intro hc; cases hc)
                        simp [exec, liftMR, heval, hb']; exact hh
                    | timeout =>
                        simp [exec, liftMR, heval, hb] at hh
                        exact absurd hh.symm hnt
            | int _ | ptr _ =>
                simp [exec, liftMR, heval] at hh ⊢; exact hh
        | ub _  => simp [exec, liftMR, heval] at hh ⊢; exact hh
        | err _ => simp [exec, liftMR, heval] at hh ⊢; exact hh

/-- If a statement terminates within fuel 10000, it has a BigStep. -/
theorem bigStep_of_exec {s : State} {stmt : Stmt} {out : Outcome}
    (h : exec 10000 s stmt = out) (hnt : out ≠ .timeout) :
    BigStep s stmt out :=
  ⟨10000, h⟩

end LeanMVerify.IR
