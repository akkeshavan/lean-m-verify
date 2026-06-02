import LeanMVerify.MIR.Correctness
import LeanMVerify.TheoremProver.IRHoare

/-!
# MIR Connector Examples

Demonstrates the end-to-end pipeline:

1. Express a Rust function as a `MIR.Body` (as `rustc` would emit).
2. Run `translateBody` to produce an IR `Stmt`.
3. Verify the IR statement using the Hoare logic from Phase 5.

## Functions demonstrated

1. **`increment`** — `fn increment(x: i64) -> i64 { x + 1 }`
2. **`absolute_value`** — `fn abs(x: i64) -> i64 { if x < 0 { -x } else { x } }`
3. **`sum_array`** — conceptual only (requires loop invariant support)

## MIR encoding convention

- `_0` = return value (LocalIdx 0)
- `_1`, `_2`, … = arguments (LocalIdx 1, 2, …)
- Higher indices = temporaries

For `fn increment(x: i64) -> i64`:
```
bb0: {
  _0 = Add(_1, const 1_i64);
  return;
}
```
-/

namespace LeanMVerify.MIR.Examples

open LeanMVerify.MIR
open LeanMVerify.IR
open LeanMVerify.Memory

-- ===========================================================================
-- Example 1: increment(x: i64) -> i64 { x + 1 }
-- ===========================================================================

/-- MIR body for `fn increment(x: i64) -> i64 { x + 1 }`.

    Locals: `_0` = return value, `_1` = parameter `x`.
    ```
    bb0: {
      _0 = BinaryOp(Add, _1, const 1_i64);
      return;
    }
    ``` -/
def incrementBody : Body where
  locals := [{ idx := 0, name := some "_0" },
             { idx := 1, name := some "x" }]
  blocks := [{ stmts := [.assign ⟨0⟩ (.binaryOp .add (.copy ⟨1⟩) (.const (.int 1)))],
               terminator := .return_ }]

/-- The IR statement produced by translating `incrementBody`. -/
def incrementIR : Stmt := translateBody incrementBody

/-- Compute the IR translation (verified by native evaluation). -/
theorem incrementIR_eq :
    incrementIR =
      .seq (.assign "_0" (.add (.var "_1") (.lit 1))) .skip := by
  native_decide

-- ===========================================================================
-- Example 2: absolute_value(x: i64) -> i64 { if x < 0 { -x } else { x } }
-- ===========================================================================

/-- MIR body for `fn abs(x: i64) -> i64 { if x < 0 { -x } else { x } }`.

    We use a temporary `_2` to hold the boolean condition `_1 < 0`,
    then `switchInt(_2)` branches on whether `_2 = 1` (true).

    ```
    bb0: {
      _2 = BinaryOp(Lt, _1, const 0_i64);
      switchInt(_2) → [1: bb1, otherwise: bb2]
    }
    bb1: {   // x < 0 branch: _0 = -x
      _0 = UnaryOp(Neg, _1);
      goto bb3;
    }
    bb2: {   // x ≥ 0 branch: _0 = x
      _0 = Use(_1);
      goto bb3;
    }
    bb3: {
      return;
    }
    ``` -/
def absBody : Body where
  locals := [{ idx := 0, name := some "_0" },
             { idx := 1, name := some "x" },
             { idx := 2, name := none }]
  blocks := [
    -- bb0: compute condition, then branch
    { stmts := [.assign ⟨2⟩ (.binaryOp .lt (.copy ⟨1⟩) (.const (.int 0)))],
      terminator := .switchInt (.copy ⟨2⟩) [(1, 1)] 2 },
    -- bb1: negative branch (_0 = -x)
    { stmts := [.assign ⟨0⟩ (.unaryOp .neg (.copy ⟨1⟩))],
      terminator := .goto 3 },
    -- bb2: non-negative branch (_0 = x)
    { stmts := [.assign ⟨0⟩ (.use (.copy ⟨1⟩))],
      terminator := .goto 3 },
    -- bb3: return
    { stmts := [], terminator := .return_ }
  ]

-- ===========================================================================
-- Example 3: Straight-line MIR → Hoare proof
-- ===========================================================================

/-- The IR translation of `increment` satisfies the expected Hoare triple:
    if `_1 = n`, then after execution `_0 = n + 1`. -/
theorem increment_hoare (n : Int) :
    IRTriple
      (fun s => s.env.get "_1" = some (.int n))
      incrementIR
      (fun s => s.env.get "_0" = some (.int (n + 1))) := by
  rw [incrementIR_eq]
  intro fuel s s' h1 hexec
  simp only [exec_seq] at hexec
  simp only [exec_assign, liftMR] at hexec
  have heval : evalExpr s.env (.add (.var "_1") (.lit 1)) = .ok (.int (n + 1)) := by
    simp only [evalExpr, h1]
    rfl
  rw [heval] at hexec
  simp only [exec_skip] at hexec
  -- hexec : .ok (s.setVar "_0" (.int (n+1))) = .ok s'
  -- (s' may already be substituted if simp applied Outcome.ok.injEq automatically)
  simp only [Outcome.ok.injEq] at hexec
  subst hexec
  simp [State.setVar, VarEnv.set, VarEnv.get]

-- ===========================================================================
-- Example 4: MIR state simulation for increment
-- ===========================================================================

/-- An initial MIR state with `_1 = n`. -/
def incrementInitMIR (n : Int) : MIRState :=
  { locals := fun k => if k = 1 then some (.int n) else none
    mem := Memory.empty }

/-- An initial IR state corresponding to the MIR state. -/
def incrementInitIR (n : Int) : State :=
  { env := fun x => if x = "_1" then some (.int n) else none
    mem := Memory.empty }

/-- The two initial states are in simulation. -/
theorem increment_init_sound (n : Int) :
    (incrementInitMIR n).Sound (incrementInitIR n) := by
  constructor
  · intro k v hk
    simp only [incrementInitMIR] at hk
    by_cases hk1 : k = 1
    · simp only [hk1, ite_true] at hk
      simp only [incrementInitIR, localName, hk1]
      exact hk
    · simp only [hk1, ite_false] at hk
      -- hk : none = some v, which is impossible
      simp at hk
  · rfl

end LeanMVerify.MIR.Examples
