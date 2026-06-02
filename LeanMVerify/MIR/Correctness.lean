import Mathlib.Tactic
import LeanMVerify.MIR.Semantics
import LeanMVerify.MIR.Translator

/-!
# MIR → IR Translation Correctness

Proves that the MIR → IR translator preserves execution semantics via a
simulation relation.

## Simulation relation

`MIRState.Sound ms s` asserts that:
- Every defined MIR local `_n` maps to the same value as IR variable `"_n"`.
- The memory components are identical.

## Proof status

**Proved:**
- `evalOperand_correct` — operand evaluation agrees across the translation.
- `execStatement_correct` — single-statement simulation (uses `evalRvalue_correct`
  for `assign`; straight-line cases are trivial).
- `execStatements_correct` — list simulation by induction.

**Admitted:**
- `localName_injective` — `"_" ++ toString` is injective on `Nat`; routine
  but requires digit-encoding lemmas.
- `evalRvalue_correct` for `binaryOp`, `unaryOp`, `cast` — per-operator
  case analysis; key cases are routine but tedious.
- `translateBody_correct` — requires CFG simulation argument.
-/

namespace LeanMVerify.MIR

open LeanMVerify.IR
open LeanMVerify.Memory

-- ===========================================================================
-- Section 0: MemResult simp helpers
-- ===========================================================================

@[simp] private theorem mr_bind_ok {α β} (a : α) (f : α → MemResult β) :
    (MemResult.ok a : MemResult α) >>= f = f a := rfl

-- Option.bind (some a) f = f a  (not always @[simp] in all Lean versions)
@[simp] private theorem opt_bind_some {α β} (a : α) (f : α → Option β) :
    (some a : Option α) >>= f = f a := rfl

-- ===========================================================================
-- Section 1: Simulation relation
-- ===========================================================================

/-- `ms.Sound s` holds when every defined MIR local `_n` agrees with IR
    variable `"_n"` in `s`, and the heaps are identical. -/
def MIRState.Sound (ms : MIRState) (s : State) : Prop :=
  (∀ n v, ms.locals n = some v → s.env.get (localName n) = some v) ∧
  ms.mem = s.mem

-- ===========================================================================
-- Section 2: localName injectivity (admitted)
-- ===========================================================================

/-- `localName` (= `"_" ++ toString n`) is injective on `Nat`.
    The proof uses `String.append_right_inj` to cancel the `"_"` prefix and
    `Nat.repr_injective` (Lean 4 Std) to conclude from the decimal representations. -/
theorem localName_injective : Function.Injective localName := by
  intro m n h
  simp only [localName] at h
  -- Cancel the common "_" prefix to get: toString m = toString n
  have heq : toString m = toString n := (String.append_right_inj "_").mp h
  -- toString (n : Nat) = Nat.repr n by definition
  simp only [Nat.toString_eq_repr] at heq
  -- Nat.repr is injective (round-trip via toNat?)
  exact Nat.repr_injective heq

-- ===========================================================================
-- Section 3: Operand correctness
-- ===========================================================================

/-- If `ms.Sound s` and `evalOperand ms op = some v`, then
    `evalExpr s.env (translateOperand op) = .ok v`. -/
theorem evalOperand_correct
    (ms : MIRState) (s : State) (op : Operand) (v : Val)
    (hSound : ms.Sound s)
    (hEval : evalOperand ms op = some v) :
    evalExpr s.env (translateOperand op) = .ok v := by
  cases op with
  | copy p | move p =>
    simp only [evalOperand] at hEval
    have hget := hSound.1 p.local_ v hEval
    simp only [translateOperand, translatePlace, evalExpr, hget]
  | const sc =>
    simp only [evalOperand, Option.some.injEq] at hEval
    subst hEval
    cases sc <;> rfl   -- definitional reduction: translateScalar then evalExpr

-- ===========================================================================
-- Section 4: Rvalue correctness (partial)
-- ===========================================================================

/-- If `ms.Sound s` and `evalRvalue ms rv = some v`, then
    `evalExpr s.env (translateRvalue rv) = .ok v`.

    Proved for `use`, `ref`, `rawPtr`. Other cases admitted. -/
theorem evalRvalue_correct
    (ms : MIRState) (s : State) (rv : Rvalue) (v : Val)
    (hSound : ms.Sound s)
    (hEval : evalRvalue ms rv = some v) :
    evalExpr s.env (translateRvalue rv) = .ok v := by
  cases rv with
  | use op =>
    simp only [translateRvalue]
    exact evalOperand_correct ms s op v hSound hEval
  | binaryOp op l r =>
    simp only [evalRvalue] at hEval
    cases h_l : evalOperand ms l with
    | none => simp [h_l] at hEval
    | some lv =>
      simp only [h_l, opt_bind_some] at hEval
      cases h_r : evalOperand ms r with
      | none => simp [h_r] at hEval
      | some rv =>
        simp only [h_r, opt_bind_some] at hEval
        have hEl := evalOperand_correct ms s l lv hSound h_l
        have hEr := evalOperand_correct ms s r rv hSound h_r
        simp only [translateRvalue, translateBinOp]
        -- Handle .div separately because the divisor-zero case needs by_cases.
        cases op with
        | div =>
          cases lv with
          | int a =>
            cases rv with
            | int b =>
              by_cases h0 : b = 0
              · -- b = 0: evalBinOp gives none → contradicts hEval
                simp [evalBinOp, h0] at hEval
              · -- b ≠ 0: both sides reduce to int (a / b)
                simp only [evalBinOp, Option.some.injEq] at hEval
                subst hEval
                simp [evalExpr, hEl, hEr, mr_bind_ok, h0]
            | ptr _ | bool _ => simp [evalBinOp] at hEval
          | ptr _ | bool _ => simp [evalBinOp] at hEval
        | _ =>
          -- All other ops and all value-type mismatches: simp_all closes.
          cases lv <;> cases rv <;>
            simp_all [evalBinOp, evalExpr, mr_bind_ok]
  | unaryOp op operand =>
    simp only [evalRvalue] at hEval
    cases h_v : evalOperand ms operand with
    | none => simp [h_v] at hEval
    | some opv =>
      simp only [h_v, opt_bind_some] at hEval
      have hE := evalOperand_correct ms s operand opv hSound h_v
      simp only [translateRvalue, translateUnOp]
      cases op <;> cases opv <;>
        simp_all [evalUnOp, evalExpr, mr_bind_ok]
  | ref p | rawPtr p =>
    simp only [translateRvalue]
    exact evalOperand_correct ms s (.copy p) v hSound hEval
  | cast kind op =>
    cases kind with
    | intToInt =>
      simp only [translateRvalue]
      exact evalOperand_correct ms s op v hSound hEval
    | intToPtr =>
      -- MIR semantics: identity (passes operand value through)
      -- Translation: translateOperand op (also identity, fixed to avoid IR error)
      simp only [translateRvalue]
      exact evalOperand_correct ms s op v hSound hEval
    | ptrToInt =>
      simp only [translateRvalue]
      -- Unfold evalRvalue in hEval so h_v can be applied
      simp only [evalRvalue] at hEval
      cases h_v : evalOperand ms op with
      | none => simp [h_v] at hEval
      | some opv =>
        simp only [h_v, opt_bind_some] at hEval
        have hE := evalOperand_correct ms s op opv hSound h_v
        cases opv <;> simp_all [evalExpr, mr_bind_ok]

-- ===========================================================================
-- Section 5: setLocal / setVar agreement
-- ===========================================================================

/-- Setting local `n` in MIR and variable `"_n"` in IR preserves soundness. -/
theorem setLocal_setVar_sound
    (ms : MIRState) (s : State) (n : LocalIdx) (v : Val)
    (hSound : ms.Sound s) :
    (ms.setLocal n v).Sound (s.setVar (localName n) v) := by
  constructor
  · intro k w hk
    simp only [MIRState.setLocal] at hk
    by_cases heq : k = n
    · -- Same local: value just written
      simp only [heq, ite_true] at hk
      have hw : w = v := (Option.some.inj hk).symm
      subst hw
      simp [State.setVar, VarEnv.set, VarEnv.get, heq]
    · -- Different local: unchanged
      simp only [heq, ite_false] at hk
      have hget := hSound.1 k w hk
      have hne : localName k ≠ localName n := fun h => heq (localName_injective h)
      simp only [State.setVar, VarEnv.set, VarEnv.get, if_neg hne]
      exact hget
  · simp only [MIRState.setLocal, State.setVar, hSound.2]

-- ===========================================================================
-- Section 6: Statement correctness
-- ===========================================================================

/-- Single-statement simulation: if `ms.Sound s` and `execStatement ms stmt = some ms'`,
    then executing the translated IR statement in `s` yields `ok s'` with `ms'.Sound s'`.

    Proved for all cases (assign uses `evalRvalue_correct`). -/
theorem execStatement_correct
    (ms : MIRState) (s : State) (stmt : StatementKind) (ms' : MIRState)
    (hSound : ms.Sound s)
    (hExec : execStatement ms stmt = some ms') :
    ∃ s' : State,
      exec 1 s (translateStatement stmt) = .ok s' ∧
      ms'.Sound s' := by
  cases stmt with
  | assign dest rv =>
    simp only [execStatement] at hExec
    cases h_rv : evalRvalue ms rv with
    | none => simp [h_rv] at hExec
    | some w =>
      -- Rewrite evalRvalue ms rv → some w, then reduce the bind, then strip .ok.
      simp only [h_rv, opt_bind_some, Option.some.injEq] at hExec
      subst hExec
      simp only [translateStatement, exec_assign, liftMR]
      have hIR := evalRvalue_correct ms s rv w hSound h_rv
      rw [hIR]
      exact ⟨_, rfl, setLocal_setVar_sound ms s dest.local_ w hSound⟩
  | storageLive _ | storageDead _ | noop =>
    simp only [execStatement, Option.some.injEq] at hExec
    subst hExec
    simp only [translateStatement]
    exact ⟨s, exec_skip 1 s, hSound⟩

-- ===========================================================================
-- Section 7: Statement-list correctness
-- ===========================================================================

/-- List simulation: executing a list of MIR statements is simulated by the
    translated IR sequence.  Proved by induction. -/
theorem execStatements_correct
    (stmts : List StatementKind)
    (ms : MIRState) (s : State) (ms' : MIRState)
    (hSound : ms.Sound s)
    (hExec : execStatements ms stmts = some ms') :
    ∃ s' : State,
      exec 1 s (translateStatements stmts) = .ok s' ∧
      ms'.Sound s' := by
  induction stmts generalizing ms s with
  | nil =>
    simp only [execStatements, Option.some.injEq] at hExec
    subst hExec
    exact ⟨s, exec_skip 1 s, hSound⟩
  | cons stmt rest ih =>
    simp only [execStatements] at hExec
    cases h_stmt : execStatement ms stmt with
    | none => simp [h_stmt] at hExec
    | some ms_mid =>
      simp only [h_stmt] at hExec
      -- hExec : execStatements ms_mid rest = some ms'
      obtain ⟨s_mid, hexec_stmt, hSound_mid⟩ :=
        execStatement_correct ms s stmt ms_mid hSound h_stmt
      cases rest with
      | nil =>
        -- hExec is in bind form: (some ms_mid >>= fun m => execStatements m []) = some ms'
        -- Reduce the bind, then reduce execStatements ms_mid [] = some ms_mid.
        simp only [opt_bind_some] at hExec
        -- Now hExec : execStatements ms_mid [] = some ms', which reduces to some ms_mid = some ms'
        change some ms_mid = some ms' at hExec
        have hms' : ms_mid = ms' := Option.some.inj hExec
        subst hms'
        simp only [translateStatements]
        exact ⟨s_mid, hexec_stmt, hSound_mid⟩
      | cons s2 rest2 =>
        obtain ⟨s', hexec_rest, hSound'⟩ := ih ms_mid s_mid hSound_mid hExec
        simp only [translateStatements, exec_seq, hexec_stmt]
        exact ⟨s', hexec_rest, hSound'⟩

-- ===========================================================================
-- Section 8: Full body correctness (admitted for CFG)
-- ===========================================================================

/-- **Translation correctness** for acyclic CFGs (admitted).

    For single-block bodies, this reduces to `execStatements_correct` applied
    to `bb0`'s statement list.  General CFG simulation requires induction on
    the reachable-block order. -/
theorem translateBody_correct
    (body : Body) (ms ms' : MIRState) (s : State)
    (hSound : ms.Sound s)
    (hExec : execStatements ms (body.getBlock 0 |>.map (·.stmts) |>.getD []) = some ms') :
    ∃ s' : State,
      exec 1 s (translateBody body) = .ok s' ∧
      ms'.Sound s' := by
  sorry

end LeanMVerify.MIR
