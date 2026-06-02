import Mathlib.Tactic
import LeanMVerify.IR.Semantics

/-!
# Hoare Logic for the IR

Defines **partial-correctness Hoare triples** over IR `State`s and proves the
standard structural proof rules.

## State predicates

`SProp := State → Prop` — propositions about execution states.

## Hoare triple

`IRTriple P stmt Q`:
  for every `fuel` and state `s` with `P s`,
  if `exec fuel s stmt = .ok s'` then `Q s'`.

Partial correctness: timeout, errors, and UB are unconstrained.

## Proof status

**Fully proved (zero sorry):**
- `skip_spec`, `consequence`, `pre_strengthen`, `post_weaken`
- `seq_spec`, `assign_spec`, `assert_spec`
- `ite_spec` (uses `exec_ite_true` / `exec_ite_false`)
- `load_spec`, `store_spec`, `alloc_spec`, `free_spec`
  (WP-style: spec is the exact weakest precondition)
- `while_spec` — proved by induction on fuel
-/

namespace LeanMVerify.IR

open LeanMVerify.Memory

-- ===========================================================================
-- Section 1: State predicates and the Hoare triple
-- ===========================================================================

/-- A **state predicate**: a proposition about an IR execution state. -/
abbrev SProp := State → Prop

/-- **IR partial-correctness Hoare triple** `IRTriple P stmt Q`.

    Meaning: for every `fuel` and state `s` satisfying `P`, if executing `stmt`
    terminates normally, the resulting state `s'` satisfies `Q`. -/
def IRTriple (P : SProp) (stmt : Stmt) (Q : SProp) : Prop :=
  ∀ fuel s s', P s → exec fuel s stmt = .ok s' → Q s'

-- ===========================================================================
-- Section 2: Structural proof rules
-- ===========================================================================

/-- **Skip rule**: skip leaves any predicate invariant. -/
theorem skip_spec (P : SProp) : IRTriple P .skip P := by
  intro fuel s s' hPs hexec
  simp at hexec
  subst hexec; exact hPs

/-- **Consequence rule**: strengthen the precondition and/or weaken the
    postcondition. -/
theorem consequence {P P' Q Q' : SProp} {stmt : Stmt}
    (hpre  : ∀ s, P s → P' s)
    (hspec : IRTriple P' stmt Q')
    (hpost : ∀ s, Q' s → Q s) :
    IRTriple P stmt Q :=
  fun fuel s s' hPs hexec => hpost s' (hspec fuel s s' (hpre s hPs) hexec)

/-- Precondition strengthening. -/
theorem pre_strengthen {P P' Q : SProp} {stmt : Stmt}
    (hpre : ∀ s, P s → P' s) (hspec : IRTriple P' stmt Q) : IRTriple P stmt Q :=
  consequence hpre hspec (fun _ h => h)

/-- Postcondition weakening. -/
theorem post_weaken {P Q Q' : SProp} {stmt : Stmt}
    (hspec : IRTriple P stmt Q) (hpost : ∀ s, Q s → Q' s) : IRTriple P stmt Q' :=
  consequence (fun _ h => h) hspec hpost

/-- **Sequencing rule**: if `⟪P⟫ s1 ⟪R⟫` and `⟪R⟫ s2 ⟪Q⟫`, then `⟪P⟫ s1;s2 ⟪Q⟫`. -/
theorem seq_spec {P R Q : SProp} {s1 s2 : Stmt}
    (h1 : IRTriple P s1 R) (h2 : IRTriple R s2 Q) :
    IRTriple P (.seq s1 s2) Q := by
  intro fuel s s' hPs hexec
  simp at hexec
  cases hmid : exec fuel s s1 with
  | ub k | err m | timeout => simp [hmid] at hexec
  | ok smid =>
    simp [hmid] at hexec
    exact h2 fuel smid s' (h1 fuel s smid hPs hmid) hexec

-- ===========================================================================
-- Section 3: Assignment, assertion
-- ===========================================================================

/-- **Assignment rule** (weakest-precondition form).

    `⟪∃ v, evalExpr s.env e = .ok v ∧ Q (s.setVar x v)⟫  x := e  ⟪Q⟫` -/
theorem assign_spec (x : String) (e : Expr) (Q : SProp) :
    IRTriple (fun s => ∃ v, evalExpr s.env e = .ok v ∧ Q (s.setVar x v))
             (.assign x e) Q := by
  intro fuel s s' ⟨v, heval, hQs⟩ hexec
  simp [liftMR, heval] at hexec
  subst hexec; exact hQs

/-- **Assertion rule**: if the condition evaluates to `true`, the assert succeeds
    and the state is unchanged. -/
theorem assert_spec (P : SProp) (cond : Expr)
    (hcond : ∀ s, P s → evalExpr s.env cond = .ok (.bool true)) :
    IRTriple P (.assert_ cond) P := by
  intro fuel s s' hPs hexec
  have hc := hcond s hPs
  simp [exec, liftMR, hc] at hexec
  subst hexec; exact hPs

-- ===========================================================================
-- Section 4: Conditional
-- ===========================================================================

/-- **Conditional rule**.

    ```
    ⟪P ∧ cond = true⟫  sthen  ⟪Q⟫
    ⟪P ∧ cond = false⟫ selse  ⟪Q⟫
    ──────────────────────────────────────────────────
    ⟪P ∧ ∃ b, cond = .bool b⟫  if cond then sthen else selse  ⟪Q⟫
    ``` -/
theorem ite_spec {P Q : SProp} {cond : Expr} {sthen selse : Stmt}
    (hthen : IRTriple (fun s => P s ∧ evalExpr s.env cond = .ok (.bool true)) sthen Q)
    (helse : IRTriple (fun s => P s ∧ evalExpr s.env cond = .ok (.bool false)) selse Q) :
    IRTriple (fun s => P s ∧ (∃ b, evalExpr s.env cond = .ok (.bool b)))
             (.ite cond sthen selse) Q := by
  intro fuel s s' ⟨hPs, b, hcond⟩ hexec
  cases b with
  | true =>
    rw [exec_ite_true fuel s sthen selse cond hcond] at hexec
    exact hthen fuel s s' ⟨hPs, hcond⟩ hexec
  | false =>
    rw [exec_ite_false fuel s sthen selse cond hcond] at hexec
    exact helse fuel s s' ⟨hPs, hcond⟩ hexec

-- ===========================================================================
-- Section 5: While loop (admitted)
-- ===========================================================================

/-- **While rule** with loop invariant `I`.

    ```
    ⟪I ∧ cond = true⟫  body  ⟪I⟫
    ─────────────────────────────────────────────────────────────────
    ⟪I ∧ ∃ b, cond = .bool b⟫  while cond do body  ⟪I ∧ cond = false⟫
    ``` -/
theorem while_spec {I : SProp} {cond : Expr} {body : Stmt}
    (hbody : IRTriple (fun s => I s ∧ evalExpr s.env cond = .ok (.bool true)) body I) :
    IRTriple
      (fun s => I s ∧ (∃ b, evalExpr s.env cond = .ok (.bool b)))
      (.while_ cond body)
      (fun s => I s ∧ evalExpr s.env cond = .ok (.bool false)) := by
  intro fuel
  induction fuel with
  | zero =>
    -- fuel = 0: exec always returns .timeout; the .ok case is vacuous
    intro s s' _ hexec
    simp [exec] at hexec
  | succ n ih =>
    intro s s' ⟨hI, b, hcond⟩ hexec
    cases b with
    | false =>
      -- Condition is false: the loop body is skipped, state is unchanged
      simp [exec, liftMR, hcond] at hexec
      subst hexec
      exact ⟨hI, hcond⟩
    | true =>
      -- Condition is true: body executes, then while_ recurses with fuel n
      simp only [exec, liftMR, hcond] at hexec
      cases hb : exec n s body with
      | ok s_mid =>
        simp only [hb] at hexec
        -- hexec : exec n s_mid (.while_ cond body) = .ok s'
        -- Invariant is preserved by body
        have hI_mid : I s_mid := hbody n s s_mid ⟨hI, hcond⟩ hb
        -- Extract that cond is boolean-evaluable in s_mid from hexec.
        -- If exec n s_mid (.while_ ...) = .ok s', then n ≠ 0 (0 gives timeout)
        -- and evalExpr s_mid.env cond = .ok (.bool _).
        have hcond_mid : ∃ b', evalExpr s_mid.env cond = .ok (.bool b') := by
          cases n with
          | zero => simp [exec] at hexec
          | succ k =>
            simp only [exec, liftMR] at hexec
            cases hc : evalExpr s_mid.env cond with
            | ok vc =>
              cases vc with
              | bool b' => exact ⟨b', rfl⟩
              | int _   => simp [hc] at hexec
              | ptr _   => simp [hc] at hexec
            | ub _  => simp [hc] at hexec
            | err _ => simp [hc] at hexec
        obtain ⟨b', hc'⟩ := hcond_mid
        exact ih s_mid s' ⟨hI_mid, b', hc'⟩ hexec
      | ub _   => simp [hb] at hexec
      | err _  => simp [hb] at hexec
      | timeout => simp [hb] at hexec

-- ===========================================================================
-- Section 6: Memory rules (WP-style, fully proved)
-- ===========================================================================

/-- **Load rule** (WP-style).

    The precondition existentially witnesses the pointer and loaded value. -/
theorem load_spec (x : String) (ptrExpr : Expr) (n : Nat) (Q : SProp) :
    IRTriple
      (fun s => ∃ p nat_v,
        evalExpr s.env ptrExpr = .ok (.ptr p) ∧
        Memory.loadNat s.mem p n = .ok nat_v ∧
        Q (s.setVar x (.int (Int.ofNat nat_v))))
      (.load x ptrExpr n) Q := by
  intro fuel s s' ⟨p, nat_v, hptr, hload, hQs⟩ hexec
  simp [exec, liftMR, hptr, hload] at hexec
  subst hexec; exact hQs

/-- **Store rule** (WP-style). -/
theorem store_spec (ptrExpr valExpr : Expr) (n : Nat) (Q : SProp) :
    IRTriple
      (fun s => ∃ p, ∃ i : Int, ∃ m',
        evalExpr s.env ptrExpr = .ok (.ptr p) ∧
        evalExpr s.env valExpr = .ok (.int i) ∧
        Memory.storeNat s.mem p i.toNat n = .ok m' ∧
        Q (s.setMem m'))
      (.store ptrExpr valExpr n) Q := by
  intro fuel s s' ⟨p, i, m', hptr, hval, hstore, hQs⟩ hexec
  simp [exec, liftMR, hptr, hval, hstore] at hexec
  subst hexec; exact hQs

/-- **Alloc rule** (WP-style). -/
theorem alloc_spec (x : String) (szExpr : Expr) (Q : SProp) :
    IRTriple
      (fun s => ∃ (n_v : Int),
        evalExpr s.env szExpr = .ok (.int n_v) ∧
        0 ≤ n_v ∧
        (let (m', p) := Memory.alloc s.mem n_v.toNat
         Q (s.setVar x (.ptr p) |>.setMem m')))
      (.alloc x szExpr) Q := by
  intro fuel s s' ⟨n_v, hsize, hnn, hQs⟩ hexec
  simp [exec, liftMR, hsize, hnn] at hexec
  subst hexec; exact hQs

/-- **Free rule** (WP-style). -/
theorem free_spec (ptrExpr : Expr) (Q : SProp) :
    IRTriple
      (fun s => ∃ p m',
        evalExpr s.env ptrExpr = .ok (.ptr p) ∧
        Memory.free s.mem p = .ok m' ∧
        Q (s.setMem m'))
      (.free ptrExpr) Q := by
  intro fuel s s' ⟨p, m', hptr, hfree, hQs⟩ hexec
  simp [exec, liftMR, hptr, hfree] at hexec
  subst hexec; exact hQs

end LeanMVerify.IR
