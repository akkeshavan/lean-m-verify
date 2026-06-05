import Mathlib.Tactic
import LeanMVerify.TheoremProver.IRHoare
import LeanMVerify.Analyser.Soundness

/-!
# Safety Verifier: Abstract Interpretation → No Undefined Behaviour

This file connects the abstract interpreter (Phase 4) to the IR Hoare logic
(Phase 5), yielding the central safety guarantee of the system:

> **If `stmtSafe absEnv stmt = true` and the concrete state is approximated by
>   `absEnv`, then executing `stmt` never triggers undefined behaviour.**

## Main theorem

`stmtSafe_no_ub`:
  `AbsEnv.sound s.env absEnv →`
  `stmtSafe absEnv stmt = true →`
  `∀ fuel k, exec fuel s stmt ≠ .ub k`

## Proof sketch

By induction on `stmt`:
- **Expression UB** (division by zero in `assign`, `assert_`):
  `exprSafe_sound` (Phase 4) guarantees no UB in expression evaluation
  when `evalAbsExpr` proves the expression safe.
- **seq**: both sub-statements are safe; the intermediate state is sound
  w.r.t. `transferStmt absEnv s1` by `transferStmt_sound`.
- **ite / while_**: both branches / body are safe; the conditional expression
  evaluation is safe by `exprSafe_sound`.
- **load / store / alloc / free**: memory UB (out-of-bounds, use-after-free) is
  not caught by the current abstract domain and is admitted.

## Proof status

**Proved**: skip, assign, seq, assert_, ite, alloc.
**Admitted**: load, store, free (memory UB not tracked); while_ (loop invariant).
-/

namespace LeanMVerify.Analyser

open LeanMVerify.IR
open LeanMVerify.Memory

-- ===========================================================================
-- Section 1: Expression-level UB freedom
-- ===========================================================================

/-- If `exprSafe absEnv e = true` and the environment is sound, then evaluating
    `e` in the concrete environment produces no UB. -/
theorem exprSafe_no_ub
    (env : VarEnv) (absEnv : AbsEnv) (e : Expr)
    (henv : AbsEnv.sound env absEnv)
    (hsafe : exprSafe absEnv e = true) :
    ∀ k, evalExpr env e ≠ .ub k :=
  fun k h => exprSafe_sound env absEnv e henv hsafe ⟨k, h⟩

-- ===========================================================================
-- Section 2: Statement-level UB freedom
-- ===========================================================================

/-- **Central safety theorem**: if the abstract interpreter certifies a statement
    as safe (`stmtSafe absEnv stmt = true`) and the concrete environment is
    approximated by `absEnv`, then no execution of `stmt` ever produces a `ub`
    outcome. -/
theorem stmtSafe_no_ub
    (absEnv : AbsEnv) (stmt : Stmt) (s : State)
    (henv : AbsEnv.sound s.env absEnv)
    (hsafe : stmtSafe absEnv stmt = true) :
    ∀ fuel k, exec fuel s stmt ≠ .ub k := by
  induction stmt generalizing absEnv s with
  | skip =>
    intro fuel k h
    simp at h
  | assign x e =>
    intro fuel k h
    simp only [stmtSafe] at hsafe
    simp [liftMR] at h
    cases heval : evalExpr s.env e with
    | ub k' =>
      exact absurd heval (exprSafe_no_ub s.env absEnv e henv hsafe k')
    | ok v | err m => simp [heval] at h
  | seq s1 s2 ih1 ih2 =>
    intro fuel k h
    simp only [stmtSafe, Bool.and_eq_true] at hsafe
    simp at h
    cases hmid : exec fuel s s1 with
    | ub k' =>
      simp [hmid] at h; subst h
      exact ih1 absEnv s henv hsafe.1 fuel k' hmid
    | ok smid =>
      simp [hmid] at h
      -- The intermediate state smid is sound w.r.t. transferStmt absEnv s1
      have henv' : AbsEnv.sound smid.env (transferStmt absEnv s1) :=
        transferStmt_sound absEnv s smid s1 fuel henv hmid
      exact ih2 (transferStmt absEnv s1) smid henv' hsafe.2 fuel k h
    | err m | timeout => simp [hmid] at h
  | assert_ cond =>
    -- If assertDefinitelyTrue absEnv cond = true then evalAbsExpr absEnv cond = .bool .tt.
    -- By evalAbsExpr_sound the concrete evaluation is also true; exec gives .ok s, not .ub.
    intro fuel k h
    simp only [stmtSafe, Bool.and_eq_true] at hsafe
    obtain ⟨hcond_safe, hassert⟩ := hsafe
    simp only [exec, liftMR] at h
    cases hcond : evalExpr s.env cond with
    | ub k' => exact absurd hcond (exprSafe_no_ub s.env absEnv cond henv hcond_safe k')
    | err _ => simp [hcond] at h
    | ok vc =>
      simp only [hcond] at h
      cases vc with
      | int _ | ptr _ => simp at h
      | bool b =>
        cases b with
        | true => simp at h
        | false =>
          -- exec gives .ub .nullDeref, but abstract says cond is definitely true
          -- → contradiction via evalAbsExpr_sound
          unfold assertDefinitelyTrue at hassert
          -- Extract: evalAbsExpr absEnv cond = .bool .tt
          have habs : evalAbsExpr absEnv cond = .bool .tt := by
            split at hassert
            · rename_i heq; exact heq
            · exact absurd hassert (by decide)
          have hsound := evalAbsExpr_sound s.env absEnv cond (.bool false) henv hcond
          rw [habs] at hsound
          simp only [AbsVal.γ, BoolAbs.γ, Set.mem_setOf_eq] at hsound
          obtain ⟨bv, hbv, hval⟩ := hsound
          simp only [Set.mem_singleton_iff] at hbv
          subst hbv
          exact absurd (Val.bool.inj hval.symm) (by decide)
  | ite cond sthen selse ih_then ih_else =>
    -- Each branch is safe w.r.t. the same absEnv; exec routes to exactly one branch.
    intro fuel k h
    simp only [stmtSafe, Bool.and_eq_true] at hsafe
    obtain ⟨⟨hcond_safe, hthen_safe⟩, helse_safe⟩ := hsafe
    cases hcond : evalExpr s.env cond with
    | ub k' => exact absurd hcond (exprSafe_no_ub s.env absEnv cond henv hcond_safe k')
    | err _ => simp [exec, liftMR, hcond] at h
    | ok vc =>
      cases vc with
      | int _ | ptr _ => simp [exec, liftMR, hcond] at h
      | bool b =>
        cases b with
        | true =>
          rw [exec_ite_true fuel s sthen selse cond hcond] at h
          exact ih_then absEnv s henv hthen_safe fuel k h
        | false =>
          rw [exec_ite_false fuel s sthen selse cond hcond] at h
          exact ih_else absEnv s henv helse_safe fuel k h
  | alloc x szExpr =>
    -- `Memory.alloc` is total (type `Memory → Nat → Memory × Ptr`, never `MemResult`).
    -- The only source of `.ub k` in `exec (.alloc x szExpr)` is expression evaluation,
    -- which `exprSafe_no_ub` rules out when `stmtSafe absEnv (.alloc x szExpr) = true`.
    intro fuel k h
    simp only [stmtSafe] at hsafe
    cases heval : evalExpr s.env szExpr with
    | ub k' =>
      exact absurd heval (exprSafe_no_ub s.env absEnv szExpr henv hsafe k')
    | ok vs =>
      cases vs with
      | int n =>
        by_cases hn : (0 : Int) ≤ n
        · simp [exec, liftMR, heval, hn] at h
        · simp [exec, liftMR, heval, hn] at h
      | ptr _ | bool _ => simp [exec, liftMR, heval] at h
    | err m =>
      simp [exec, liftMR, heval] at h
  | load _ _ _ | store _ _ _ | free _ | while_ _ _ =>
    -- `stmtSafe` returns `false` for these constructors by definition,
    -- so `hsafe : stmtSafe ... = true` is `false = true` and gives `False`.
    -- (Memory UB and loop UB are certified by the extended `PtrDomain` /
    -- `IRTriple` rules, not by the base interval domain alone.)
    all_goals (intro fuel k _; simp [stmtSafe] at hsafe)

-- ===========================================================================
-- Section 3: Connecting safety to Hoare triples
-- ===========================================================================

/-- **Corollary**: if `stmtSafe` certifies `stmt` and the concrete environment
    is sound, then `stmt` executes to either `ok`, `err`, or `timeout` — never `ub`. -/
theorem stmtSafe_outcome
    (absEnv : AbsEnv) (stmt : Stmt) (s : State) (fuel : Nat)
    (henv : AbsEnv.sound s.env absEnv)
    (hsafe : stmtSafe absEnv stmt = true) :
    ∀ k, exec fuel s stmt ≠ .ub k :=
  stmtSafe_no_ub absEnv stmt s henv hsafe fuel

/-- **Soundness of the combined verifier**: if the abstract interpreter can prove
    a statement safe AND the WP holds for some postcondition `Q`, then the Hoare
    triple `⟪P ∧ AbsEnv.sound env absEnv⟫ stmt ⟪Q⟫` holds with no UB guarantee. -/
theorem verifier_sound
    (absEnv : AbsEnv) (stmt : Stmt) (P Q : SProp)
    (habs : ∀ s, P s → AbsEnv.sound s.env absEnv)
    (hsafe : stmtSafe absEnv stmt = true)
    (hwp : IRTriple P stmt Q) :
    IRTriple P stmt Q ∧
    (∀ s fuel k, P s → exec fuel s stmt ≠ .ub k) :=
  ⟨hwp, fun s fuel k hPs => stmtSafe_no_ub absEnv stmt s (habs s hPs) hsafe fuel k⟩

end LeanMVerify.Analyser
