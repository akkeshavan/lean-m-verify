import Mathlib.Tactic
import LeanMVerify.TheoremProver.IRHoare

/-!
# Weakest Precondition Transformer

Defines `wp : Stmt → SProp → SProp`, the **weakest precondition** of a statement
with respect to a postcondition.  The central theorem, `wp_sound`, states that
`wp stmt Q` is always a valid precondition for `stmt` to establish `Q`.

## Definition (by structural recursion on `stmt`)

| Statement              | `wp stmt Q s`                                            |
|------------------------|----------------------------------------------------------|
| `skip`                 | `Q s`                                                    |
| `x := e`               | `∃ v, evalExpr s.env e = .ok v ∧ Q (s.setVar x v)`      |
| `s1 ; s2`              | `wp s1 (wp s2 Q) s`                                      |
| `assert_ cond`         | `evalExpr s.env cond = .ok (.bool true) ∧ Q s`           |
| `if c then t else f`   | `(∃ b, c = .bool b) ∧ (c = true → wp t Q s) ∧ ...`      |
| `load / store / ...`   | existential WP witnesses                                 |
| `while_`               | `True` (conservative; use `while_spec` with invariant)   |

## Soundness

`wp_sound : IRTriple (wp stmt Q) stmt Q`

Proved for all cases except `while_` (admitted — requires invariant annotation).
-/

namespace LeanMVerify.IR

open LeanMVerify.Memory

-- ===========================================================================
-- Section 1: WP definition
-- ===========================================================================

/-- **Weakest precondition** of `stmt` with respect to postcondition `Q`. -/
def wp : Stmt → SProp → SProp
  | .skip,              Q => Q
  | .assign x e,        Q => fun s =>
      ∃ v, evalExpr s.env e = .ok v ∧ Q (s.setVar x v)
  | .seq s1 s2,         Q => wp s1 (wp s2 Q)
  | .assert_ cond,      Q => fun s =>
      evalExpr s.env cond = .ok (.bool true) ∧ Q s
  | .ite cond t f,      Q => fun s =>
      (∃ b, evalExpr s.env cond = .ok (.bool b)) ∧
      (evalExpr s.env cond = .ok (.bool true)  → wp t Q s) ∧
      (evalExpr s.env cond = .ok (.bool false) → wp f Q s)
  | .load x ptrExpr n,  Q => fun s =>
      ∃ p nat_v,
        evalExpr s.env ptrExpr = .ok (.ptr p) ∧
        Memory.loadNat s.mem p n = .ok nat_v ∧
        Q (s.setVar x (.int (Int.ofNat nat_v)))
  | .store ptrExpr valExpr n, Q => fun s =>
      ∃ p, ∃ i : Int, ∃ m',
        evalExpr s.env ptrExpr = .ok (.ptr p) ∧
        evalExpr s.env valExpr = .ok (.int i) ∧
        Memory.storeNat s.mem p i.toNat n = .ok m' ∧
        Q (s.setMem m')
  | .alloc x szExpr,    Q => fun s =>
      ∃ n_v : Int,
        evalExpr s.env szExpr = .ok (.int n_v) ∧
        0 ≤ n_v ∧
        (let (m', p) := Memory.alloc s.mem n_v.toNat
         Q (s.setVar x (.ptr p) |>.setMem m'))
  | .free ptrExpr,      Q => fun s =>
      ∃ p m',
        evalExpr s.env ptrExpr = .ok (.ptr p) ∧
        Memory.free s.mem p = .ok m' ∧
        Q (s.setMem m')
  | .while_ cond body,  Q => fun s =>
      -- Invariant-based WP: the caller supplies a loop invariant I.
      ∃ (I : SProp),
        I s ∧
        (∃ b, evalExpr s.env cond = .ok (.bool b)) ∧
        IRTriple (fun s => I s ∧ evalExpr s.env cond = .ok (.bool true)) body I ∧
        (∀ s', I s' → evalExpr s'.env cond = .ok (.bool false) → Q s')

-- ===========================================================================
-- Section 2: Soundness of WP
-- ===========================================================================

/-- **WP soundness**: `wp stmt Q` is a valid precondition for `stmt` w.r.t. `Q`. -/
theorem wp_sound (stmt : Stmt) (Q : SProp) : IRTriple (wp stmt Q) stmt Q := by
  induction stmt generalizing Q with
  | skip =>
    unfold wp; exact skip_spec Q
  | assign x e =>
    unfold wp; exact assign_spec x e Q
  | seq s1 s2 ih1 ih2 =>
    unfold wp; exact seq_spec (ih1 (wp s2 Q)) (ih2 Q)
  | assert_ cond =>
    -- prove directly: unfold wp and exec for assert_
    unfold wp
    intro fuel s s' ⟨hcond, hQs⟩ hexec
    simp [exec, liftMR, hcond] at hexec
    subst hexec; exact hQs
  | ite cond sthen selse ih_t ih_f =>
    unfold wp
    intro fuel s s' ⟨⟨b, hcond⟩, hwp_t, hwp_f⟩ hexec
    cases b with
    | true =>
      rw [exec_ite_true fuel s sthen selse cond hcond] at hexec
      exact ih_t Q fuel s s' (hwp_t hcond) hexec
    | false =>
      rw [exec_ite_false fuel s sthen selse cond hcond] at hexec
      exact ih_f Q fuel s s' (hwp_f hcond) hexec
  | load x ptrExpr n =>
    unfold wp; exact load_spec x ptrExpr n Q
  | store ptrExpr valExpr n =>
    unfold wp; exact store_spec ptrExpr valExpr n Q
  | alloc x szExpr =>
    unfold wp; exact alloc_spec x szExpr Q
  | free ptrExpr =>
    unfold wp; exact free_spec ptrExpr Q
  | while_ cond body ih_body =>
    unfold wp
    intro fuel s s' ⟨I, hI, hcond_ex, hbody_inv, hpost⟩ hexec
    have hQ := while_spec hbody_inv fuel s s' ⟨hI, hcond_ex⟩ hexec
    exact hpost s' hQ.1 hQ.2

-- ===========================================================================
-- Section 3: WP monotonicity
-- ===========================================================================

/-- **WP monotonicity**: `Q ⊆ Q'` pointwise implies `wp stmt Q ⊆ wp stmt Q'`. -/
theorem wp_mono (Q Q' : SProp) (stmt : Stmt) (h : ∀ s, Q s → Q' s) :
    ∀ s, wp stmt Q s → wp stmt Q' s := by
  induction stmt generalizing Q Q' with
  | skip => intro s hws; exact h s hws
  | assign x e =>
    intro s ⟨v, heval, hQs⟩
    exact ⟨v, heval, h _ hQs⟩
  | seq s1 s2 ih1 ih2 =>
    intro s hws
    exact ih1 (wp s2 Q) (wp s2 Q') (ih2 Q Q' h) s hws
  | assert_ cond =>
    intro s ⟨hc, hQs⟩
    exact ⟨hc, h s hQs⟩
  | ite cond sthen selse ih_t ih_f =>
    intro s ⟨hb, hwt, hwf⟩
    exact ⟨hb,
           fun hc => ih_t Q Q' h s (hwt hc),
           fun hc => ih_f Q Q' h s (hwf hc)⟩
  | load x ptrExpr n =>
    intro s ⟨p, nat_v, hptr, hload, hQs⟩
    exact ⟨p, nat_v, hptr, hload, h _ hQs⟩
  | store ptrExpr valExpr n =>
    intro s ⟨p, i, m', hptr, hval, hstore, hQs⟩
    exact ⟨p, i, m', hptr, hval, hstore, h _ hQs⟩
  | alloc x szExpr =>
    intro s ⟨n_v, hsize, hnn, hQs⟩
    exact ⟨n_v, hsize, hnn, h _ hQs⟩
  | free ptrExpr =>
    intro s ⟨p, m', hptr, hfree, hQs⟩
    exact ⟨p, m', hptr, hfree, h _ hQs⟩
  | while_ _ _ _ =>
    intro s ⟨I, hI, hcond, hinv, hpost⟩
    exact ⟨I, hI, hcond, hinv, fun s' hIs' hcf => h s' (hpost s' hIs' hcf)⟩

end LeanMVerify.IR
