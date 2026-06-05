import Mathlib.Tactic
import LeanMVerify.Analyser.Semantics
import LeanMVerify.IR.Semantics

/-!
# Soundness of the Abstract Interpreter

The central theorem of Phase 4: if the concrete environment is approximated
by an abstract environment, then every concrete evaluation result lies within
the abstract concretization.

## Main theorems

`evalAbsExpr_sound` — expression evaluation soundness:
  if `AbsEnv.sound env absEnv` and `evalExpr env e = .ok v`,
  then `v ∈ γ(evalAbsExpr absEnv e)`.

`exprSafe_sound` — UB-freedom certificate soundness:
  if `exprSafe absEnv e = true` and `AbsEnv.sound env absEnv`,
  then `∀ k, evalExpr env e ≠ .ub k`.

`transferStmt_sound` — transfer function preserves environment soundness:
  if `AbsEnv.sound s.env absEnv` and `exec fuel s stmt = .ok s'`,
  then `AbsEnv.sound s'.env (transferStmt absEnv stmt)`.

## Proof status

The following lemmas are **fully proved**:
- `intAbs_singleton_mem` — singleton correctness
- `intAbs_add_sound` — interval addition soundness
- `intAbs_sub_sound` — interval subtraction soundness
- `evalAbsExpr_sound` for `lit`, `blit`, `null`, `var` cases
- `transferStmt_sound` for `skip`, `assign`, `seq` cases

The following are **admitted** (standard results requiring more interactive work):
- `intAbs_mul_sound` — four-corner multiplication (case analysis on signs)
- `absVal_join_{left,right}` — lattice monotonicity
- `evalAbsExpr_sound` for arithmetic and boolean cases
- `exprSafe_sound` — uses `evalAbsExpr_sound` for divisor case
- `transferStmt_sound` for `load`, `store`, `alloc`, `free`, `assert_`, `ite`, `while_`
-/

namespace LeanMVerify.Analyser

open LeanMVerify.IR
open LeanMVerify.Memory

-- ===========================================================================
-- Section 1: Proved interval arithmetic soundness lemmas
-- ===========================================================================

/-- A singleton interval contains its value. -/
theorem intAbs_singleton_mem (n : Int) : n ∈ (IntAbs.singleton n).γ := by
  simp [IntAbs.singleton, IntAbs.γ, Set.mem_setOf_eq]

/-- Abstract addition is sound: `n ∈ γ a → m ∈ γ b → n+m ∈ γ(a.add b)`. -/
theorem intAbs_add_sound {a b : IntAbs} {n m : Int}
    (hn : n ∈ a.γ) (hm : m ∈ b.γ) : n + m ∈ (a.add b).γ := by
  cases a with
  | bot => simp [IntAbs.γ] at hn
  | top => cases b with
    | bot => simp [IntAbs.γ] at hm
    | _ => simp [IntAbs.add, IntAbs.γ]
  | interval lo1 hi1 => cases b with
    | bot => simp [IntAbs.γ] at hm
    | top => simp [IntAbs.add, IntAbs.γ]
    | interval lo2 hi2 =>
      simp only [IntAbs.add, IntAbs.γ, Set.mem_setOf_eq] at *
      exact ⟨by linarith [hn.1, hm.1], by linarith [hn.2, hm.2]⟩

/-- Abstract subtraction is sound. -/
theorem intAbs_sub_sound {a b : IntAbs} {n m : Int}
    (hn : n ∈ a.γ) (hm : m ∈ b.γ) : n - m ∈ (a.sub b).γ := by
  cases a with
  | bot => simp [IntAbs.γ] at hn
  | top => cases b with
    | bot => simp [IntAbs.γ] at hm
    | _ => simp [IntAbs.sub, IntAbs.γ]
  | interval lo1 hi1 => cases b with
    | bot => simp [IntAbs.γ] at hm
    | top => simp [IntAbs.sub, IntAbs.γ]
    | interval lo2 hi2 =>
      simp only [IntAbs.sub, IntAbs.γ, Set.mem_setOf_eq] at *
      exact ⟨by linarith [hn.1, hm.2], by linarith [hn.2, hm.1]⟩

/-- Abstract multiplication is sound (four-corner argument). -/
theorem intAbs_mul_sound {a b : IntAbs} {n m : Int}
    (hn : n ∈ a.γ) (hm : m ∈ b.γ) : n * m ∈ (a.mul b).γ := by
  cases a with
  | bot => simp [IntAbs.γ] at hn
  | top => cases b with
    | bot => simp [IntAbs.γ] at hm
    | _ => simp [IntAbs.mul, IntAbs.γ]
  | interval lo1 hi1 => cases b with
    | bot => simp [IntAbs.γ] at hm
    | top => simp [IntAbs.mul, IntAbs.γ]
    | interval lo2 hi2 =>
      simp only [IntAbs.mul, IntAbs.γ, Set.mem_setOf_eq] at *
      obtain ⟨h1lo, h1hi⟩ := hn
      obtain ⟨h2lo, h2hi⟩ := hm
      -- Auxiliary: bounds on lo1*m in terms of corners
      have hlo1m_lb : min (lo1 * lo2) (lo1 * hi2) ≤ lo1 * m := by
        by_cases h : 0 ≤ lo1
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · push_neg at h
          exact le_trans (min_le_right _ _) (by nlinarith)
      have hlo1m_ub : lo1 * m ≤ max (lo1 * lo2) (lo1 * hi2) := by
        by_cases h : 0 ≤ lo1
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · push_neg at h
          exact le_trans (by nlinarith) (le_max_left _ _)
      -- Auxiliary: bounds on hi1*m
      have hhi1m_lb : min (hi1 * lo2) (hi1 * hi2) ≤ hi1 * m := by
        by_cases h : 0 ≤ hi1
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · push_neg at h
          exact le_trans (min_le_right _ _) (by nlinarith)
      have hhi1m_ub : hi1 * m ≤ max (hi1 * lo2) (hi1 * hi2) := by
        by_cases h : 0 ≤ hi1
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · push_neg at h
          exact le_trans (by nlinarith) (le_max_left _ _)
      -- Auxiliary: bound n*m in terms of lo1*m and hi1*m
      have hnm_lb : min (lo1 * m) (hi1 * m) ≤ n * m := by
        by_cases h : 0 ≤ m
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · push_neg at h
          exact le_trans (min_le_right _ _) (by nlinarith)
      have hnm_ub : n * m ≤ max (lo1 * m) (hi1 * m) := by
        by_cases h : 0 ≤ m
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · push_neg at h
          exact le_trans (by nlinarith) (le_max_left _ _)
      constructor
      · -- lower bound: min(corners) ≤ n*m
        calc min (lo1 * lo2) (min (lo1 * hi2) (min (hi1 * lo2) (hi1 * hi2)))
            = min (min (lo1 * lo2) (lo1 * hi2)) (min (hi1 * lo2) (hi1 * hi2)) :=
                (min_assoc _ _ _).symm
          _ ≤ min (lo1 * m) (hi1 * m) := min_le_min hlo1m_lb hhi1m_lb
          _ ≤ n * m := hnm_lb
      · -- upper bound: n*m ≤ max(corners)
        calc n * m ≤ max (lo1 * m) (hi1 * m) := hnm_ub
          _ ≤ max (max (lo1 * lo2) (lo1 * hi2)) (max (hi1 * lo2) (hi1 * hi2)) :=
                max_le_max hlo1m_ub hhi1m_ub
          _ = max (lo1 * lo2) (max (lo1 * hi2) (max (hi1 * lo2) (hi1 * hi2))) :=
                max_assoc _ _ _

-- ===========================================================================
-- Section 2: Abstract join monotonicity (admitted)
-- ===========================================================================

-- Helper: top.join always gives top
private theorem absVal_top_join (b : AbsVal) : AbsVal.top.join b = .top := by
  cases b <;> rfl

-- Helper: join with top always gives top
private theorem absVal_join_top (a : AbsVal) : a.join AbsVal.top = .top := by
  cases a <;> rfl

private theorem intAbs_top_join (b : IntAbs) : IntAbs.top.join b = .top := by
  cases b <;> rfl

private theorem intAbs_join_top (a : IntAbs) : a.join IntAbs.top = .top := by
  cases a <;> rfl

/-- Join is left-increasing: `v ∈ γ a → v ∈ γ (a.join b)`. -/
theorem absVal_join_left {a b : AbsVal} {v : Val} (hv : v ∈ a.γ) :
    v ∈ (a.join b).γ := by
  cases a with
  | bot  => exact absurd hv (by simp [AbsVal.γ])
  | top  => simp [absVal_top_join, AbsVal.γ]
  | ptr  =>
    obtain ⟨p, rfl⟩ := hv
    cases b with
    | bot | ptr => exact ⟨p, rfl⟩
    | top => simp [absVal_join_top, AbsVal.γ]
    | int _ | bool _ => simp [AbsVal.join, AbsVal.γ]
  | bool ba =>
    obtain ⟨bv, hbv, rfl⟩ := hv
    cases b with
    | bot  => exact ⟨bv, hbv, rfl⟩
    | top  => simp [absVal_join_top, AbsVal.γ]
    | int _ | ptr => simp [AbsVal.join, AbsVal.γ]
    | bool bb =>
      simp only [AbsVal.join, AbsVal.γ, Set.mem_setOf_eq]
      refine ⟨bv, ?_, rfl⟩
      cases ba <;> cases bb <;> simp_all [BoolAbs.join, BoolAbs.γ]
  | int ia =>
    obtain ⟨n, hn, rfl⟩ := hv
    cases b with
    | bot  => exact ⟨n, hn, rfl⟩
    | top  => simp [absVal_join_top, AbsVal.γ]
    | bool _ | ptr => simp [AbsVal.join, AbsVal.γ]
    | int ib =>
      simp only [AbsVal.join, AbsVal.γ, Set.mem_setOf_eq]
      refine ⟨n, ?_, rfl⟩
      cases ia with
      | bot => exact absurd hn (by simp [IntAbs.γ])
      | top => simp [intAbs_top_join, IntAbs.γ]
      | interval a1 b1 =>
        cases ib with
        | bot => simpa [IntAbs.join]
        | top => simp [intAbs_join_top, IntAbs.γ]
        | interval a2 b2 =>
          simp only [IntAbs.join, IntAbs.γ, Set.mem_setOf_eq] at *
          exact ⟨(min_le_left a1 a2).trans hn.1, hn.2.trans (le_max_left b1 b2)⟩

/-- Join is right-increasing: `v ∈ γ b → v ∈ γ (a.join b)`. -/
theorem absVal_join_right {a b : AbsVal} {v : Val} (hv : v ∈ b.γ) :
    v ∈ (a.join b).γ := by
  cases b with
  | bot  => exact absurd hv (by simp [AbsVal.γ])
  | top  => simp [absVal_join_top, AbsVal.γ]
  | ptr  =>
    obtain ⟨p, rfl⟩ := hv
    cases a with
    | bot | ptr => exact ⟨p, rfl⟩
    | top => simp [absVal_top_join, AbsVal.γ]
    | int _ | bool _ => simp [AbsVal.join, AbsVal.γ]
  | bool bb =>
    obtain ⟨bv, hbv, rfl⟩ := hv
    cases a with
    | bot  => exact ⟨bv, hbv, rfl⟩
    | top  => simp [absVal_top_join, AbsVal.γ]
    | int _ | ptr => simp [AbsVal.join, AbsVal.γ]
    | bool ba =>
      simp only [AbsVal.join, AbsVal.γ, Set.mem_setOf_eq]
      refine ⟨bv, ?_, rfl⟩
      cases ba <;> cases bb <;> simp_all [BoolAbs.join, BoolAbs.γ]
  | int ib =>
    obtain ⟨n, hn, rfl⟩ := hv
    cases a with
    | bot  => exact ⟨n, hn, rfl⟩
    | top  => simp [absVal_top_join, AbsVal.γ]
    | bool _ | ptr => simp [AbsVal.join, AbsVal.γ]
    | int ia =>
      simp only [AbsVal.join, AbsVal.γ, Set.mem_setOf_eq]
      refine ⟨n, ?_, rfl⟩
      cases ib with
      | bot => exact absurd hn (by simp [IntAbs.γ])
      | top => simp [intAbs_join_top, IntAbs.γ]
      | interval a2 b2 =>
        cases ia with
        | bot => simpa [IntAbs.join]
        | top => simp [intAbs_top_join, IntAbs.γ]
        | interval a1 b1 =>
          simp only [IntAbs.join, IntAbs.γ, Set.mem_setOf_eq] at *
          exact ⟨(min_le_right a1 a2).trans hn.1, hn.2.trans (le_max_right b1 b2)⟩

-- ===========================================================================
-- Section 2b: MemResult bind helpers and concretization extraction
-- ===========================================================================

-- Reduce monadic bind for MemResult.ok (mirrors mr_bind_ok in Correctness.lean)
@[simp] private theorem mr_ok_bind {α β} (a : α) (f : α → MemResult β) :
    (MemResult.ok a : MemResult α) >>= f = f a := rfl

@[simp] private theorem mr_ub_bind {α β} (k : UBKind) (f : α → MemResult β) :
    (MemResult.ub k : MemResult α) >>= f = MemResult.ub k := rfl

@[simp] private theorem mr_err_bind {α β} (s : String) (f : α → MemResult β) :
    (MemResult.err s : MemResult α) >>= f = MemResult.err s := rfl

/-- Extract a concrete integer from abstract integer membership. -/
private theorem mem_absVal_int {a : Int} {ia : IntAbs} (h : Val.int a ∈ (AbsVal.int ia).γ) :
    a ∈ ia.γ := by
  simp only [AbsVal.γ, Set.mem_setOf_eq] at h
  obtain ⟨n, hn, heq⟩ := h
  exact Val.int.inj heq ▸ hn

/-- `Val.int n` is in `AbsVal.top.γ`. -/
private theorem int_mem_top_γ (n : Int) : Val.int n ∈ AbsVal.top.γ := Set.mem_univ _

/-- Extract a concrete boolean from abstract boolean membership. -/
private theorem mem_absVal_bool {b : Bool} {ba : BoolAbs} (h : Val.bool b ∈ (AbsVal.bool ba).γ) :
    b ∈ ba.γ := by
  simp only [AbsVal.γ, Set.mem_setOf_eq] at h
  obtain ⟨bv, hbv, heq⟩ := h
  exact Val.bool.inj heq ▸ hbv

-- ===========================================================================
-- Section 3: Expression evaluation soundness
-- ===========================================================================

/-- **Main soundness theorem for expressions.**

    If `AbsEnv.sound env absEnv` and `evalExpr env e = .ok v`, then
    `v ∈ γ(evalAbsExpr absEnv e)`. -/
theorem evalAbsExpr_sound
    (env : VarEnv) (absEnv : AbsEnv) (e : Expr) (v : Val)
    (henv : AbsEnv.sound env absEnv)
    (heval : evalExpr env e = .ok v) :
    v ∈ (evalAbsExpr absEnv e).γ := by
  induction e generalizing v with
  | lit n =>
    simp [evalExpr] at heval; subst heval
    simp [evalAbsExpr, AbsVal.γ, IntAbs.singleton, IntAbs.γ, Set.mem_setOf_eq]
  | blit b =>
    simp [evalExpr] at heval; subst heval
    cases b <;> simp [evalAbsExpr, AbsVal.γ, BoolAbs.ofBool, BoolAbs.γ]
  | null =>
    simp [evalExpr] at heval; subst heval
    simp [evalAbsExpr, AbsVal.γ, Set.mem_setOf_eq]
  | var x =>
    simp [evalExpr, VarEnv.get] at heval
    cases hx : env x with
    | none => simp [hx] at heval
    | some val => simp [hx] at heval; subst heval; exact henv x val hx
  -- Shared helper for binary integer operators
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 | mul e1 e2 ih1 ih2 =>
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e1 with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases h2 : evalExpr env e2 with
      | err _ | ub _ => simp [h2] at heval
      | ok v2 =>
        simp only [h2, mr_ok_bind] at heval
        -- Only int/int gives ok for add/sub/mul
        cases v1 <;> cases v2 <;> simp at heval
        rename_i a b; subst heval
        have hv1 := ih1 (.int a) h1
        have hv2 := ih2 (.int b) h2
        -- Now case-split on abstract evaluations for e1 and e2
        cases h_ae1 : evalAbsExpr absEnv e1 with
        | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
        | top | ptr | bool _ =>
          -- abstract result is top or bot; case-split e2 to rule out bot
          cases h_ae2 : evalAbsExpr absEnv e2 with
          | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
          | int _ | bool _ | ptr | top =>
            simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ]
        | int ia =>
          cases h_ae2 : evalAbsExpr absEnv e2 with
          | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
          | top | ptr | bool _ =>
            simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ]
          | int ib =>
            rw [h_ae1] at hv1; rw [h_ae2] at hv2
            have ha := mem_absVal_int hv1
            have hb := mem_absVal_int hv2
            simp only [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, Set.mem_setOf_eq]
            -- Dispatch to the right arithmetic lemma
            first
            | exact ⟨a + b, intAbs_add_sound ha hb, rfl⟩
            | exact ⟨a - b, intAbs_sub_sound ha hb, rfl⟩
            | exact ⟨a * b, intAbs_mul_sound ha hb, rfl⟩
  | div e1 e2 ih1 ih2 =>
    -- IntAbs.div always returns top (for non-bot), so abstract result is int .top or .top or .bot
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e1 with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases h2 : evalExpr env e2 with
      | err _ | ub _ => simp [h2] at heval
      | ok v2 =>
        simp only [h2, mr_ok_bind] at heval
        -- div: | .int _, .int 0 => ub | .int a, .int b => ok | _, _ => err
        cases v1 with
        | int a =>
          cases v2 with
          | int b =>
            by_cases hb : b = (0 : Int)
            · simp [hb] at heval
            · simp [hb] at heval; subst heval
              have hv1 := ih1 (.int a) h1
              have hv2 := ih2 (.int b) h2
              -- Abstract result: bot (ruled out by hv1/hv2) or .int .top or .top
              cases h_ae1 : evalAbsExpr absEnv e1 with
              | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
              | top | ptr | bool _ =>
                cases h_ae2 : evalAbsExpr absEnv e2 with
                | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
                | int _ | ptr | bool _ | top =>
                  simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, IntAbs.γ]
              | int ia =>
                cases h_ae2 : evalAbsExpr absEnv e2 with
                | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
                | top | ptr | bool _ =>
                  cases ia with
                  | bot => rw [h_ae1] at hv1; simp [AbsVal.γ, IntAbs.γ] at hv1
                  | top | interval _ _ =>
                    simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, IntAbs.γ]
                | int ib =>
                  cases ia with
                  | bot => rw [h_ae1] at hv1; simp [AbsVal.γ, IntAbs.γ] at hv1
                  | top =>
                    cases ib with
                    | bot => rw [h_ae2] at hv2; simp [AbsVal.γ, IntAbs.γ] at hv2
                    | top =>
                      simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, IntAbs.γ, IntAbs.div]
                    | interval lo2 hi2 =>
                      simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, IntAbs.γ, IntAbs.div]
                  | interval lo1 hi1 =>
                    cases ib with
                    | bot => rw [h_ae2] at hv2; simp [AbsVal.γ, IntAbs.γ] at hv2
                    | top =>
                      simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, IntAbs.γ, IntAbs.div]
                    | interval lo2 hi2 =>
                      simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, IntAbs.γ, IntAbs.div, ite_self]
          | ptr _ | bool _ => simp at heval
        | ptr _ | bool _ => cases v2 <;> simp at heval
  | eq e1 e2 ih1 ih2 =>
    -- Concrete: bool (a == b); abstract: always bool ba; trivial since bool.top.γ = univ
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e1 with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases h2 : evalExpr env e2 with
      | err _ | ub _ => simp [h2] at heval
      | ok v2 =>
        simp only [h2, mr_ok_bind] at heval
        -- eq: int/int, ptr/ptr, bool/bool give ok; others give err
        cases v1 <;> cases v2 <;> simp at heval
        -- Three remaining goals: int/int (first), ptr/ptr (second), bool/bool (third)
        · -- int/int
          rename_i a b; subst heval
          have hv1 := ih1 (.int a) h1
          have hv2 := ih2 (.int b) h2
          cases h_ae1 : evalAbsExpr absEnv e1 with
          | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
          | top | ptr | bool _ =>
            cases h_ae2 : evalAbsExpr absEnv e2 with
            | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
            | int _ | ptr | bool _ | top =>
              simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; tauto
          | int ia =>
            cases h_ae2 : evalAbsExpr absEnv e2 with
            | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
            | top | ptr | bool _ =>
              -- rule out ia = bot, then simp closes
              cases ia with
              | bot => rw [h_ae1] at hv1; simp [AbsVal.γ, IntAbs.γ] at hv1
              | top | interval _ _ =>
                simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; tauto
            | int ib =>
              rw [h_ae1] at hv1; rw [h_ae2] at hv2
              have ha := mem_absVal_int hv1
              have hb := mem_absVal_int hv2
              cases ia with
              | bot => simp [IntAbs.γ] at ha
              | top =>
                cases ib with
                | bot => simp [IntAbs.γ] at hb
                | top | interval _ _ =>
                  simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; tauto
              | interval lo1 hi1 =>
                simp only [IntAbs.γ, Set.mem_setOf_eq] at ha
                cases ib with
                | bot => simp [IntAbs.γ] at hb
                | top =>
                  simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; tauto
                | interval lo2 hi2 =>
                  simp only [IntAbs.γ, Set.mem_setOf_eq] at hb
                  simp only [evalAbsExpr, h_ae1, h_ae2]
                  split_ifs with htt hff
                  · -- tt: lo1 = hi1 = lo2 = hi2, so a = b
                    simp only [Bool.and_eq_true, beq_iff_eq] at htt
                    obtain ⟨⟨hab, hac⟩, hcd⟩ := htt
                    simp only [AbsVal.γ, BoolAbs.γ, Set.mem_setOf_eq, Set.mem_singleton_iff]
                    exact ⟨true, rfl, by congr 1; simp only [beq_iff_eq]; omega⟩
                  · -- ff: hi1 < lo2 ∨ hi2 < lo1, so a ≠ b
                    simp only [AbsVal.γ, BoolAbs.γ, Set.mem_setOf_eq, Set.mem_singleton_iff]
                    refine ⟨false, rfl, ?_⟩
                    congr 1
                    simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
                    intro heq; subst heq
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hff
                    rcases hff with h | h <;> omega
                  · simp [AbsVal.γ, BoolAbs.γ]; tauto
        · -- ptr/ptr
          rename_i p q; subst heval
          have hv1 := ih1 (.ptr p) h1
          have hv2 := ih2 (.ptr q) h2
          cases h_ae1 : evalAbsExpr absEnv e1 with
          | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
          | int _ | bool _ => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
          | top | ptr =>
            cases h_ae2 : evalAbsExpr absEnv e2 with
            | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
            | int _ | bool _ | ptr | top =>
              simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; tauto
        · -- bool/bool
          rename_i a b; subst heval
          have hv1 := ih1 (.bool a) h1
          have hv2 := ih2 (.bool b) h2
          cases h_ae1 : evalAbsExpr absEnv e1 with
          | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
          | int _ | ptr => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
          | top | bool _ =>
            cases h_ae2 : evalAbsExpr absEnv e2 with
            | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
            | int _ | ptr | bool _ | top =>
              simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; tauto
  | lt e1 e2 ih1 ih2 =>
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e1 with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases h2 : evalExpr env e2 with
      | err _ | ub _ => simp [h2] at heval
      | ok v2 =>
        simp only [h2, mr_ok_bind] at heval
        cases v1 <;> cases v2 <;> simp at heval
        rename_i a b; subst heval
        have hv1 := ih1 (.int a) h1
        have hv2 := ih2 (.int b) h2
        cases h_ae1 : evalAbsExpr absEnv e1 with
        | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
        | top | ptr | bool _ =>
          cases h_ae2 : evalAbsExpr absEnv e2 with
          | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
          | int _ | ptr | bool _ | top =>
            simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; omega
        | int ia =>
          cases h_ae2 : evalAbsExpr absEnv e2 with
          | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
          | top | ptr | bool _ =>
            cases ia with
            | bot => rw [h_ae1] at hv1; simp [AbsVal.γ, IntAbs.γ] at hv1
            | top | interval _ _ =>
              simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; omega
          | int ib =>
            rw [h_ae1] at hv1; rw [h_ae2] at hv2
            have ha := mem_absVal_int hv1
            have hb := mem_absVal_int hv2
            cases ia with
            | bot => simp [IntAbs.γ] at ha
            | top =>
              cases ib with
              | bot => simp [IntAbs.γ] at hb
              | top | interval _ _ =>
                simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; omega
            | interval lo1 hi1 =>
              simp only [IntAbs.γ, Set.mem_setOf_eq] at ha
              cases ib with
              | bot => simp [IntAbs.γ] at hb
              | top => simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]; omega
              | interval lo2 hi2 =>
                simp only [IntAbs.γ, Set.mem_setOf_eq] at hb
                simp only [evalAbsExpr, h_ae1, h_ae2]
                split_ifs with hlt
                · -- hlt : hi1 < lo2; a ≤ hi1 < lo2 ≤ b, so a < b
                  simp only [AbsVal.γ, BoolAbs.γ, Set.mem_setOf_eq]
                  refine ⟨true, Set.mem_singleton _, ?_⟩
                  have hlt' : decide (a < b) = true := decide_eq_true_eq.mpr (by omega)
                  simp [hlt']
                · simp [AbsVal.γ, BoolAbs.γ]; omega
  | and e1 e2 ih1 ih2 =>
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e1 with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases h2 : evalExpr env e2 with
      | err _ | ub _ => simp [h2] at heval
      | ok v2 =>
        simp only [h2, mr_ok_bind] at heval
        cases v1 <;> cases v2 <;> simp at heval
        rename_i a b; subst heval
        have hv1 := ih1 (.bool a) h1
        have hv2 := ih2 (.bool b) h2
        cases h_ae1 : evalAbsExpr absEnv e1 with
        | bot => rw [h_ae1] at hv1; simp [AbsVal.γ] at hv1
        | top | int _ | ptr =>
          cases h_ae2 : evalAbsExpr absEnv e2 with
          | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
          | int _ | bool _ | ptr | top =>
            simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]
            cases a <;> cases b <;> simp
        | bool ba =>
          cases h_ae2 : evalAbsExpr absEnv e2 with
          | bot => rw [h_ae2] at hv2; simp [AbsVal.γ] at hv2
          | top | int _ | ptr =>
            simp [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, BoolAbs.γ]
            cases a <;> cases b <;> simp
          | bool bb =>
            rw [h_ae1] at hv1; rw [h_ae2] at hv2
            have ha := mem_absVal_bool hv1
            have hb := mem_absVal_bool hv2
            simp only [evalAbsExpr, h_ae1, h_ae2, AbsVal.γ, Set.mem_setOf_eq]
            exact ⟨a && b, by cases ba <;> cases bb <;>
              simp_all [BoolAbs.and_, BoolAbs.γ] <;>
              (cases a <;> cases b <;> simp_all), rfl⟩
  | not e ih =>
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases v1 with
      | int _ | ptr _ => simp at heval
      | bool b =>
        simp only [MemResult.ok.injEq] at heval; subst heval
        have hv := ih (.bool b) h1
        cases h_ae : evalAbsExpr absEnv e with
        | bot => rw [h_ae] at hv; simp [AbsVal.γ] at hv
        | top | int _ | ptr => simp [evalAbsExpr, h_ae, AbsVal.γ, BoolAbs.γ]
        | bool ba =>
          rw [h_ae] at hv
          have hb := mem_absVal_bool hv
          simp only [evalAbsExpr, h_ae, AbsVal.γ, Set.mem_setOf_eq]
          exact ⟨!b, by cases ba <;> simp_all [BoolAbs.neg, BoolAbs.γ], rfl⟩
  | ptrAdd e1 e2 ih1 ih2 =>
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e1 with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases h2 : evalExpr env e2 with
      | err _ | ub _ => simp [h2] at heval
      | ok v2 =>
        simp only [h2, mr_ok_bind] at heval
        cases v1 <;> cases v2 <;> simp at heval
        rename_i p n; subst heval
        simp only [evalAbsExpr, AbsVal.γ, Set.mem_setOf_eq]
        exact ⟨Ptr.add p n, rfl⟩
  | ptrToInt e ih =>
    simp only [evalExpr, mr_ok_bind] at heval
    cases h1 : evalExpr env e with
    | err _ | ub _ => simp [h1] at heval
    | ok v1 =>
      simp only [h1, mr_ok_bind] at heval
      cases v1 with
      | int _ | bool _ => simp at heval
      | ptr p =>
        simp only [MemResult.ok.injEq] at heval; subst heval
        simp only [evalAbsExpr, AbsVal.γ, Set.mem_setOf_eq]
        exact ⟨Int.ofNat p.offset, Set.mem_univ _, rfl⟩
  | intToPtr _ _ =>
    -- intToPtr returns .err in our semantics; heval is contradictory
    simp [evalExpr] at heval

-- ===========================================================================
-- Section 4: UB safety check soundness (admitted)
-- ===========================================================================

/-- **Soundness of `exprSafe`**: if `exprSafe absEnv e = true` and the
    environment is sound, then `evalExpr env e` does not trigger UB. -/
theorem exprSafe_sound
    (env : VarEnv) (absEnv : AbsEnv) (e : Expr)
    (henv : AbsEnv.sound env absEnv)
    (hsafe : exprSafe absEnv e = true) :
    ¬ ∃ k, evalExpr env e = .ub k := by
  induction e with
  | lit _ | blit _ | null =>
    simp [evalExpr]
  | var x =>
    intro ⟨k, hk⟩
    simp only [evalExpr, VarEnv.get] at hk
    rcases hx : env x with _ | v <;> simp [hx] at hk
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 | mul e1 e2 ih1 ih2
  | eq e1 e2 ih1 ih2 | lt e1 e2 ih1 ih2 | and e1 e2 ih1 ih2
  | ptrAdd e1 e2 ih1 ih2 =>
    simp only [exprSafe, Bool.and_eq_true] at hsafe
    obtain ⟨hs1, hs2⟩ := hsafe
    have nih1 := ih1 hs1; have nih2 := ih2 hs2
    intro ⟨k, hk⟩
    simp only [evalExpr] at hk
    -- UB propagates from sub-expressions only; the operator itself never introduces UB
    cases h1 : evalExpr env e1 with
    | ub k1 => exact nih1 ⟨k1, h1⟩
    | err _ => simp [h1, mr_err_bind] at hk
    | ok v1 =>
      simp only [h1, mr_ok_bind] at hk
      cases h2 : evalExpr env e2 with
      | ub k2 => exact nih2 ⟨k2, h2⟩
      | err _ => simp [h2, mr_err_bind] at hk
      | ok v2 =>
        simp only [h2, mr_ok_bind] at hk
        -- Both sub-expressions succeeded: result is .ok or .err, never .ub
        split at hk <;> simp at hk
  | div e1 e2 ih1 ih2 =>
    simp only [exprSafe, Bool.and_eq_true] at hsafe
    obtain ⟨⟨hs1, hs2⟩, hds⟩ := hsafe
    intro ⟨k, hk⟩
    simp only [evalExpr] at hk
    cases h1 : evalExpr env e1 with
    | ub k1 => exact ih1 hs1 ⟨k1, h1⟩
    | ok v1 =>
      simp only [h1, mr_ok_bind] at hk
      cases h2 : evalExpr env e2 with
      | ub k2 => exact ih2 hs2 ⟨k2, h2⟩
      | ok v2 =>
        simp only [h2, mr_ok_bind] at hk
        -- Only UB is division by zero
        cases v1 with
        | int a =>
          cases v2 with
          | int b =>
            by_cases hb : b = 0
            · -- divisorSafe says divisor is non-zero; contradiction
              subst hb
              -- evalAbsExpr_sound: Val.int 0 ∈ γ(evalAbsExpr absEnv e2)
              have hv2 : Val.int 0 ∈ (evalAbsExpr absEnv e2).γ :=
                evalAbsExpr_sound env absEnv e2 (.int 0) henv (by simp [h2])
              -- The abstract result must be .int (.interval lo hi) with ¬(lo≤0≤hi)
              -- but hv2 says 0 ∈ [lo,hi] — contradiction
              cases hae : evalAbsExpr absEnv e2 with
              | int ia =>
                rw [hae] at hv2
                cases ia with
                | interval lo hi =>
                  simp only [AbsVal.γ, IntAbs.γ, Set.mem_setOf_eq] at hv2
                  obtain ⟨n, hn, heq⟩ := hv2
                  have hn0 : n = 0 := Val.int.inj heq.symm
                  subst hn0
                  -- hn : lo ≤ 0 ∧ 0 ≤ hi
                  -- hds : divisorSafe absEnv e2 = true means ¬(lo≤0 ∧ 0≤hi) as Bool
                  -- Use simp_all to derive contradiction from both
                  simp only [divisorSafe, hae] at hds
                  simp_all [Bool.not_eq_true, decide_eq_false_iff_not]
                | bot => simp [AbsVal.γ, IntAbs.γ] at hv2
                | top =>
                  -- abstract top; divisorSafe returns false for top → contradiction with hds
                  simp [divisorSafe, hae] at hds
              | bot => rw [hae] at hv2; simp [AbsVal.γ] at hv2
              | top | ptr | bool _ => simp [divisorSafe, hae] at hds
            · simp [hb] at hk
          | bool _ | ptr _ => simp at hk
        | bool _ | ptr _ => cases v2 <;> simp at hk
      | err _ => simp [h2] at hk
    | err _ => simp [h1] at hk
  | not e ih =>
    simp only [exprSafe] at hsafe
    intro ⟨k, hk⟩
    simp only [evalExpr] at hk
    cases h1 : evalExpr env e with
    | ub k1 => exact ih hsafe ⟨k1, h1⟩
    | err _ => simp [h1, mr_err_bind] at hk
    | ok v1 =>
      simp only [h1, mr_ok_bind] at hk
      split at hk <;> simp at hk
  | intToPtr e ih =>
    intro ⟨k, hk⟩
    simp [evalExpr] at hk
  | ptrToInt e ih =>
    simp only [exprSafe] at hsafe
    intro ⟨k, hk⟩
    simp only [evalExpr] at hk
    cases h1 : evalExpr env e with
    | ub k1 => exact ih hsafe ⟨k1, h1⟩
    | err _ => simp [h1, mr_err_bind] at hk
    | ok v1 =>
      simp only [h1, mr_ok_bind] at hk
      split at hk <;> simp at hk

-- ===========================================================================
-- Section 5: Transfer function soundness
-- ===========================================================================

/-- Helper: `env.set x v` is sound with respect to `absEnv.set x av`
    whenever `v ∈ av.γ`. -/
private theorem env_set_sound {env : VarEnv} {absEnv : AbsEnv}
    {x : String} {v : Val} {av : AbsVal}
    (henv : AbsEnv.sound env absEnv)
    (hv : v ∈ av.γ) :
    AbsEnv.sound (env.set x v) (absEnv.set x av) := by
  intro y vy hget
  -- hget : (env.set x v) y = some vy
  -- Unfold VarEnv.set definitionally: (env.set x v) y = if y = x then some v else env y
  have hget' : (if y = x then some v else env y) = some vy := hget
  simp only [AbsEnv.set, AbsEnv.get]
  by_cases heq : y = x
  · -- y = x: the set value is v
    simp only [heq, ite_true] at hget' ⊢
    exact Option.some.inj hget' ▸ hv
  · -- y ≠ x: unchanged
    simp only [heq, ite_false] at hget' ⊢
    exact henv y vy hget'

/-- **Soundness of the transfer function.**

    If `AbsEnv.sound s.env absEnv` and `exec fuel s stmt = .ok s'`, then
    `AbsEnv.sound s'.env (transferStmt absEnv stmt)`.

    Proved for `skip`, `assign`, and `seq`; other cases are admitted. -/
theorem transferStmt_sound
    (absEnv : AbsEnv) (s s' : State) (stmt : Stmt) (fuel : Nat)
    (henv : AbsEnv.sound s.env absEnv)
    (hexec : exec fuel s stmt = .ok s') :
    AbsEnv.sound s'.env (transferStmt absEnv stmt) := by
  induction stmt generalizing absEnv s s' fuel with
  | skip =>
    simp at hexec
    -- after simp, hexec : s = s'
    subst hexec
    -- unfold transferStmt for .skip case: transferStmt env .skip = env
    unfold transferStmt
    exact henv
  | assign x e =>
    simp [liftMR] at hexec
    cases hv : evalExpr s.env e with
    | ub k | err m => simp [hv] at hexec
    | ok v =>
      simp [hv] at hexec; subst hexec
      simp only [transferStmt]
      exact env_set_sound henv (evalAbsExpr_sound s.env absEnv e v henv hv)
  | seq s1 s2 ih1 ih2 =>
    simp at hexec
    cases hmid : exec fuel s s1 with
    | ub k | err m | timeout => simp [hmid] at hexec
    | ok smid =>
      simp [hmid] at hexec
      simp only [transferStmt]
      exact ih2 (transferStmt absEnv s1) smid s' fuel
        (ih1 absEnv s smid fuel henv hmid) hexec
  | load x ptrExpr n =>
    simp only [transferStmt]
    simp only [exec, liftMR] at hexec
    cases hp : evalExpr s.env ptrExpr with
    | err _ | ub _ => simp [hp] at hexec
    | ok vp =>
      simp only [hp] at hexec
      cases vp with
      | int _ | bool _ => simp at hexec
      | ptr p =>
        cases hload : Memory.loadNat s.mem p n with
        | err _ | ub _ => simp [hload] at hexec
        | ok nat_val =>
          simp only [hload] at hexec
          have hs : s.setVar x (.int (Int.ofNat nat_val)) = s' := Outcome.ok.inj hexec
          subst hs
          exact env_set_sound henv (by simp [AbsVal.γ])
  | store ptrExpr valExpr n =>
    simp only [transferStmt]
    simp only [exec, liftMR] at hexec
    cases hp : evalExpr s.env ptrExpr with
    | err _ | ub _ => simp [hp] at hexec
    | ok vp =>
      simp only [hp] at hexec
      cases hv : evalExpr s.env valExpr with
      | err _ | ub _ => simp [hv] at hexec
      | ok vval =>
        simp only [hv] at hexec
        cases vp <;> cases vval <;> simp at hexec
        case ptr.int p i =>
          cases hst : Memory.storeNat s.mem p i.toNat n with
          | err _ | ub _ => simp [hst] at hexec
          | ok m' =>
            simp only [hst] at hexec
            have hs : s.setMem m' = s' := Outcome.ok.inj hexec
            subst hs; exact henv
  | alloc x szExpr =>
    simp only [transferStmt]
    simp only [exec, liftMR] at hexec
    cases hsz : evalExpr s.env szExpr with
    | err _ | ub _ => simp [hsz] at hexec
    | ok vsz =>
      simp only [hsz] at hexec
      cases vsz with
      | bool _ | ptr _ => simp at hexec
      | int n =>
        simp only at hexec   -- reduce match (Val.int n) with ...
        by_cases hnn : (0 : Int) ≤ n
        · rw [if_pos hnn] at hexec
          rcases h_alloc : Memory.alloc s.mem n.toNat with ⟨m', p⟩
          rw [h_alloc] at hexec
          simp only at hexec   -- reduces let ⟨m', p⟩ := ⟨m', p⟩; ...
          have hs : (s.setVar x (.ptr p)).setMem m' = s' := Outcome.ok.inj hexec
          subst hs
          exact env_set_sound henv ⟨p, rfl⟩
        · rw [if_neg hnn] at hexec; simp at hexec
  | free ptrExpr =>
    simp only [transferStmt]
    simp only [exec, liftMR] at hexec
    cases hp : evalExpr s.env ptrExpr with
    | err _ | ub _ => simp [hp] at hexec
    | ok vp =>
      simp only [hp] at hexec
      cases vp with
      | int _ | bool _ => simp at hexec
      | ptr p =>
        cases hfr : Memory.free s.mem p with
        | err _ | ub _ => simp [hfr] at hexec
        | ok m' =>
          simp only [hfr] at hexec
          have hs : s.setMem m' = s' := Outcome.ok.inj hexec
          subst hs; exact henv
  | assert_ cond =>
    simp only [transferStmt]
    simp only [exec, liftMR] at hexec
    cases hc : evalExpr s.env cond with
    | err _ | ub _ => simp [hc] at hexec
    | ok vc =>
      simp only [hc] at hexec
      cases vc with
      | int _ | ptr _ => simp at hexec
      | bool b =>
        cases b with
        | false => simp at hexec
        | true =>
          have hs : s = s' := Outcome.ok.inj hexec
          subst hs; exact henv
  | ite cond sthen selse ih_then ih_else =>
    simp only [exec, liftMR] at hexec
    cases hc : evalExpr s.env cond with
    | err _ | ub _ => simp [hc] at hexec
    | ok vc =>
      simp only [hc] at hexec
      cases vc with
      | int _ | ptr _ => simp at hexec
      | bool b =>
        cases b with
        | true =>
          -- concrete: then branch executed; need soundness w.r.t. envThen.join envElse
          have hThen := ih_then absEnv s s' fuel henv hexec
          have hvc : Val.bool true ∈ (evalAbsExpr absEnv cond).γ :=
            evalAbsExpr_sound s.env absEnv cond (.bool true) henv hc
          have hnotff : evalAbsExpr absEnv cond ≠ .bool .ff := by
            intro h; rw [h] at hvc; simp [AbsVal.γ, BoolAbs.γ] at hvc
          unfold transferStmt
          intro x v hget
          -- Reduce envThen: since av ≠ .bool .ff, envThen = transferStmt absEnv sthen
          simp only [AbsEnv.join, AbsEnv.get]
          cases hav : evalAbsExpr absEnv cond with
          | bool ba =>
            cases ba with
            | ff => exact absurd hav hnotff
            | tt | top | bot =>
              exact absVal_join_left (hThen x v hget)
          | bot | top | int _ | ptr =>
            exact absVal_join_left (hThen x v hget)
        | false =>
          -- concrete: else branch executed; need soundness w.r.t. envThen.join envElse
          have hElse := ih_else absEnv s s' fuel henv hexec
          have hvc : Val.bool false ∈ (evalAbsExpr absEnv cond).γ :=
            evalAbsExpr_sound s.env absEnv cond (.bool false) henv hc
          have hnott : evalAbsExpr absEnv cond ≠ .bool .tt := by
            intro h; rw [h] at hvc; simp [AbsVal.γ, BoolAbs.γ] at hvc
          unfold transferStmt
          intro x v hget
          -- Reduce envElse: since av ≠ .bool .tt, envElse = transferStmt absEnv selse
          simp only [AbsEnv.join, AbsEnv.get]
          cases hav : evalAbsExpr absEnv cond with
          | bool ba =>
            cases ba with
            | tt => exact absurd hav hnott
            | ff | top | bot =>
              exact absVal_join_right (hElse x v hget)
          | bot | top | int _ | ptr =>
            exact absVal_join_right (hElse x v hget)
  | while_ _ _ =>
    -- `transferStmt env (.while_ _ _) = AbsEnv.top` by definition,
    -- and `AbsEnv.top` is sound for any concrete environment.
    unfold transferStmt
    intro x v _
    -- `(AbsEnv.top).get x = .top`; `.top.γ = Set.univ`.
    simp [AbsEnv.top, AbsEnv.get, AbsVal.γ]

end LeanMVerify.Analyser
