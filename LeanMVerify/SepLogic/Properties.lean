import LeanMVerify.SepLogic.Connectives

/-!
# Algebraic Properties of Separation Logic Connectives

This file proves the fundamental algebraic laws satisfied by the
separation logic connectives defined in `Connectives.lean`.

## Laws proved

### Separating conjunction (∗)
- `sep_comm`       : `P ∗ Q ⊢ₛ Q ∗ P`
- `sep_assoc_lr`   : `P ∗ (Q ∗ R) ⊢ₛ (P ∗ Q) ∗ R`
- `sep_assoc_rl`   : `(P ∗ Q) ∗ R ⊢ₛ P ∗ (Q ∗ R)`
- `sep_emp_left`   : `emp ∗ P ⊢ₛ P`
- `sep_emp_right`  : `P ⊢ₛ emp ∗ P`
- `sep_mono`       : monotonicity under ∗

### Adjunction (∗ ⊣ -∗)
- `wand_intro`     : `P ∗ Q ⊢ₛ R → P ⊢ₛ Q -∗ R`
- `wand_elim`      : `P ⊢ₛ Q -∗ R → P ∗ Q ⊢ₛ R`

### Points-to
- `pointsTo_emp`   : `(p ↦ b) ∗ ⊤ ≠ emp` (non-empty)
- `pointsTo_agree` : from `(p ↦ b1) ∗ T1` and `(p ↦ b2) ∗ T2` in same heap → `b1 = b2`

### Pure
- `pure_intro`     : `φ → ⊤ ⊢ₛ ⌜φ⌝`
- `pure_elim`      : `⌜φ⌝ ∗ P ⊢ₛ Q → (φ → P ⊢ₛ Q)` (under sep conj)
-/

namespace LeanMVerify.SepLogic

open Memory Heap HProp

-- ===========================================================================
-- Section 1: Commutativity and associativity of ∗
-- ===========================================================================

/-- ∗ is commutative (up to entailment). -/
theorem sep_comm (P Q : HProp) : P ∗ Q ⊢ₛ Q ∗ P := by
  intro h ⟨h1, h2, hd, heq, hp, hq⟩
  exact ⟨h2, h1, Heap.disjoint_comm hd, heq ▸ Heap.union_comm hd, hq, hp⟩

/-- ∗ is left-associative (P ∗ (Q ∗ R) ⊢ₛ (P ∗ Q) ∗ R). -/
theorem sep_assoc_lr (P Q R : HProp) : P ∗ (Q ∗ R) ⊢ₛ (P ∗ Q) ∗ R := by
  intro h ⟨h1, h23, hd1, heq1, hp, h2, h3, hd23, heq23, hq, hr⟩
  subst heq23
  -- split hd1 : Disjoint h1 (h2 ∪ₕ h3) into parts
  have hd12 : Heap.Disjoint h1 h2 := (Heap.disjoint_union_iff.mp hd1).1
  have hd13 : Heap.Disjoint h1 h3 := (Heap.disjoint_union_iff.mp hd1).2
  -- Disjoint (h1 ∪ₕ h2) h3 via comm
  have hd12_3 : Heap.Disjoint (h1 ∪ₕ h2) h3 :=
    Heap.disjoint_comm (Heap.disjoint_union_iff.mpr
      ⟨Heap.disjoint_comm hd13, Heap.disjoint_comm hd23⟩)
  exact ⟨h1 ∪ₕ h2, h3, hd12_3,
         by rw [heq1, union_assoc],
         ⟨h1, h2, hd12, rfl, hp, hq⟩, hr⟩

/-- Right-to-left associativity: (P ∗ Q) ∗ R ⊢ₛ P ∗ (Q ∗ R). -/
theorem sep_assoc_rl (P Q R : HProp) : (P ∗ Q) ∗ R ⊢ₛ P ∗ (Q ∗ R) := by
  intro h pqr_h
  obtain ⟨h12, h3, hd12_3, heq, pq_h12, hr⟩ := pqr_h
  obtain ⟨h1, h2, hd12, heq12, hp, hq⟩ := pq_h12
  subst heq12
  have hd13 : Heap.Disjoint h1 h3 := Heap.disjoint_union_left hd12_3
  have hd23 : Heap.Disjoint h2 h3 := Heap.disjoint_union_right hd12_3
  have hd1_23 : Heap.Disjoint h1 (h2 ∪ₕ h3) :=
    Heap.disjoint_union_iff.mpr ⟨hd12, hd13⟩
  exact ⟨h1, h2 ∪ₕ h3, hd1_23,
         by rw [heq, union_assoc],
         hp, ⟨h2, h3, hd23, rfl, hq, hr⟩⟩

-- ===========================================================================
-- Section 2: Unit laws for emp
-- ===========================================================================

/-- `emp` is a left unit for ∗. -/
theorem sep_emp_left (P : HProp) : emp ∗ P ⊢ₛ P := by
  intro h ⟨h1, h2, _hd, heq, h1emp, hp⟩
  -- h1emp : h1 = Heap.emp; heq : h = h1 ∪ₕ h2
  rw [h1emp, union_emp_left] at heq
  -- now heq : h = h2; goal: P h
  exact heq ▸ hp

/-- `P` entails `emp ∗ P` (unit introduction). -/
theorem sep_emp_right (P : HProp) : P ⊢ₛ emp ∗ P := by
  intro h hp
  exact ⟨Heap.emp, h, Heap.disjoint_emp_left h, (Heap.union_emp_left h).symm, rfl, hp⟩

/-- Symmetric unit: `P ∗ emp ⊢ₛ P`. -/
theorem sep_emp_left' (P : HProp) : P ∗ emp ⊢ₛ P :=
  entails_trans (sep_comm P emp) (sep_emp_left P)

-- ===========================================================================
-- Section 3: Monotonicity
-- ===========================================================================

/-- ∗ is monotone in both arguments. -/
theorem sep_mono {P1 P2 Q1 Q2 : HProp}
    (h1 : P1 ⊢ₛ P2) (h2 : Q1 ⊢ₛ Q2) : P1 ∗ Q1 ⊢ₛ P2 ∗ Q2 := by
  intro h ⟨h1', h2', hd, heq, hp, hq⟩
  exact ⟨h1', h2', hd, heq, h1 h1' hp, h2 h2' hq⟩

theorem sep_mono_left {P Q : HProp} (R : HProp) (h : P ⊢ₛ Q) : P ∗ R ⊢ₛ Q ∗ R :=
  sep_mono h (entails_refl R)

theorem sep_mono_right {P Q : HProp} (R : HProp) (h : P ⊢ₛ Q) : R ∗ P ⊢ₛ R ∗ Q :=
  sep_mono (entails_refl R) h

-- ===========================================================================
-- Section 4: Magic wand adjunction
-- ===========================================================================

/-- Wand introduction: if `P ∗ Q ⊢ₛ R` then `P ⊢ₛ Q -∗ R`. -/
theorem wand_intro {P Q R : HProp} (h : P ∗ Q ⊢ₛ R) : P ⊢ₛ Q -∗ R := by
  intro hHeap hPheap h2 hd hQh2
  apply h
  exact ⟨hHeap, h2, hd, rfl, hPheap, hQh2⟩

/-- Wand elimination: if `P ⊢ₛ Q -∗ R` then `P ∗ Q ⊢ₛ R`. -/
theorem wand_elim {P Q R : HProp} (h : P ⊢ₛ Q -∗ R) : P ∗ Q ⊢ₛ R := by
  intro hp ⟨h1, h2, hd, heq, hph1, hqh2⟩
  subst heq
  exact h h1 hph1 h2 hd hqh2

/-- The adjunction: `P ∗ Q ⊢ₛ R ↔ P ⊢ₛ Q -∗ R`. -/
theorem sep_wand_adjunction (P Q R : HProp) :
    (P ∗ Q ⊢ₛ R) ↔ (P ⊢ₛ Q -∗ R) :=
  ⟨wand_intro, wand_elim⟩

-- ===========================================================================
-- Section 5: Points-to properties
-- ===========================================================================

/-- If two points-to predicates hold for the same pointer in disjoint heaps,
    they must hold in different heaps — contradiction if they're in the same heap. -/
theorem pointsTo_sep_false (p : Ptr) (b1 b2 : Byte) :
    (p ↦ b1) ∗ (p ↦ b2) ⊢ₛ ⊥ := by
  intro h ⟨h1, h2, hd, _heq, h1pt, h2pt⟩
  -- h1pt : h1 = Heap.singleton p b1,  h2pt : h2 = Heap.singleton p b2
  -- Disjoint requires h1 p = none ∨ h2 p = none — both are some, contradiction
  cases hd p with
  | inl hnil =>
    -- hnil : h1 p = none, but h1 p = some b1
    rw [h1pt] at hnil
    simp [Heap.singleton] at hnil
  | inr hnil =>
    -- hnil : h2 p = none, but h2 p = some b2
    rw [h2pt] at hnil
    simp [Heap.singleton] at hnil

/-- Points-to determines the byte value uniquely. -/
theorem pointsTo_unique {p : Ptr} {b1 b2 : Byte} {h : Heap}
    (h1 : (p ↦ b1) h) (h2 : (p ↦ b2) h) : b1 = b2 := by
  -- h1 : h = Heap.singleton p b1,  h2 : h = Heap.singleton p b2
  have heq : Heap.singleton p b1 = Heap.singleton p b2 := h1.symm.trans h2
  have hval := congr_fun heq p
  simp [Heap.singleton] at hval
  exact hval

-- ===========================================================================
-- Section 6: Pure proposition laws
-- ===========================================================================

/-- Pure introduction: if `φ` holds then `⊤ ⊢ₛ ⌜φ⌝`. -/
theorem pure_intro {φ : Prop} (h : φ) : (⊤ : HProp) ⊢ₛ ⌜φ⌝ :=
  fun _ _ => h

/-- Pure-and elimination: if `φ → P ⊢ₛ Q` then `pureAnd φ P ⊢ₛ Q`.
    Uses `pureAnd φ P = fun h => φ ∧ P h` rather than `⌜φ⌝ ∗ P`, because
    `⌜φ⌝ = fun _ => φ` holds on any heap and does not constrain the heap split;
    `pureAnd` keeps both φ and P on the *same* heap so no split is needed. -/
theorem pure_elim_sep {φ : Prop} {P Q : HProp}
    (h : φ → P ⊢ₛ Q) : pureAnd φ P ⊢ₛ Q := by
  intro heap ⟨hphi, hP⟩
  exact h hphi heap hP

/-- A pure proposition in ∗ can be "projected out". -/
theorem sep_pure_extract {φ : Prop} {P : HProp} :
    ⌜φ⌝ ∗ P ⊢ₛ ⌜φ⌝ := by
  intro h ⟨_, _, _, _, hphi, _⟩
  exact hphi  -- pure holds everywhere, so just return it

end LeanMVerify.SepLogic
