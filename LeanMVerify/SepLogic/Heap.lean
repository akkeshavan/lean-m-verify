import LeanMVerify.Memory.Basic

/-!
# Heap Model for Separation Logic

A **heap** is a partial function `Ptr → Option Byte`.
All algebraic laws are proved by `funext` + case analysis on `Option`.
-/

namespace LeanMVerify.SepLogic

open Memory

-- ---------------------------------------------------------------------------
-- Option helpers
-- ---------------------------------------------------------------------------

private theorem orElse_eq_none_iff {α : Type} {a b : Option α} :
    (a <|> b) = none ↔ a = none ∧ b = none := by
  constructor
  · intro h
    cases a with
    | none => exact ⟨rfl, h⟩
    | some v => simp at h
  · intro ⟨ha, hb⟩; subst ha; subst hb; rfl

private theorem orElse_assoc' {α : Type} (a b c : Option α) :
    (a <|> b <|> c) = (a <|> (b <|> c)) := by
  cases a <;> rfl

-- ---------------------------------------------------------------------------
-- Heap type
-- ---------------------------------------------------------------------------

/-- A heap: a partial function from pointers to bytes.
    `h p = some b` means `p` is live and holds `b`.
    `h p = none` means `p` is not in this heap's footprint. -/
def Heap := Ptr → Option Byte

namespace Heap

theorem ext {h1 h2 : Heap} (heq : ∀ p, h1 p = h2 p) : h1 = h2 := funext heq

-- ---------------------------------------------------------------------------
-- Constructors
-- ---------------------------------------------------------------------------

/-- The empty heap: no address is live. -/
def emp : Heap := fun _ => none

/-- A singleton heap `{p ↦ b}`. -/
def singleton (p : Ptr) (b : Byte) : Heap :=
  fun q => if q = p then some b else none

-- ---------------------------------------------------------------------------
-- Membership
-- ---------------------------------------------------------------------------

/-- `p` is live in `h`. -/
def mem (p : Ptr) (h : Heap) : Prop := h p ≠ none

instance : Membership Ptr Heap := ⟨fun h p => Heap.mem p h⟩

theorem mem_iff {p : Ptr} {h : Heap} : p ∈ h ↔ ∃ b, h p = some b := by
  simp only [Membership.mem, mem]
  constructor
  · intro hne
    cases hp : h p with
    | none => exact absurd hp hne
    | some b => exact ⟨b, rfl⟩
  · intro ⟨b, hb⟩
    rw [hb]; exact Option.some_ne_none b

theorem not_mem_emp (p : Ptr) : p ∉ (emp : Heap) := by
  simp [Membership.mem, mem, emp, Heap.emp]

theorem mem_singleton_iff {p q : Ptr} {b : Byte} :
    p ∈ singleton q b ↔ p = q := by
  simp only [Membership.mem, mem, singleton]
  by_cases h : p = q <;> simp [h]

-- ---------------------------------------------------------------------------
-- Disjointness
-- ---------------------------------------------------------------------------

/-- `h1` and `h2` are disjoint: every address belongs to at most one. -/
def Disjoint (h1 h2 : Heap) : Prop :=
  ∀ p : Ptr, h1 p = none ∨ h2 p = none

theorem disjoint_comm {h1 h2 : Heap} (hd : Disjoint h1 h2) : Disjoint h2 h1 :=
  fun p => (hd p).symm

theorem disjoint_emp_left (h : Heap) : Disjoint emp h :=
  fun _ => Or.inl rfl

theorem disjoint_emp_right (h : Heap) : Disjoint h emp :=
  fun _ => Or.inr rfl

theorem disjoint_singleton_iff {p : Ptr} {b : Byte} {h : Heap} :
    Disjoint (singleton p b) h ↔ h p = none := by
  constructor
  · intro hd
    rcases hd p with h1 | h2
    · simp [singleton] at h1
    · exact h2
  · intro hn q
    by_cases heq : q = p
    · subst heq; exact Or.inr hn
    · exact Or.inl (by simp [singleton, heq])

-- ---------------------------------------------------------------------------
-- Union (left-biased)
-- ---------------------------------------------------------------------------

/-- Left-biased union: `h1 p` takes priority over `h2 p` when both are defined.
    For disjoint heaps, the bias is irrelevant and union is commutative. -/
def union (h1 h2 : Heap) : Heap :=
  fun p => h1 p <|> h2 p

scoped infixl:65 " ∪ₕ " => Heap.union

-- ---------------------------------------------------------------------------
-- Union laws
-- ---------------------------------------------------------------------------

@[simp]
theorem union_emp_left (h : Heap) : emp ∪ₕ h = h := by
  funext p; simp [union, emp]

@[simp]
theorem union_emp_right (h : Heap) : h ∪ₕ emp = h := by
  funext p; simp only [union, emp]; cases h p <;> rfl

theorem union_assoc (h1 h2 h3 : Heap) :
    (h1 ∪ₕ h2) ∪ₕ h3 = h1 ∪ₕ (h2 ∪ₕ h3) := by
  funext p; simp only [union]
  cases h1 p <;> rfl

theorem union_comm {h1 h2 : Heap} (hd : Disjoint h1 h2) :
    h1 ∪ₕ h2 = h2 ∪ₕ h1 := by
  funext p
  simp only [union]
  rcases hd p with h1n | h2n
  · rw [h1n]; cases h2 p <;> rfl
  · rw [h2n]; cases h1 p <;> rfl

theorem union_singleton_lookup {p : Ptr} {b : Byte} {h : Heap} :
    (singleton p b ∪ₕ h) p = some b := by
  simp [union, singleton]

-- ---------------------------------------------------------------------------
-- Disjoint + union interactions
-- ---------------------------------------------------------------------------

theorem disjoint_union_left {h1 h2 h3 : Heap}
    (hd : Disjoint (h1 ∪ₕ h2) h3) : Disjoint h1 h3 := by
  intro p
  rcases hd p with h | h
  · simp only [union] at h; exact Or.inl (orElse_eq_none_iff.mp h).1
  · exact Or.inr h

theorem disjoint_union_right {h1 h2 h3 : Heap}
    (hd : Disjoint (h1 ∪ₕ h2) h3) : Disjoint h2 h3 := by
  intro p
  rcases hd p with h | h
  · simp only [union] at h; exact Or.inl (orElse_eq_none_iff.mp h).2
  · exact Or.inr h

theorem disjoint_union_iff {h1 h2 h3 : Heap} :
    Disjoint h1 (h2 ∪ₕ h3) ↔ Disjoint h1 h2 ∧ Disjoint h1 h3 := by
  constructor
  · intro hd
    refine ⟨fun p => ?_, fun p => ?_⟩
    · rcases hd p with h1n | h23
      · exact Or.inl h1n
      · exact Or.inr (orElse_eq_none_iff.mp h23).1
    · rcases hd p with h1n | h23
      · exact Or.inl h1n
      · exact Or.inr (orElse_eq_none_iff.mp h23).2
  · intro ⟨hd2, hd3⟩ p
    rcases hd2 p with h1n | h2n
    · exact Or.inl h1n
    · rcases hd3 p with h1n | h3n
      · exact Or.inl h1n
      · exact Or.inr (by simp [union, h2n, h3n])

end Heap

end LeanMVerify.SepLogic
