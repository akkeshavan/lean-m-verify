import LeanMVerify.SepLogic.Properties

/-!
# Hoare Triples in Separation Logic

Defines **partial-correctness Hoare triples** `⟪P⟫ c ⟪Q⟫` over abstract
commands `Command = Heap → Option Heap`, and proves the structural rules.

## Commands

A `Command` is an abstract computation that either:
- Produces a new heap (`some h'`) — normal termination, or
- Fails (`none`) — runtime error.

UB (undefined behavior) is handled at the Memory layer.
Divergence is allowed by partial correctness.

## Structural rules proved

| Rule           | Statement                                                     |
|----------------|---------------------------------------------------------------|
| `skip`         | `⟪P⟫ skip ⟪P⟫`                                              |
| `consequence`  | `P' ⊢ₛ P → ⟪P⟫ c ⟪Q⟫ → Q ⊢ₛ Q' → ⟪P'⟫ c ⟪Q'⟫`           |
| `frame`        | `⟪P⟫ c ⟪Q⟫ → ⟪P ∗ R⟫ c ⟪Q ∗ R⟫` (with locality)           |
| `seq`          | `⟪P⟫ c1 ⟪R⟫ → ⟪R⟫ c2 ⟪Q⟫ → ⟪P⟫ c1 ; c2 ⟪Q⟫`            |
| `ex_intro`     | `⟪P x⟫ c ⟪Q⟫ → ⟪∃ₕ x, P x⟫ c ⟪Q⟫`                        |
-/

namespace LeanMVerify.SepLogic

open Memory Heap HProp

-- ---------------------------------------------------------------------------
-- Commands
-- ---------------------------------------------------------------------------

/-- A command is a partial function from heaps to heaps.
    `none` = the command fails (well-defined error; not UB).
    `some h'` = the command succeeds, producing heap `h'`. -/
abbrev Command := Heap → Option Heap

/-- Sequential composition of commands. -/
def seqCmd (c1 c2 : Command) : Command :=
  fun h => c1 h >>= c2

/-- The skip command: leaves the heap unchanged. -/
def skipCmd : Command := fun h => some h

/-- The failing command: always fails (models unreachable code). -/
def failCmd : Command := fun _ => none

-- ---------------------------------------------------------------------------
-- Hoare triple
-- ---------------------------------------------------------------------------

/-- Partial-correctness Hoare triple: `⟪P⟫ c ⟪Q⟫`.

    Meaning: for every heap `h` satisfying `P`, if `c h = some h'`
    (the command terminates normally), then `h'` satisfies `Q`.
    If `c h = none` (the command fails), no obligation is imposed. -/
def HoareTriple (P : HProp) (c : Command) (Q : HProp) : Prop :=
  ∀ h h', P h → c h = some h' → Q h'

-- Intended notation: ⊨ {P} c {Q}  (written as HoareTriple P c Q in Lean)

-- ---------------------------------------------------------------------------
-- Basic specifications
-- ---------------------------------------------------------------------------

/-- Skip leaves any predicate invariant. -/
theorem skip_spec (P : HProp) : HoareTriple P skipCmd P :=
  fun h h' hPh hc => by simp [skipCmd] at hc; subst hc; exact hPh

/-- Failing command satisfies any postcondition (vacuously). -/
theorem fail_spec (P Q : HProp) : HoareTriple P failCmd Q :=
  fun _ _ _ hc => by simp [failCmd] at hc

-- ---------------------------------------------------------------------------
-- Consequence rule
-- ---------------------------------------------------------------------------

/-- Consequence: strengthen the precondition and/or weaken the postcondition.
    This is the rule that connects abstract specifications to concrete ones. -/
theorem consequence {P P' Q Q' : HProp} {c : Command}
    (hpre  : P ⊢ₛ P')
    (hspec : HoareTriple P' c Q')
    (hpost : Q' ⊢ₛ Q) :
    HoareTriple P c Q :=
  fun h h' hPh hc => hpost h' (hspec h h' (hpre h hPh) hc)

/-- Precondition strengthening. -/
theorem pre_strengthen {P P' Q : HProp} {c : Command}
    (h : P ⊢ₛ P') (hspec : HoareTriple P' c Q) : HoareTriple P c Q :=
  consequence h hspec (entails_refl Q)

/-- Postcondition weakening. -/
theorem post_weaken {P Q Q' : HProp} {c : Command}
    (hspec : HoareTriple P c Q) (h : Q ⊢ₛ Q') : HoareTriple P c Q' :=
  consequence (entails_refl P) hspec h

-- ---------------------------------------------------------------------------
-- Frame rule
-- ---------------------------------------------------------------------------

/-- **Locality condition** for a command `c`:
    If `c` succeeds on heap `h1` and `h2` is disjoint from `h1`,
    then `c` succeeds on `h1 ∪ₕ h2` with the same output extended by `h2`.

    This formalizes the idea that `c` only reads/writes within its footprint. -/
def IsLocal (c : Command) : Prop :=
  ∀ h1 h2 h1' : Heap,
    Heap.Disjoint h1 h2 →
    c h1 = some h1' →
    c (h1 ∪ₕ h2) = some (h1' ∪ₕ h2) ∧ Heap.Disjoint h1' h2

/-- **Safety monotonicity** for a command `c`:
    If `c` fails on `h1`, it also fails on any extension `h1 ∪ₕ h2`.
    (Equivalently: if `c (h1 ∪ₕ h2)` succeeds, then `c h1` must also succeed.) -/
def IsSafetyMono (c : Command) : Prop :=
  ∀ h1 h2 : Heap, Heap.Disjoint h1 h2 → c h1 = none → c (h1 ∪ₕ h2) = none

/-- **Frame rule**: the central rule of separation logic.

    If `c` is local (IsLocal) then `⟪P⟫ c ⟪Q⟫` lifts to `⟪P ∗ R⟫ c ⟪Q ∗ R⟫`.
    The frame `R` describes resources that `c` does not touch. -/
theorem frame {P Q R : HProp} {c : Command}
    (hspec  : HoareTriple P c Q)
    (hlocal : IsLocal c)
    (hmono  : IsSafetyMono c) :
    HoareTriple (P ∗ R) c (Q ∗ R) := by
  intro h h' ⟨h1, h2, hd, heq, hp, hr⟩ hc
  subst heq
  -- Step 1: c h1 must succeed (by safety monotonicity contrapositive)
  have hstep1 : ∃ h1', c h1 = some h1' := by
    by_contra hall
    push_neg at hall
    have hfail : c h1 = none := Option.eq_none_iff_forall_not_mem.mpr (by simp [hall])
    exact absurd (hmono h1 h2 hd hfail) (by simp [hc])
  obtain ⟨h1', hc1⟩ := hstep1
  -- Step 2: locality gives c (h1 ∪ₕ h2) = some (h1' ∪ₕ h2) and Disjoint h1' h2
  obtain ⟨hc12, hd'⟩ := hlocal h1 h2 h1' hd hc1
  -- Step 3: h' = h1' ∪ₕ h2
  have heq2 : h' = h1' ∪ₕ h2 := Option.some.inj (hc.symm.trans hc12)
  subst heq2
  -- Step 4: assemble the postcondition
  exact ⟨h1', h2, hd', rfl, hspec h1 h1' hp hc1, hr⟩

-- ---------------------------------------------------------------------------
-- Sequencing rule
-- ---------------------------------------------------------------------------

/-- Sequential composition: if `⟪P⟫ c1 ⟪R⟫` and `⟪R⟫ c2 ⟪Q⟫`, then
    `⟪P⟫ (c1 ; c2) ⟪Q⟫`. -/
theorem seq {P Q R : HProp} {c1 c2 : Command}
    (h1 : HoareTriple P c1 R) (h2 : HoareTriple R c2 Q) :
    HoareTriple P (seqCmd c1 c2) Q := by
  intro h h' hPh hc
  simp only [seqCmd] at hc
  cases hstep : c1 h with
  | none => simp [hstep] at hc
  | some hmid =>
    simp only [hstep, seqCmd] at hc
    exact h2 hmid h' (h1 h hmid hPh hstep) hc

-- ---------------------------------------------------------------------------
-- Existential and pure rules
-- ---------------------------------------------------------------------------

/-- Existential introduction in precondition. -/
theorem ex_intro {α : Type} {P : α → HProp} {Q : HProp} {c : Command}
    (h : ∀ x, HoareTriple (P x) c Q) :
    HoareTriple (∃ₕ x, P x) c Q :=
  fun heap h' ⟨x, hPx⟩ hc => h x heap h' hPx hc

/-- Pure precondition: if `φ → ⦃P⦄ c ⦃Q⦄`, then `⦃pureAnd φ P⦄ c ⦃Q⦄`.
    Uses `pureAnd φ P = fun h => φ ∧ P h` rather than `⌜φ⌝ ∗ P` because
    `⌜φ⌝ = fun _ => φ` holds on any heap and provides no heap constraint,
    making it impossible to recover `P heap` from `P h2` after a heap split.
    `pureAnd` avoids the split entirely. -/
theorem pure_pre {φ : Prop} {P Q : HProp} {c : Command}
    (h : φ → HoareTriple P c Q) :
    HoareTriple (pureAnd φ P) c Q := by
  intro heap h' ⟨hphi, hP⟩ hc
  exact h hphi heap h' hP hc

-- ---------------------------------------------------------------------------
-- Derived: frame variant without safety monotonicity (for total commands)
-- ---------------------------------------------------------------------------

/-- A **total** command always succeeds. -/
def IsTotal (c : Command) : Prop := ∀ h, c h ≠ none

theorem isSafetyMono_of_total {c : Command} (htotal : IsTotal c) :
    IsSafetyMono c := by
  intro h1 h2 hd hfail
  exact absurd hfail (htotal h1)

/-- Frame rule for total commands (no safety monotonicity hypothesis needed). -/
theorem frame_total {P Q R : HProp} {c : Command}
    (hspec   : HoareTriple P c Q)
    (hlocal  : IsLocal c)
    (htotal  : IsTotal c) :
    HoareTriple (P ∗ R) c (Q ∗ R) :=
  frame hspec hlocal (isSafetyMono_of_total htotal)

end LeanMVerify.SepLogic
