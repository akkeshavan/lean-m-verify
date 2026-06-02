import LeanMVerify.SepLogic.Heap

/-!
# Separation Logic Connectives

Defines the connectives of separation logic as predicates over `Heap`.

## The connectives

| Connective       | Meaning                                           |
|------------------|---------------------------------------------------|
| `emp`            | The heap is empty                                 |
| `p ↦ b`          | The heap is exactly `{p → b}`                    |
| `P ∗ Q`          | The heap splits into disjoint parts for P and Q  |
| `P -∗ Q`         | For any disjoint P-heap, the combined heap is Q  |
| `∃ₕ x, P x`      | Existential over heap predicates                  |
| `⌜φ⌝`            | Pure proposition (holds on any heap)              |
| `P ⊢ₛ Q`         | Entailment: every P-heap is a Q-heap             |

## Design notes

We use a **shallow embedding**: heap predicates are Lean propositions
(`Heap → Prop`). This gives us all of Lean's logic for free and avoids
the need to define a separate assertion language. The tradeoff is that
we cannot decide or enumerate heap predicates.
-/

namespace LeanMVerify.SepLogic

open Memory Heap

-- ---------------------------------------------------------------------------
-- Heap predicates
-- ---------------------------------------------------------------------------

/-- A heap predicate is a proposition about a heap. -/
abbrev HProp := Heap → Prop

namespace HProp

-- ---------------------------------------------------------------------------
-- Entailment
-- ---------------------------------------------------------------------------

/-- `P ⊢ₛ Q`: every heap satisfying `P` also satisfies `Q`. -/
def Entails (P Q : HProp) : Prop := ∀ h, P h → Q h

scoped notation:25 P " ⊢ₛ " Q => HProp.Entails P Q

theorem entails_refl (P : HProp) : P ⊢ₛ P := fun _ hp => hp

theorem entails_trans {P Q R : HProp} (h1 : P ⊢ₛ Q) (h2 : Q ⊢ₛ R) : P ⊢ₛ R :=
  fun h hp => h2 h (h1 h hp)

-- ---------------------------------------------------------------------------
-- Empty heap
-- ---------------------------------------------------------------------------

/-- `emp` holds iff the heap is empty. -/
def emp : HProp := fun h => h = Heap.emp

-- ---------------------------------------------------------------------------
-- Points-to
-- ---------------------------------------------------------------------------

/-- `p ↦ b` holds iff the heap is exactly the singleton `{p → b}`.
    This is the **precise** points-to: it asserts ownership of exactly one byte
    and nothing else. -/
def pointsTo (p : Ptr) (b : Byte) : HProp :=
  fun h => h = Heap.singleton p b

scoped notation:50 p " ↦ " b => HProp.pointsTo p b

/-- `p ↦? b` (imprecise points-to): `p` maps to `b`, possibly with other cells. -/
def pointsToImp (p : Ptr) (b : Byte) : HProp :=
  fun h => h p = some b

scoped notation:50 p " ↦? " b => HProp.pointsToImp p b

-- ---------------------------------------------------------------------------
-- Separating conjunction
-- ---------------------------------------------------------------------------

/-- `P ∗ Q` (star / separating conjunction) holds for heap `h` if `h` can be
    split into two **disjoint** sub-heaps `h1` and `h2` such that `P h1`
    and `Q h2`.

    This is the central connective of separation logic.  It differs from
    ordinary conjunction `P ∧ Q` in that `P ∗ Q` guarantees that `P` and `Q`
    describe **non-overlapping** portions of memory. -/
def sepConj (P Q : HProp) : HProp :=
  fun h => ∃ h1 h2, Heap.Disjoint h1 h2 ∧ h = h1 ∪ₕ h2 ∧ P h1 ∧ Q h2

scoped infixr:35 " ∗ " => HProp.sepConj

-- ---------------------------------------------------------------------------
-- Separating implication (magic wand)
-- ---------------------------------------------------------------------------

/-- `P -∗ Q` (separating implication / magic wand) holds for heap `h` if:
    for every heap `h'` **disjoint** from `h` that satisfies `P`,
    the combined heap `h ∪ₕ h'` satisfies `Q`.

    The magic wand is the right adjoint of `∗`: `P ∗ Q ⊢ₛ R ↔ P ⊢ₛ Q -∗ R`. -/
def sepImpl (P Q : HProp) : HProp :=
  fun h => ∀ h', Heap.Disjoint h h' → P h' → Q (h ∪ₕ h')

scoped infixr:20 " -∗ " => HProp.sepImpl

-- ---------------------------------------------------------------------------
-- Existential and universal quantification
-- ---------------------------------------------------------------------------

/-- Existential quantification over heap predicates. -/
def hexists {α : Type} (P : α → HProp) : HProp :=
  fun h => ∃ x, P x h

scoped notation:10 "∃ₕ " x ", " P => HProp.hexists (fun x => P)

/-- Universal quantification over heap predicates. -/
def hforall {α : Type} (P : α → HProp) : HProp :=
  fun h => ∀ x, P x h

scoped notation:10 "∀ₕ " x ", " P => HProp.hforall (fun x => P)

-- ---------------------------------------------------------------------------
-- Pure propositions
-- ---------------------------------------------------------------------------

/-- Lift a pure `Prop` to a heap predicate that holds on any heap. -/
def pure (φ : Prop) : HProp := fun _ => φ

scoped notation:max "⌜" φ "⌝" => HProp.pure φ

/-- Pure and heap: `φ ∧ P h` — both a pure proposition and a heap condition. -/
def pureAnd (φ : Prop) (P : HProp) : HProp := fun h => φ ∧ P h

-- ---------------------------------------------------------------------------
-- Lattice structure
-- ---------------------------------------------------------------------------

/-- Top: holds for every heap. -/
def top : HProp := fun _ => True

/-- Bottom: holds for no heap. -/
def bot : HProp := fun _ => False

instance : Top HProp := ⟨top⟩
instance : Bot HProp := ⟨bot⟩

theorem bot_entails (P : HProp) : ⊥ ⊢ₛ P := fun _ hbot => hbot.elim

theorem entails_top (P : HProp) : P ⊢ₛ ⊤ := fun _ _ => trivial

end HProp

end LeanMVerify.SepLogic
