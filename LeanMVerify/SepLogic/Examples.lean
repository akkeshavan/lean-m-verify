import LeanMVerify.SepLogic.HoareTriple

/-!
# Separation Logic Example: Single-Byte Write

Demonstrates the `↦` and `∗` connectives with a concrete SepLogic proof.

## The `writeCmd` command

`writeCmd p b` overwrites pointer `p` with byte `b`, leaving all other cells
unchanged.  We prove:

1. **`write_spec`**: `HoareTriple (p ↦ b0) (writeCmd p b) (p ↦ b)`
   — writing `b` to `p` transforms ownership of `p` from byte `b0` to byte `b`.

2. **`write_frame`**: `HoareTriple ((p ↦ b0) ∗ R) (writeCmd p b) ((p ↦ b) ∗ R)`
   — the write is local: any disjoint resource `R` is preserved.
   This is a direct proof of the frame-rule instance without going through `IsLocal`.
-/

namespace LeanMVerify.SepLogic

open Memory Heap HProp

-- ===========================================================================
-- The write command
-- ===========================================================================

/-- `writeCmd p b` maps every heap `h` to the heap that agrees with `h` everywhere
    except at `p`, where it stores `b`.  The command always succeeds. -/
def writeCmd (p : Ptr) (b : Byte) : Command :=
  fun h => some (fun q => if q = p then some b else h q)

-- ===========================================================================
-- Specification 1: precise points-to
-- ===========================================================================

/-- **Write specification**.
    Pre:  the heap is exactly `{p → b0}` (written `p ↦ b0`).
    Post: the heap is exactly `{p → b}`  (written `p ↦ b`).

    This is a *precise* triple: the precondition asserts exclusive ownership
    of exactly one byte at `p`. -/
theorem write_spec (p : Ptr) (b0 b : Byte) :
    HoareTriple (p ↦ b0) (writeCmd p b) (p ↦ b) := by
  intro h h' hp hc
  -- Reduce writeCmd: hc becomes `(fun q => if q = p then some b else h q) = h'`
  simp only [writeCmd, Option.some.injEq] at hc
  subst hc
  -- hp : h = Heap.singleton p b0
  simp only [pointsTo] at hp ⊢
  subst hp
  -- Goal: (fun q => if q = p then some b else Heap.singleton p b0 q)
  --          = Heap.singleton p b
  funext q
  by_cases hq : q = p
  · subst hq; simp [Heap.singleton]
  · simp [hq, Heap.singleton]

-- ===========================================================================
-- Specification 2: frame rule instance
-- ===========================================================================

/-- **Write frame rule**.
    Pre:  `p ↦ b0 ∗ R`  — own `p` and some disjoint resource `R`.
    Post: `p ↦ b  ∗ R`  — `p` is updated; `R` is untouched.

    Proof strategy: unfold `∗`, extract the singleton sub-heap for `p`,
    use disjointness to confirm `h2 p = none`, reconstruct the result
    heap as `Heap.singleton p b ∪ₕ h2`, and reassemble `∗`. -/
theorem write_frame (p : Ptr) (b0 b : Byte) (R : HProp) :
    HoareTriple ((p ↦ b0) ∗ R) (writeCmd p b) ((p ↦ b) ∗ R) := by
  intro h h' ⟨h1, h2, hd, heq, hp1, hr⟩ hc
  subst heq
  -- hp1 : h1 = Heap.singleton p b0
  simp only [pointsTo] at hp1
  subst hp1
  -- From disjointness: h2 p must be none (since Heap.singleton p b0 occupies p)
  have hh2p : h2 p = none := by
    rcases hd p with h1n | h2n
    · simp [Heap.singleton] at h1n   -- Heap.singleton p b0 p = some b0 ≠ none
    · exact h2n
  -- Reduce writeCmd
  simp only [writeCmd, Option.some.injEq] at hc
  subst hc
  -- Show the new heap equals Heap.singleton p b ∪ₕ h2
  have hresult :
      (fun q => if q = p then some b else (Heap.singleton p b0 ∪ₕ h2) q) =
      Heap.singleton p b ∪ₕ h2 := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [Heap.union, Heap.singleton, hh2p]
    · simp [hq, Heap.union, Heap.singleton]
  rw [hresult]
  -- Reassemble: split into Heap.singleton p b and h2
  exact ⟨Heap.singleton p b, h2,
         by rw [Heap.disjoint_singleton_iff]; exact hh2p,
         rfl, rfl, hr⟩

end LeanMVerify.SepLogic
