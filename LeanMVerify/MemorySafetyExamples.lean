import LeanMVerify.MemorySafety
import LeanMVerify.TheoremProver.Examples

/-!
# Memory-Safety Examples — Demos of `MemorySafe` on Existing Programs

This file restates the existing case studies' UB-freedom theorems in
terms of the `MemorySafe` predicate, exercising the end-to-end safety
theorem from `MemorySafety.lean`.

The point is illustrative: every previously-verified case study is also
memory-safe in the new named sense.  No proof effort beyond a one-line
application of `MemorySafe_of_stmtSafe` or `MemorySafe_of_no_ub`.
-/

namespace LeanMVerify

open LeanMVerify.Memory LeanMVerify.IR LeanMVerify.Analyser

-- ===========================================================================
-- Demo 1: swap is memory-safe under the trivial precondition.
-- ===========================================================================

/-- The variable-swap program is memory-safe for any concrete state. -/
theorem swap_memory_safe :
    MemorySafe (fun _ => True) swapStmt := by
  apply MemorySafe_of_no_ub
  intro s fuel k _ h
  exact swap_safe s fuel k h

-- ===========================================================================
-- Demo 2: safeDivStmt is memory-safe under the bound precondition.
-- ===========================================================================

/-- The bounded-divisor division program is memory-safe under the
    precondition that `"x"` lies in [-100, 100]. -/
theorem safeDivStmt_memory_safe :
    MemorySafe
      (fun s => ∃ n : Int, -100 ≤ n ∧ n ≤ 100 ∧ s.env.get "x" = some (.int n))
      safeDivStmt := by
  apply MemorySafe_of_no_ub
  intro s fuel k ⟨n, hn_lo, hn_hi, hx⟩ h
  exact safeDivStmt_no_ub s n ⟨hn_lo, hn_hi⟩ hx fuel k h

-- ===========================================================================
-- Demo 3: integer increment is memory-safe under any precondition.
-- ===========================================================================

/-- The integer-increment program (`x := x + 1`) is trivially
    memory-safe because the analyser certifies it. -/
theorem increment_memory_safe :
    MemorySafe (fun _ => True) (.assign "x" (.add (.var "x") (.lit 1))) := by
  -- `stmtSafe absEnv (.assign x e) = exprSafe absEnv e`.  For
  -- `absEnv = ⊤` and `e = .add (.var "x") (.lit 1)`, both subexpressions
  -- pass `exprSafe` trivially.
  have habs : stmtSafe (fun _ => .top) (.assign "x" (.add (.var "x") (.lit 1))) = true := by
    native_decide
  have henv : ∀ s : State, AbsEnv.sound s.env (fun _ => .top) :=
    fun _ _ _ _ => trivial
  apply MemorySafe_of_no_ub
  intro s fuel k _ h
  exact stmtSafe_no_ub _ _ s (henv s) habs fuel k h

-- ===========================================================================
-- Demo 4: alloc-then-store is memory-safe via PtrDomain.
-- ===========================================================================

/-- The single-allocation program `alloc x 4` is memory-safe under any
    precondition: the IR `.alloc` is a total operation and `exprSafe`
    certifies the literal size. -/
theorem alloc_memory_safe :
    MemorySafe (fun _ => True) (.alloc "x" (.lit 4)) := by
  have habs : stmtSafe (fun _ => .top) (.alloc "x" (.lit 4)) = true := by
    native_decide
  have henv : ∀ s : State, AbsEnv.sound s.env (fun _ => .top) :=
    fun _ _ _ _ => trivial
  apply MemorySafe_of_no_ub
  intro s fuel k _ h
  exact stmtSafe_no_ub _ _ s (henv s) habs fuel k h

-- ===========================================================================
-- Demo 5: alloc+store sequence is memory-safe via end-to-end composition.
-- ===========================================================================

/-- The two-statement program `alloc x; store (var x) v 4` is memory-safe
    given a sound PtrMem mapping `x` to a 4-byte allocation in the
    intermediate state and a sound abstract environment.

    Demonstrates the `MemorySafe_seq` composition rule from
    `MemorySafety.lean`: a sequence is memory-safe when each constituent
    is memory-safe and an IR Hoare triple connects them. -/
theorem alloc_store_memory_safe_demo
    (pm : PtrMem)
    (hmid : LeanMVerify.IR.IRTriple
              (fun _ => True)
              (.alloc "x" (.lit 4))
              (fun s => AbsEnv.sound s.env (fun _ => .top) ∧ PtrMem.sound pm s))
    (hmem : stmtSafeMem pm (.store (.var "x") (.lit 42) 4) = true)
    (hvsafe : exprSafe (fun _ => .top) (.lit 42) = true) :
    MemorySafe (fun _ => True)
      (.seq (.alloc "x" (.lit 4)) (.store (.var "x") (.lit 42) 4)) := by
  apply MemorySafe_seq
  · -- alloc is memory-safe
    exact alloc_memory_safe
  · -- intermediate Hoare triple gives sound env + sound PtrMem
    exact hmid
  · -- store is memory-safe via PtrDomain
    exact MemorySafe_of_PtrMem_store (fun _ => .top) pm "x" (.lit 42) 4 hvsafe hmem

-- ===========================================================================
-- Demo 6: Round-trip — store then load returns the stored value.
-- ===========================================================================

/-- **Round-trip demonstration: a stored `Nat` value can be loaded back.**

    This exhibits the new typed-load round-trip lemmas in action: for
    any memory, pointer, value, and width, storing and then loading
    returns the stored value (modulo width truncation).  This is the
    foundational property that distinguishes a construction-only logic
    from one that supports stateful computation.

    Phrased as a memory-level equation rather than a Hoare triple to
    keep the demonstration crisp and independent of variable plumbing. -/
theorem store_load_roundtrip_demo
    (m : Memory) (p : Ptr) (v n : Nat) (m' : Memory)
    (hstore : Memory.storeNat m p v n = .ok m') :
    Memory.loadNat m' p n = .ok (v % 2 ^ (8 * n)) :=
  Memory.loadNat_storeNat_same m p v n m' hstore

/-- **Pointer round-trip demonstration.**

    Storing a pointer `q` at address `p` and loading it back returns
    exactly `q`.  This is the pointer-typed analogue of the above and
    is what unlocks real `ptrByte`-based heap data structures
    (linked lists, trees with parent pointers) in subsequent case
    studies. -/
theorem store_load_ptr_roundtrip_demo
    (m : Memory) (p q : Ptr) (m' : Memory)
    (hstore : Memory.storePtr m p q = .ok m') :
    Memory.loadPtr m' p = .ok q :=
  Memory.loadPtr_storePtr_same m p q m' hstore

end LeanMVerify
