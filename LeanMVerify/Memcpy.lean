import LeanMVerify.MemorySafety
import LeanMVerify.TheoremProver.Examples

/-!
# Verified `memcpy` (Capstone Demo)

A 4-byte memcpy from a freshly-allocated source to a freshly-allocated
destination.  The capstone theorem `memcpy4_42_correct` proves that
after the copy, a typed load from the destination returns the
original source value.

## Program

```
.alloc "src" 4
.alloc "dst" 4                      -- allocate both up front
.store src val 4                    -- write source
.load  "v"   src 4                  -- read source
.store dst   v   4                  -- write destination
.load  "back" dst 4                 -- read destination
```

Sequencing both allocs at the front makes the proof linear: each
subsequent step refers to the state immediately produced by the
previous one, so each `loadNat_storeNat_same` application is local.

## Theorem (sorry-free)

`memcpy4_42_correct : IRTriple (s = State.init) (memcpy4Prog 42)
  (s.env.get "back" = some (.int 42))`.

The proof composes the typed-load round-trip
(`loadNat_storeNat_same`) at the source read and at the destination
read.  Both blocks are alive after the leading allocs and are
distinct (block 1 vs block 2), so no aliasing reasoning is needed
between them.
-/

namespace LeanMVerify

open LeanMVerify.Memory LeanMVerify.IR

/-- A 4-byte memcpy program: allocate both buffers, then copy one
    word from src to dst, then read it back. -/
def memcpy4Prog (val : Int) : Stmt :=
  .seq (.alloc "src" (.lit 4))
  (.seq (.alloc "dst" (.lit 4))
  (.seq (.store (.var "src") (.lit val) 4)
  (.seq (.load  "v"   (.var "src") 4)
  (.seq (.store (.var "dst") (.var "v") 4)
        (.load  "back" (.var "dst") 4)))))

/-- **memcpy correctness (4 bytes, value 42).**

    Starting from `State.init`, executing `memcpy4Prog 42` binds
    `"back"` to `(.int 42)`.  This is the first case study in the suite
    to demonstrate end-to-end byte-level transfer between two distinct
    heap blocks, using the typed-load round-trip lemma at both endpoints. -/
theorem memcpy4_42_correct :
    IRTriple
      (fun s => s = State.init)
      (memcpy4Prog 42)
      (fun s => s.env.get "back" = some (.int 42)) := by
  intro fuel s s' hs hexec
  subst hs
  simp only [memcpy4Prog, exec_seq, exec, liftMR, evalExpr,
             show (0 : Int) ≤ 4 from by decide, ite_true] at hexec
  -- State after both .alloc statements: src = ⟨1, 0⟩, dst = ⟨2, 0⟩.
  set m0  : Memory := Memory.empty
  set m1  : Memory := (Memory.alloc m0 4).1
  set m2  : Memory := (Memory.alloc m1 4).1
  set sA  : State  := ((State.init.setVar "src" (.ptr ⟨1, 0⟩)).setMem m1
                       |>.setVar "dst" (.ptr ⟨2, 0⟩)).setMem m2
  -- After .store src 42 4, isolate storeNat.
  have hexec' :
      (liftMR (Memory.storeNat sA.mem ⟨1, 0⟩ 42 4) fun mSrc =>
        liftMR (Memory.loadNat mSrc ⟨1, 0⟩ 4) fun vNat =>
        let sL : State := (sA.setMem mSrc).setVar "v" (.int (Int.ofNat vNat))
        liftMR (Memory.storeNat sL.mem ⟨2, 0⟩ (Int.ofNat vNat).toNat 4) fun mDst =>
        liftMR (Memory.loadNat mDst ⟨2, 0⟩ 4) fun backNat =>
          .ok ((sL.setMem mDst).setVar "back" (.int (Int.ofNat backNat)))) = .ok s' := by
    convert hexec using 8 <;> rfl
  cases hStSrc : Memory.storeNat sA.mem ⟨1, 0⟩ 42 4 with
  | ub _  => exfalso; rw [hStSrc] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [hStSrc] at hexec'; simp [liftMR] at hexec'
  | ok mSrc =>
    rw [hStSrc] at hexec'
    simp only [liftMR] at hexec'
    -- Round-trip: loadNat from src in mSrc returns 42.
    have hLoadSrc : Memory.loadNat mSrc ⟨1, 0⟩ 4 = .ok (42 % 2 ^ (8 * 4)) :=
      Memory.loadNat_storeNat_same sA.mem ⟨1, 0⟩ 42 4 mSrc hStSrc
    have h42 : (42 : Nat) % 2 ^ (8 * 4) = 42 := by decide
    rw [h42] at hLoadSrc
    rw [hLoadSrc] at hexec'
    simp only [liftMR] at hexec'
    -- (Int.ofNat 42).toNat = 42.
    have h42_tonat : (Int.ofNat 42).toNat = 42 := by decide
    rw [h42_tonat] at hexec'
    -- Now .store dst 42 4.  The state has sL.mem = mSrc.
    cases hStDst : Memory.storeNat
        (((sA.setMem mSrc).setVar "v" (.int (Int.ofNat 42))).mem) ⟨2, 0⟩ 42 4 with
    | ub _  => exfalso; rw [hStDst] at hexec'; simp [liftMR] at hexec'
    | err _ => exfalso; rw [hStDst] at hexec'; simp [liftMR] at hexec'
    | ok mDst =>
      rw [hStDst] at hexec'
      simp only [liftMR] at hexec'
      -- Round-trip: loadNat from dst returns 42.
      have hLoadDst : Memory.loadNat mDst ⟨2, 0⟩ 4 = .ok (42 % 2 ^ (8 * 4)) :=
        Memory.loadNat_storeNat_same _ ⟨2, 0⟩ 42 4 mDst hStDst
      rw [h42] at hLoadDst
      rw [hLoadDst] at hexec'
      simp only [liftMR, Outcome.ok.injEq] at hexec'
      subst hexec'
      simp [State.setMem, State.setVar, VarEnv.set, VarEnv.get]

end LeanMVerify
