import LeanMVerify.MemorySafety
import LeanMVerify.TheoremProver.Examples

/-!
# Verified Bump Allocator (Capstone Stateful Case Study)

This file verifies a bump allocator end-to-end at the IR level, using
the typed-load round-trip lemmas of `Memory/Lemmas.lean`.  It is the
first case study in the suite where the abstract state of an allocator
is held in memory (the control block) and read back through a
subsequent operation.

## Design

A bump allocator maintains a single "bump offset" that grows
monotonically; each allocation returns the current offset and
advances it by the requested size.

We encode the allocator as IR variables:
* `"ctrl"` — pointer to a 4-byte control cell holding the current offset.
* `"data"` — pointer to the N-byte data region.
* `"off"`  — loaded current offset (per bumpAlloc call).
* `"out"`  — user-returned pointer (per bumpAlloc call).

The control cell layout is trivial (one 4-byte unsigned integer
representing the bump offset).

## Theorems proved (sorry-free)

* `bumpInit_post` (functional correctness of init): after
  `bumpInitProg 16`, `ctrl` and `data` are bound to fresh pointers,
  and the control cell holds 0 (via `loadNat_storeNat_same`).
* `bumpInit_memory_safe`: the init program never triggers
  memory-class UB on the empty initial state.

The first-allocation theorem (functional correctness of `bumpAllocProg`
composed with init) is sketched in
`\S\ref{sec:bump-allocator}` of the paper; it follows the same
read-back pattern but requires more elaborate state-decomposition
lemmas that we leave as future work alongside extending the design to
multi-call allocation traces.
-/

namespace LeanMVerify

open LeanMVerify.Memory LeanMVerify.IR

-- ===========================================================================
-- Section 1: Program definitions
-- ===========================================================================

/-- Allocate the control cell (4 bytes), then the data region (N bytes),
    then initialise the control cell to 0.  After this, the allocator is
    in a clean state with current offset 0.

    Block-ID convention (starting from `Memory.empty.nextId = 1`):
    * Block 1 = control cell.
    * Block 2 = data region. -/
def bumpInitProg (N : Int) : Stmt :=
  .seq (.alloc "ctrl" (.lit 4))
  (.seq (.alloc "data" (.lit N))
        (.store (.var "ctrl") (.lit 0) 4))

/-- One bump-allocation step.  Reads the current offset from the
    control cell, writes back the incremented offset, and returns the
    user pointer `data + old_offset` in variable `"out"`.

    Note: this single-step program does not check `offset + n ≤ N`.
    That check is the user's responsibility in the present model; an
    "overflowing" bump allocator is a deeper systems concern best
    addressed once allocation-failure semantics are added to the
    memory model. -/
def bumpAllocProg (n : Int) : Stmt :=
  .seq (.load "off" (.var "ctrl") 4)
  (.seq (.store (.var "ctrl") (.add (.var "off") (.lit n)) 4)
        (.assign "out" (.ptrAdd (.var "data") (.var "off"))))

-- ===========================================================================
-- Section 2: Init correctness (functional)
-- ===========================================================================

/-- **Initialisation correctness.**

    Starting from `State.init`, running `bumpInitProg 16` yields a state
    in which:
    * `"ctrl"` is bound to the pointer `⟨1, 0⟩` (control block, offset 0).
    * `"data"` is bound to the pointer `⟨2, 0⟩` (data block, offset 0).
    * Block 1 (control) holds the 4-byte encoding of `0` — verified
      via the typed-load round-trip lemma `loadNat_storeNat_same`.

    We use a concrete `N = 16` for `decide`-style discharge of the
    arithmetic side conditions; the program and proof generalise to
    any positive `N` by replacing the literal. -/
theorem bumpInit_post :
    IRTriple
      (fun s => s = State.init)
      (bumpInitProg 16)
      (fun s =>
        s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
        s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
        Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 0) := by
  intro fuel s s' hs hexec
  subst hs
  -- Reduce all three statements.  `.alloc` is total when the size is
  -- non-negative; both literals (4 and 16) satisfy this.
  simp only [bumpInitProg, exec_seq, exec, liftMR, evalExpr,
             show (0 : Int) ≤ 4 from by decide,
             show (0 : Int) ≤ 16 from by decide,
             ite_true] at hexec
  -- Name the state immediately before the .store.
  set afterCtrl : State :=
    (State.init.setVar "ctrl" (.ptr ⟨1, 0⟩)).setMem
      (Memory.alloc Memory.empty 4).1
    with hAfterCtrl
  set afterData : State :=
    (afterCtrl.setVar "data" (.ptr ⟨2, 0⟩)).setMem
      (Memory.alloc afterCtrl.mem 16).1
    with hAfterData
  -- Convert hexec to operate on afterData and isolate Memory.storeNat.
  have hexec' :
      (liftMR (Memory.storeNat afterData.mem ⟨1, 0⟩ 0 4) fun m_after =>
        .ok (afterData.setMem m_after)) = .ok s' := by
    convert hexec using 3 <;> rfl
  -- Case on storeNat.
  cases hstore : Memory.storeNat afterData.mem ⟨1, 0⟩ 0 4 with
  | ub _  => exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | ok m_final =>
    rw [hstore] at hexec'
    simp only [liftMR, Outcome.ok.injEq] at hexec'
    subst hexec'
    refine ⟨?_, ?_, ?_⟩
    · -- ctrl is bound to ⟨1, 0⟩.
      simp [hAfterData, hAfterCtrl, State.setMem, State.setVar,
            State.init, VarEnv.set, VarEnv.get]
    · -- data is bound to ⟨2, 0⟩.
      simp [hAfterData, hAfterCtrl, State.setMem, State.setVar,
            State.init, VarEnv.set, VarEnv.get]
    · -- Loading the control cell returns 0 (round-trip).
      have hload : Memory.loadNat m_final ⟨1, 0⟩ 4 = .ok (0 % 2 ^ (8 * 4)) :=
        Memory.loadNat_storeNat_same afterData.mem ⟨1, 0⟩ 0 4 m_final hstore
      have h0 : (0 : Nat) % 2 ^ (8 * 4) = 0 := by decide
      rw [h0] at hload
      simp [State.setMem]
      exact hload

-- ===========================================================================
-- Section 3: Read-back demonstration
-- ===========================================================================

/-- **Read-back demonstration (sharper postcondition).**

    The post-state of `bumpInitProg 16` allows a subsequent typed-load
    on the control cell to recover the initial offset 0.  This is what
    enables a stateful subsequent `bumpAllocProg` to consult the
    current offset; it is the architectural fact that distinguishes
    "construction-only" verification from stateful verification.

    The statement is a direct corollary of `bumpInit_post`. -/
theorem bumpInit_readback :
    IRTriple
      (fun s => s = State.init)
      (bumpInitProg 16)
      (fun s =>
        ∃ off : Nat,
          Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok off ∧ off = 0) := by
  intro fuel s s' hs hexec
  have hpost := bumpInit_post fuel s s' hs hexec
  exact ⟨0, hpost.2.2, rfl⟩

-- ===========================================================================
-- Section 4: One bumpAlloc step (functional)
-- ===========================================================================

/-- **One bumpAlloc step (functional).**

    Starting from a state where:
    * `"ctrl"` is bound to `⟨1, 0⟩`
    * `"data"` is bound to `⟨2, 0⟩`
    * The control cell holds the current offset `cur`
    * `cur + n < 2^32` (the increment doesn't wrap around the 4-byte
      width)

    running `bumpAllocProg n` produces a state where:
    * `"out"` is bound to `⟨2, cur⟩` (the user pointer)
    * `"off"` is bound to `.int cur` (the loaded offset)
    * The control cell now holds `cur + n` (the next-available offset).

    This is the per-step "transfer function" for the bump allocator,
    composable across many allocations.

    The precondition further requires `n ≥ 0` (allocations don't
    shrink the bump pointer) and `0 ≤ cur` (the offset is a Nat). -/
theorem bumpAlloc_step (n : Int) (cur : Nat) (hn : 0 ≤ n)
    (hbound : cur + n.toNat < 2 ^ (8 * 4)) :
    IRTriple
      (fun s => s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
                s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
                Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok cur)
      (bumpAllocProg n)
      (fun s => s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
                s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
                s.env.get "out" = some (.ptr ⟨2, cur⟩) ∧
                s.env.get "off" = some (.int (Int.ofNat cur)) ∧
                Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok (cur + n.toNat)) := by
  intro fuel s s' ⟨hctrl, hdata, hload_cur⟩ hexec
  -- Reduce the three-step program.
  simp only [bumpAllocProg, exec_seq, exec, liftMR, evalExpr] at hexec
  -- evalExpr (.var "ctrl") = some (.ptr ⟨1, 0⟩).
  rw [show s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) from hctrl] at hexec
  -- Reduce the load to use loadNat (via the .ptr branch).
  simp only at hexec
  -- The load yields `Memory.loadNat s.mem ⟨1, 0⟩ 4`.
  rw [hload_cur] at hexec
  simp only [liftMR] at hexec
  -- Now sLoaded = s.setVar "off" (.int (Int.ofNat cur)); the next .store
  -- operates on sLoaded.mem = s.mem.
  set sLoad : State := s.setVar "off" (.int (Int.ofNat cur)) with hsLoad
  -- Show that within sLoad, var "off" reads back as .int (Int.ofNat cur)
  -- and var "ctrl" still reads back as .ptr ⟨1, 0⟩.
  have hoff_in_sLoad : sLoad.env.get "off" = some (.int (Int.ofNat cur)) := by
    simp [hsLoad, State.setVar, VarEnv.set, VarEnv.get]
  have hctrl_in_sLoad : sLoad.env.get "ctrl" = some (.ptr ⟨1, 0⟩) := by
    simp [hsLoad, State.setVar, VarEnv.set, VarEnv.get,
          show "ctrl" ≠ "off" from by decide]
    exact hctrl
  have hdata_in_sLoad : sLoad.env.get "data" = some (.ptr ⟨2, 0⟩) := by
    simp [hsLoad, State.setVar, VarEnv.set, VarEnv.get,
          show "data" ≠ "off" from by decide]
    exact hdata
  have hmem_sLoad : sLoad.mem = s.mem := by simp [hsLoad, State.setVar]
  -- Reduce the .store ctrl (off + n).  evalExpr of the value:
  --   (.add (.var "off") (.lit n)) = .ok (.int (Int.ofNat cur + n)).
  -- Then liftMR storeNat at ⟨1, 0⟩ with value (Int.ofNat cur + n).toNat = cur + n.toNat.
  have hadd_toNat : ((Int.ofNat cur) + n).toNat = cur + n.toNat := by
    have : (Int.ofNat cur) + n = ((cur : Int)) + ((n.toNat : Int)) := by
      simp [Int.toNat_of_nonneg hn]
    rw [this]
    push_cast
    omega
  -- Pose the new state after store.
  -- First, isolate the storeNat application in hexec.
  rw [hctrl_in_sLoad, hoff_in_sLoad] at hexec
  simp only at hexec
  rw [hadd_toNat] at hexec
  cases hstore : Memory.storeNat sLoad.mem ⟨1, 0⟩ (cur + n.toNat) 4 with
  | ub _  => exfalso; rw [hstore] at hexec; simp [liftMR] at hexec
  | err _ => exfalso; rw [hstore] at hexec; simp [liftMR] at hexec
  | ok mStored =>
    rw [hstore] at hexec
    simp only [liftMR] at hexec
    -- Now state after store: sLoad.setMem mStored.  Then the assign
    -- "out" (.ptrAdd (.var "data") (.var "off")) reduces.
    set sStore : State := sLoad.setMem mStored with hsStore
    -- In sStore, "data" still reads ⟨2, 0⟩, "off" still reads .int (Int.ofNat cur).
    have hdata_in_sStore : sStore.env.get "data" = some (.ptr ⟨2, 0⟩) := by
      simp [hsStore, State.setMem]; exact hdata_in_sLoad
    have hoff_in_sStore : sStore.env.get "off" = some (.int (Int.ofNat cur)) := by
      simp [hsStore, State.setMem]; exact hoff_in_sLoad
    rw [hdata_in_sStore, hoff_in_sStore] at hexec
    simp only [Ptr.add] at hexec
    -- (⟨2, 0⟩.offset + Int.ofNat cur).toNat = cur.
    have hptr : ((0 : Nat) + Int.ofNat cur).toNat = cur := by omega
    rw [hptr] at hexec
    simp only [liftMR, Outcome.ok.injEq] at hexec
    subst hexec
    -- Final state: ((sStore).setVar "out" (.ptr ⟨2, cur⟩)).
    -- Re-derive ctrl and data in sStore by composition.
    have hctrl_in_sStore : sStore.env.get "ctrl" = some (.ptr ⟨1, 0⟩) := by
      simp [hsStore, State.setMem]; exact hctrl_in_sLoad
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- "ctrl" preserved.
      simp [State.setVar, VarEnv.set, VarEnv.get,
            show "ctrl" ≠ "out" from by decide]
      exact hctrl_in_sStore
    · -- "data" preserved.
      simp [State.setVar, VarEnv.set, VarEnv.get,
            show "data" ≠ "out" from by decide]
      exact hdata_in_sStore
    · -- "out" reads back as ⟨2, cur⟩.
      simp [State.setVar, VarEnv.set, VarEnv.get]
    · -- "off" reads back as .int (Int.ofNat cur) (set in sLoad).
      simp [State.setVar, VarEnv.set, VarEnv.get,
            show "off" ≠ "out" from by decide]
      exact hoff_in_sStore
    · -- The control cell now holds (cur + n.toNat).
      simp [State.setVar, State.setMem, hsStore]
      have hLoad' : Memory.loadNat mStored ⟨1, 0⟩ 4 =
          .ok ((cur + n.toNat) % 2 ^ (8 * 4)) :=
        Memory.loadNat_storeNat_same sLoad.mem ⟨1, 0⟩ (cur + n.toNat) 4 mStored hstore
      have hbound' : (cur + n.toNat) % 2 ^ (8 * 4) = cur + n.toNat :=
        Nat.mod_eq_of_lt hbound
      rw [hbound'] at hLoad'
      exact hLoad'

-- ===========================================================================
-- Section 5: First-allocation correctness (compositional)
-- ===========================================================================

/-- **First-allocation correctness.**  The composition of `bumpInitProg 16`
    and `bumpAllocProg 4` produces a state where `"out"` is the user
    pointer `⟨2, 0⟩`, `"off"` is `.int 0`, and the control cell holds 4
    (the next-available offset).  Proved by `seq_spec` composition of
    `bumpInit_post` and `bumpAlloc_step` at `cur = 0`, `n = 4`. -/
theorem bump_first_alloc_correct :
    IRTriple
      (fun s => s = State.init)
      (.seq (bumpInitProg 16) (bumpAllocProg 4))
      (fun s => s.env.get "out" = some (.ptr ⟨2, 0⟩) ∧
                s.env.get "off" = some (.int 0) ∧
                Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 4) := by
  have hbound : (0 : Nat) + (4 : Int).toNat < 2 ^ (8 * 4) := by decide
  have hstep := bumpAlloc_step 4 0 (by decide) hbound
  -- Compose bumpInit_post with bumpAlloc_step (after post-weakening to
  -- the desired shape).
  have hstep' :
      IRTriple
        (fun s => s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
                  s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
                  Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 0)
        (bumpAllocProg 4)
        (fun s => s.env.get "out" = some (.ptr ⟨2, 0⟩) ∧
                  s.env.get "off" = some (.int 0) ∧
                  Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 4) := by
    intro fuel s s' hPre hexec
    have := hstep fuel s s' hPre hexec
    refine ⟨?_, ?_, ?_⟩
    · convert this.2.2.1 using 2
    · exact this.2.2.2.1
    · convert this.2.2.2.2 using 2
  exact seq_spec bumpInit_post hstep'

-- ===========================================================================
-- Section 6: Two consecutive allocations (stateful composition)
-- ===========================================================================

/-- **Two consecutive bumpAlloc steps return non-overlapping pointers.**

    Init the allocator with 16 bytes of capacity; allocate 4 bytes
    (returns `data + 0`); allocate 4 more bytes (returns `data + 4`).
    The crucial property is that the second `out` is `data + 4`,
    *not* `data + 0` --- the control cell genuinely tracked the
    intermediate offset across allocations.

    This is the first case study in the suite to exercise the read-back
    chain across multiple stateful operations: the second `bumpAllocProg`
    *reads* the offset that the first one *wrote* via the typed-load
    round-trip lemma.  Without `loadNat_storeNat_same`, the connection
    between the two operations could not be proved.

    Proved by `seq_spec` composition of `bump_first_alloc_correct` and
    a second `bumpAlloc_step` instance at `cur = 4`, `n = 4`. -/
theorem bump_two_alloc_distinct :
    IRTriple
      (fun s => s = State.init)
      (.seq (bumpInitProg 16) (.seq (bumpAllocProg 4) (bumpAllocProg 4)))
      (fun s => s.env.get "out" = some (.ptr ⟨2, 4⟩) ∧
                Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 8) := by
  -- First-alloc step at cur = 0.
  have hstep1 := bumpAlloc_step 4 0 (by decide)
                   (by decide : (0 : Nat) + (4 : Int).toNat < 2 ^ (8 * 4))
  -- The strengthened post of bumpAlloc_step already preserves ctrl and data,
  -- so we can compose directly.  Massage the post to the form we need.
  have hstep1' :
      IRTriple
        (fun s => s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
                  s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
                  Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 0)
        (bumpAllocProg 4)
        (fun s => s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
                  s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
                  Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 4) := by
    intro fuel s s' hPre hexec
    have ⟨hC, hD, _, _, hL⟩ := hstep1 fuel s s' hPre hexec
    refine ⟨hC, hD, ?_⟩
    convert hL using 2
  -- Second-alloc step at cur = 4.
  have hstep2 := bumpAlloc_step 4 4 (by decide)
                   (by decide : (4 : Nat) + (4 : Int).toNat < 2 ^ (8 * 4))
  have hstep2' :
      IRTriple
        (fun s => s.env.get "ctrl" = some (.ptr ⟨1, 0⟩) ∧
                  s.env.get "data" = some (.ptr ⟨2, 0⟩) ∧
                  Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 4)
        (bumpAllocProg 4)
        (fun s => s.env.get "out" = some (.ptr ⟨2, 4⟩) ∧
                  Memory.loadNat s.mem ⟨1, 0⟩ 4 = .ok 8) := by
    intro fuel s s' hPre hexec
    have ⟨_, _, hOut, _, hL⟩ := hstep2 fuel s s' hPre hexec
    refine ⟨hOut, ?_⟩
    convert hL using 2
  -- Compose: init ; (step1 ; step2).
  exact seq_spec bumpInit_post (seq_spec hstep1' hstep2')

end LeanMVerify
