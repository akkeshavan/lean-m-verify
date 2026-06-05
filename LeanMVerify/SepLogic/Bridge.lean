import LeanMVerify.SepLogic.Heap
import LeanMVerify.SepLogic.Connectives
import LeanMVerify.SepLogic.HoareTriple
import LeanMVerify.IR.Semantics
import LeanMVerify.TheoremProver.IRHoare

/-!
# SepLogic ↔ IRTriple Bridge

A minimal lifting from the abstract `SepLogic.Heap` view of memory to the
concrete `IR.State` view used by `IRTriple`.  The bridge does not unify
the two Hoare logics — it shows the relationship is *definable*, opening
the door to a fuller integration as future work.

## Components

1. `Heap.ofMemory : Memory → Heap` reads each pointer's byte by traversing
   the block map: a pointer `p` lives in the lifted heap iff
   `p.block` is allocated, alive, and `p.offset < block.size`.
2. `HProp.lift : HProp → SProp` evaluates an `HProp` against the lifted
   heap of the IR state's memory.
3. `emp_lift_init` is the baseline lemma: the initial IR state lifts to
   the empty heap; equivalently, `emp.lift State.init` holds.

The intended next step (future work) is a small bidirectional simulation
between SepLogic's `Command : Heap → Option Heap` and IR `exec` on the
heap-only fragment (load / store / alloc / free), which would let `IRTriple`
goals be discharged by `HoareTriple` proofs and vice versa.
-/

namespace LeanMVerify.SepLogic

open LeanMVerify.Memory

/-- Lift an IR `Memory` to a SepLogic `Heap`.

A pointer `p` maps to `some b` in the lifted heap iff the underlying
block is in the memory map, alive, the offset is in-bounds, and the byte
at that offset is `b`. -/
def Heap.ofMemory (m : Memory) : Heap := fun p =>
  match m.blocks.lookup p.block with
  | none     => none
  | some blk =>
    if blk.alive = true then
      if h : p.offset < blk.size then some (blk.bytes ⟨p.offset, h⟩) else none
    else none

/-- The initial (empty) memory lifts to the empty heap. -/
theorem Heap.ofMemory_empty : Heap.ofMemory Memory.empty = Heap.emp := by
  funext p
  simp only [Heap.ofMemory, Memory.empty]
  -- `(∅ : Finmap _).lookup p.block = none` in Mathlib's Finmap
  simp [Finmap.lookup_empty, Heap.emp]

/-- Lift an `HProp` to an `IR.SProp`: evaluate the heap predicate against
    the lifted heap of the IR state's memory.

    Variables and the `nextId` counter are ignored — `HProp` speaks only
    about live, in-bounds byte cells. -/
def HProp.lift (P : HProp) : LeanMVerify.IR.SProp :=
  fun s => P (Heap.ofMemory s.mem)

/-- Baseline bridge lemma: the empty IR state satisfies the lifted `emp`. -/
theorem emp_lift_init :
    HProp.lift HProp.emp LeanMVerify.IR.State.init := by
  show HProp.emp (Heap.ofMemory Memory.empty)
  rw [Heap.ofMemory_empty]
  -- `HProp.emp h := h = Heap.emp`, so the goal is `Heap.emp = Heap.emp`.
  rfl

/-- **Lifted skip rule**: skip preserves any lifted heap predicate.

This is the simplest bridge result: skipping leaves both the IR state and
its lifted heap untouched, so any `HProp.lift P` precondition is also a
postcondition. -/
theorem skip_lift_spec (P : HProp) :
    LeanMVerify.IR.IRTriple (HProp.lift P) .skip (HProp.lift P) := by
  intro fuel s s' hPs hexec
  -- `exec _ s .skip = .ok s`, so `s' = s`.
  simp [LeanMVerify.IR.exec] at hexec
  subst hexec
  exact hPs

/-- **Lifted assignment to a non-memory variable** preserves any lifted
    heap predicate, because the IR `.assign` updates only the variable
    environment, not the memory. -/
theorem assign_lift_spec (P : HProp) (x : String) (e : LeanMVerify.IR.Expr) :
    LeanMVerify.IR.IRTriple (HProp.lift P) (.assign x e) (HProp.lift P) := by
  intro fuel s s' hPs hexec
  -- After exec, the memory is unchanged: `s'.mem = s.mem`.
  simp only [LeanMVerify.IR.exec_assign, LeanMVerify.IR.liftMR] at hexec
  cases hv : LeanMVerify.IR.evalExpr s.env e with
  | ub _ | err _ => simp [hv] at hexec
  | ok v =>
    simp only [hv] at hexec
    -- `hexec : .ok (s.setVar x v) = .ok s'`
    have hs : s.setVar x v = s' := LeanMVerify.IR.Outcome.ok.inj hexec
    subst hs
    -- `(s.setVar x v).mem = s.mem`, so the lifted heap is unchanged.
    show P (Heap.ofMemory (s.setVar x v).mem)
    have : (s.setVar x v).mem = s.mem := rfl
    rw [this]
    exact hPs

-- ===========================================================================
-- Section 2: Load / store rules via the bridge
-- ===========================================================================

/-- **Bridge structural access lemma.**  If the lifted heap maps `p` to
    some byte, the underlying block is live and in-bounds.

    We do *not* claim `p.block ≠ 0`; that requires the global memory
    well-formedness invariant which clients supply separately (see
    `Heap.ofMemory_some_implies_validateAccess` below).  For all memories
    reachable from `Memory.empty` (whose `nextId` starts at 1) the
    condition is automatic — `alloc` never writes to block 0 — but the
    abstract `Heap` does not record provenance, so we keep the precondition
    explicit until a `Memory.WellFormed` predicate is added (task #32). -/
theorem Heap.ofMemory_some_structural
    (m : Memory) (p : Ptr) (b : Byte)
    (h : Heap.ofMemory m p = some b) :
    ∃ blk,
      m.blocks.lookup p.block = some blk ∧
      blk.alive = true ∧
      p.offset < blk.size := by
  -- Split on the lookup value via a generalised obtain.
  rcases hlk_eq : m.blocks.lookup p.block with _ | blk
  · -- lookup = none
    simp [Heap.ofMemory, hlk_eq] at h
  · -- lookup = some blk; the `m.blocks.lookup p.block = some blk` field
    -- is definitionally `some blk = some blk` after rcases substitution.
    refine ⟨blk, rfl, ?_, ?_⟩
    all_goals
      simp only [Heap.ofMemory, hlk_eq] at h
      by_cases halive : blk.alive = true
      · rw [if_pos halive] at h
        by_cases hofs : p.offset < blk.size
        · first | exact halive | exact hofs
        · rw [dif_neg hofs] at h; simp at h
      · rw [if_neg halive] at h; simp at h

/-- **Bridge access lemma.**  If the lifted heap maps `p` to some byte
    AND `p.block ≠ 0`, then `validateAccess m p 1` succeeds — i.e. the
    SepLogic `p ↦ b` precondition entails the IR-level access validity
    required by `loadByte` / `storeByte`. -/
theorem Heap.ofMemory_some_implies_validateAccess
    (m : Memory) (p : Ptr) (b : Byte)
    (h : Heap.ofMemory m p = some b) (hblock : p.block ≠ 0) :
    ∃ blk, validateAccess m p 1 = .ok blk := by
  obtain ⟨blk, hlk, halive, hofs⟩ := Heap.ofMemory_some_structural m p b h
  refine ⟨blk, ?_⟩
  unfold validateAccess
  rw [if_neg hblock, hlk]
  simp [halive, Nat.not_lt.mpr (Nat.succ_le_of_lt hofs)]

/-- **Lifted points-to extraction.**  A lifted `p ↦ b` precondition on
    state `s` is exactly the equation `Heap.ofMemory s.mem p = some b`. -/
theorem pointsTo_lift_iff (p : Ptr) (b : Byte) (s : LeanMVerify.IR.State) :
    (HProp.pointsTo p b).lift s ↔
      (∀ q, Heap.ofMemory s.mem q = if q = p then some b else none) := by
  unfold HProp.lift HProp.pointsTo Heap.singleton
  constructor
  · intro h q
    rw [h]
  · intro h
    funext q
    exact h q

/-- **Lifted points-to implies single-cell witness.**  A lifted `p ↦ b`
    precondition gives `Heap.ofMemory s.mem p = some b` directly. -/
theorem pointsTo_lift_at
    (p : Ptr) (b : Byte) (s : LeanMVerify.IR.State)
    (h : (HProp.pointsTo p b).lift s) :
    Heap.ofMemory s.mem p = some b := by
  rw [(pointsTo_lift_iff p b s).mp h p]
  simp

/-- **Lifted store: validateAccess witness.**  Given a lifted `p ↦ b`
    precondition and the well-formedness condition `p.block ≠ 0`, the
    IR-level `validateAccess s.mem p 1` succeeds. -/
theorem validateAccess_of_pointsTo_lift
    (p : Ptr) (b : Byte) (s : LeanMVerify.IR.State)
    (h : (HProp.pointsTo p b).lift s) (hblock : p.block ≠ 0) :
    ∃ blk, validateAccess s.mem p 1 = .ok blk :=
  Heap.ofMemory_some_implies_validateAccess s.mem p b
    (pointsTo_lift_at p b s h) hblock

-- ===========================================================================
-- Section 3: Heap-aware loop invariant rule
-- ===========================================================================

/-- **Lifted while rule.**  Specialisation of `IR.while_spec` to lifted
    heap invariants.  The conclusion uses `HProp.lift` for both pre- and
    post-conditions, allowing SepLogic-style invariants to drive loop
    verification at the IR level.

    Concretely: an `HProp` invariant `I` that is preserved by the loop
    body under the lifted heap view is preserved across the entire loop
    — exactly the property needed to verify heap-mutating loops with
    separation-logic-style assertions. -/
theorem while_lift_spec
    {I : HProp} {cond : LeanMVerify.IR.Expr} {body : LeanMVerify.IR.Stmt}
    (hbody : LeanMVerify.IR.IRTriple
              (fun s => I.lift s ∧
                        LeanMVerify.IR.evalExpr s.env cond = .ok (.bool true))
              body I.lift) :
    LeanMVerify.IR.IRTriple
      (fun s => I.lift s ∧
                (∃ b, LeanMVerify.IR.evalExpr s.env cond = .ok (.bool b)))
      (.while_ cond body)
      (fun s => I.lift s ∧
                LeanMVerify.IR.evalExpr s.env cond = .ok (.bool false)) :=
  LeanMVerify.IR.while_spec hbody

end LeanMVerify.SepLogic
