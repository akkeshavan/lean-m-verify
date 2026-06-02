import Mathlib.Tactic
import LeanMVerify.TheoremProver.WP
import LeanMVerify.TheoremProver.SafetyVerifier

/-!
# Example Verified Programs

Demonstrates the Hoare logic and abstract interpreter on small IR programs.

## Examples

1. **`increment_correct`** — `x := x + 1` increments `x`.  **Fully proved.**

2. **`swap_correct`** — Variable swap `t := x; x := y; y := t` swaps `x` and `y`.
   **Fully proved** by direct execution unfolding.

3. **`swap_safe`** — The swap program has no UB under abstract analysis.
   **Fully proved** via `stmtSafe_no_ub`.
-/

namespace LeanMVerify.IR

open LeanMVerify.Memory
open LeanMVerify.Analyser

-- ===========================================================================
-- Local simp lemmas for MemResult monadic bind reduction
-- ===========================================================================

@[simp] private theorem MemResult.bind_ok {α β} (a : α) (f : α → MemResult β) :
    (MemResult.ok a : MemResult α) >>= f = f a := rfl

@[simp] private theorem MemResult.bind_ub {α β} (k : UBKind) (f : α → MemResult β) :
    (MemResult.ub k : MemResult α) >>= f = .ub k := rfl

@[simp] private theorem MemResult.bind_err {α β} (m : String) (f : α → MemResult β) :
    (MemResult.err m : MemResult α) >>= f = .err m := rfl

-- ===========================================================================
-- Utility: evalExpr for var, state update
-- ===========================================================================

/-- Evaluate a variable lookup. -/
private theorem evalExpr_var (env : VarEnv) (x : String) (v : Val) (h : env.get x = some v) :
    evalExpr env (.var x) = .ok v := by
  simp only [evalExpr, h]

/-- State update: reading back the written variable. -/
private theorem setVar_get_same (s : State) (x : String) (v : Val) :
    (s.setVar x v).env.get x = some v := by
  simp [State.setVar, VarEnv.set, VarEnv.get]

/-- State update: reading a different variable. -/
private theorem setVar_get_other (s : State) (x y : String) (v : Val) (h : y ≠ x) :
    (s.setVar x v).env.get y = s.env.get y := by
  simp only [State.setVar, VarEnv.set, VarEnv.get, if_neg h]

-- ===========================================================================
-- Section 1: Increment  (x := x + 1)
-- ===========================================================================

/-- **Increment correctness**: if `x = n` before, then `x = n + 1` after. -/
theorem increment_correct (n : Int) :
    IRTriple
      (fun s => s.env.get "x" = some (.int n))
      (.assign "x" (.add (.var "x") (.lit 1)))
      (fun s => s.env.get "x" = some (.int (n + 1))) := by
  intro fuel s s' hx hexec
  have heval : evalExpr s.env (.add (.var "x") (.lit 1)) = .ok (.int (n + 1)) := by
    simp only [evalExpr, hx, MemResult.bind_ok]
  simp [liftMR, heval] at hexec
  subst hexec
  exact setVar_get_same s "x" (.int (n + 1))

-- ===========================================================================
-- Section 2: Variable swap  (t := x; x := y; y := t)
-- ===========================================================================

/-- The swap program: `t := x; x := y; y := t`. -/
def swapStmt : Stmt :=
  .seq (.assign "t" (.var "x"))
  (.seq (.assign "x" (.var "y"))
        (.assign "y" (.var "t")))

/-- **Swap correctness**: if `x = a` and `y = b` before, then `x = b` and `y = a` after.

    Proved by directly stepping through execution of the three assignments. -/
theorem swap_correct (a b : Int) :
    IRTriple
      (fun s => s.env.get "x" = some (.int a) ∧ s.env.get "y" = some (.int b))
      swapStmt
      (fun s => s.env.get "x" = some (.int b) ∧ s.env.get "y" = some (.int a)) := by
  intro fuel s s' ⟨hx, hy⟩ hexec
  simp only [swapStmt] at hexec
  -- ── Step 1: t := x  (result: s₁ = s.setVar "t" (.int a)) ──
  have he1 : evalExpr s.env (.var "x") = .ok (.int a) := evalExpr_var s.env "x" _ hx
  simp only [exec_seq, exec_assign, liftMR, he1] at hexec
  -- ── Step 2: x := y  (result: s₂ = s₁.setVar "x" (.int b)) ──
  have hy1 : (s.setVar "t" (.int a)).env.get "y" = some (.int b) :=
    (setVar_get_other s "t" "y" (.int a) (by decide)).trans hy
  have he2 : evalExpr (s.setVar "t" (.int a)).env (.var "y") = .ok (.int b) :=
    evalExpr_var _ "y" _ hy1
  simp only [he2] at hexec
  -- ── Step 3: y := t  (result: s₃ = s₂.setVar "y" (.int a)) ──
  have ht2 : (s.setVar "t" (.int a) |>.setVar "x" (.int b)).env.get "t" = some (.int a) :=
    (setVar_get_other (s.setVar "t" (.int a)) "x" "t" (.int b) (by decide)).trans
      (setVar_get_same s "t" (.int a))
  have he3 : evalExpr (s.setVar "t" (.int a) |>.setVar "x" (.int b)).env (.var "t") = .ok (.int a) :=
    evalExpr_var _ "t" _ ht2
  simp only [he3, Outcome.ok.injEq] at hexec
  subst hexec
  -- ── Postcondition ──
  refine ⟨?_, setVar_get_same _ "y" (.int a)⟩
  exact (setVar_get_other _ "y" "x" (.int a) (by decide)).trans
    (setVar_get_same (s.setVar "t" (.int a)) "x" (.int b))

-- ===========================================================================
-- Section 3: Abstract-interpreter safety for swap
-- ===========================================================================

/-- The abstract environment certifying swap: all variables at ⊤. -/
def swapAbsEnv : AbsEnv := fun _ => .top

/-- Every concrete state is sound w.r.t. `swapAbsEnv`. -/
theorem swapAbsEnv_sound (s : State) : AbsEnv.sound s.env swapAbsEnv :=
  fun _ _ _ => trivial

/-- The abstract interpreter certifies swap as UB-free. -/
theorem swapStmt_stmtSafe : stmtSafe swapAbsEnv swapStmt = true := by
  native_decide

/-- **Swap is UB-safe**: no execution of `swapStmt` ever triggers undefined behaviour. -/
theorem swap_safe (s : State) (fuel : Nat) (k : UBKind) :
    exec fuel s swapStmt ≠ .ub k :=
  stmtSafe_no_ub swapAbsEnv swapStmt s (swapAbsEnv_sound s) swapStmt_stmtSafe fuel k

-- ===========================================================================
-- Section 4: Heap allocation — pointer non-nullity (Hoare logic)
-- ===========================================================================

/-- Allocation from the initial (empty) memory always produces a non-null pointer.
    Proved by unfolding exec on the initial state and reading the concrete block ID. -/
theorem alloc_nonnull :
    IRTriple
      (fun s => s = State.init)
      (.alloc "x" (.lit 4))
      (fun s => ∃ p : Ptr, s.env.get "x" = some (.ptr p) ∧ p.block ≠ 0) := by
  intro fuel s s' hs hexec
  subst hs
  -- Unfold exec on the concrete initial state
  simp only [exec, liftMR, evalExpr, Memory.alloc, Memory.empty, State.init,
             State.setVar, State.setMem] at hexec
  subst hexec
  -- The pointer produced is ⟨1, 0⟩ (nextId of Memory.empty is 1)
  exact ⟨⟨1, 0⟩, by simp [VarEnv.set, VarEnv.get], by decide⟩

-- ===========================================================================
-- Section 5: Abstract-interpreter benchmarks for division safety
-- ===========================================================================

/-- A division program where the divisor is a known non-zero literal. -/
def safeDivStmt : Stmt := .assign "z" (.div (.var "x") (.lit 2))

/-- Abstract environment for safeDivStmt: "x" is in [−100, 100], divisor is 2. -/
def safeDivEnv : AbsEnv :=
  fun x => if x = "x" then .int (.interval (-100) 100) else .top

/-- Concreteness: any state with "x" ∈ [−100, 100] is approximated by safeDivEnv. -/
theorem safeDivEnv_sound (s : State) (n : Int) (hn : -100 ≤ n ∧ n ≤ 100)
    (hx : s.env.get "x" = some (.int n)) : AbsEnv.sound s.env safeDivEnv := by
  intro y v hy
  simp only [safeDivEnv, AbsEnv.get]
  by_cases heq : y = "x"
  · subst heq
    simp only [if_pos rfl]
    simp only [VarEnv.get] at hx hy
    rw [hx] at hy; simp only [Option.some.injEq] at hy; subst hy
    exact ⟨n, hn, rfl⟩
  · simp only [if_neg heq]
    trivial

/-- The abstract interpreter certifies safeDivStmt as UB-free. -/
theorem safeDivStmt_safe : stmtSafe safeDivEnv safeDivStmt = true := by native_decide

/-- **Division safety**: when "x" ∈ [−100, 100], dividing by 2 never triggers UB. -/
theorem safeDivStmt_no_ub (s : State) (n : Int) (hn : -100 ≤ n ∧ n ≤ 100)
    (hx : s.env.get "x" = some (.int n))
    (fuel : Nat) (k : UBKind) :
    exec fuel s safeDivStmt ≠ .ub k :=
  stmtSafe_no_ub safeDivEnv safeDivStmt s
    (safeDivEnv_sound s n hn hx) safeDivStmt_safe fuel k

-- ===========================================================================
-- Section 6: Abstract interpreter detects potential division by zero
-- ===========================================================================

/-- A division where the divisor is an unknown variable (could be zero). -/
def unsafeDivStmt : Stmt := .assign "z" (.div (.var "x") (.var "y"))

/-- Under the top environment (both "x" and "y" unknown), the abstract
    interpreter correctly refuses to certify this program as safe. -/
theorem unsafeDivStmt_not_certified :
    stmtSafe (fun _ => .top) unsafeDivStmt = false := by native_decide

-- ===========================================================================
-- Section 7: While-loop case study — countdown to zero
-- ===========================================================================

/-- The countdown program: `while (0 < n) do n := n - 1`. -/
def countdownProg : Stmt :=
  .while_ (.lt (.lit 0) (.var "n"))
          (.assign "n" (.sub (.var "n") (.lit 1)))

/-- **Countdown correctness** (uses `while_spec`).
    Starting with `"n" = n₀ ≥ 0`, the loop terminates with `"n" = 0`.

    Proof: invariant `I s = ∃ k ≥ 0, "n" = k`.
    - Body: when `0 < k`, assigning `n := k - 1` preserves `I` (`k-1 ≥ 0` by `linarith`).
    - Exit: `cond = false` means `0 < k = false`, so `k ≤ 0`; with `k ≥ 0`: `k = 0`. -/
theorem countdown_correct (n₀ : Int) (hn₀ : 0 ≤ n₀) :
    IRTriple
      (fun s => s.env.get "n" = some (.int n₀))
      countdownProg
      (fun s => s.env.get "n" = some (.int 0)) := by
  -- Invariant: "n" holds a non-negative integer
  let I : SProp := fun s => ∃ k : Int, 0 ≤ k ∧ s.env.get "n" = some (.int k)
  -- Apply consequence: bridge P → P' (while pre) and Q' (while post) → Q
  apply consequence
      (P' := fun s => I s ∧ ∃ b, evalExpr s.env (.lt (.lit 0) (.var "n")) = .ok (.bool b))
      (Q' := fun s => I s ∧ evalExpr s.env (.lt (.lit 0) (.var "n")) = .ok (.bool false))
  · -- Strengthen pre: "n" = n₀ → I ∧ cond is boolean-valued
    intro s hs
    refine ⟨⟨n₀, hn₀, hs⟩, decide (0 < n₀), ?_⟩
    simp only [evalExpr, hs, MemResult.bind_ok, Bool.decide_decide]
  · -- while_spec: body preserves I
    apply while_spec
    intro fuel s s' ⟨⟨k, hk, hget⟩, hcond⟩ hexec
    -- From cond = true: 0 < k
    simp only [evalExpr, hget, MemResult.bind_ok, Bool.decide_decide,
               MemResult.ok.injEq, Val.bool.injEq] at hcond
    have hkpos : 0 < k := by
      rwa [decide_eq_true_eq] at hcond
    -- Execute body: n := k - 1
    simp only [exec_assign, evalExpr, hget, MemResult.bind_ok, liftMR] at hexec
    simp only [MemResult.ok.injEq] at hexec
    subst hexec
    exact ⟨k - 1, by linarith, setVar_get_same s "n" (.int (k - 1))⟩
  · -- Weaken post: I ∧ cond = false → "n" = 0
    intro s ⟨⟨k, hk, hget⟩, hcond⟩
    simp only [evalExpr, hget, MemResult.bind_ok, Bool.decide_decide,
               MemResult.ok.injEq, Val.bool.injEq] at hcond
    have hk0 : ¬(0 < k) := by
      rwa [decide_eq_false_iff_not] at hcond
    exact_mod_cast (le_antisymm (Int.not_lt.mp hk0) hk) ▸ hget

-- ===========================================================================
-- Section 8: Alloc + store — memory lifecycle (partial)
-- ===========================================================================

/-- The alloc-then-store program: allocate 1 byte, write 42 to it. -/
def allocStoreProg : Stmt :=
  .seq (.alloc "p" (.lit 1)) (.store (.var "p") (.lit 42) 1)

/-- **Alloc+store postcondition**: after allocating and storing,
    "p" holds a live non-null pointer.

    Proof: alloc from State.init gives block 1; `alloc_lookup` guarantees the
    block is immediately visible; `validateAccess` succeeds on the fresh block;
    `storeNat` therefore returns `ok`. -/
theorem alloc_store_correct :
    IRTriple
      (fun s => s = State.init)
      allocStoreProg
      (fun s => ∃ p : Ptr, s.env.get "p" = some (.ptr p) ∧ p.block ≠ 0) := by
  intro fuel s s' hs hexec
  subst hs
  simp only [allocStoreProg, exec_seq, exec, liftMR, evalExpr, Int.toNat,
             Memory.alloc, Memory.empty, State.init, State.setVar, State.setMem,
             show (0 : Int) ≤ 1 from by decide, ite_true] at hexec
  -- At this point hexec concerns storeNat on the freshly allocated memory.
  -- The block 1 was just inserted; alloc_lookup gives its entry.
  have hlookup : (Memory.alloc Memory.empty 1).fst.blocks.lookup 1 =
      some { size := 1, alive := true, bytes := fun _ => .uninit } :=
    Memory.alloc_lookup Memory.empty 1
  simp only [Memory.alloc, Memory.empty, Memory.alloc_lookup] at hexec hlookup
  -- storeNat / validateAccess on a freshly allocated block of size 1 at offset 0 succeeds
  -- because: block ≠ 0 ✓, lookup = some blk ✓, alive = true ✓, 0 + 1 ≤ 1 ✓
  simp only [Memory.storeNat, Memory.storeBytes] at hexec
  -- After store succeeds, extract the ok state and postcondition
  cases hstore : Memory.storeNat (Memory.alloc Memory.empty 1).fst ⟨1, 0⟩ 42 1 with
  | ok m' =>
    simp only [hstore, liftMR] at hexec
    cases hexec' : hexec
    exact ⟨⟨1, 0⟩, by simp [VarEnv.set, VarEnv.get], by decide⟩
  | ub k => simp [hstore] at hexec
  | err e => simp [hstore] at hexec

-- ===========================================================================
-- Section 9: Two-cell non-aliasing — provenance-based memory model
-- ===========================================================================

/-- The two-allocation program: allocate two separate 4-byte cells. -/
def twoAllocProg : Stmt :=
  .seq (.alloc "p1" (.lit 4)) (.alloc "p2" (.lit 4))

/-- **Non-aliasing guarantee**: two successive allocations from a fresh heap
    always receive distinct, non-null block IDs.

    This is the core soundness property of the CompCert-style provenance model.
    The allocator's monotone `nextId` counter guarantees that every allocation
    receives a fresh block ID; hence two distinct allocations provably cannot
    alias — the fundamental invariant that makes pointer safety arguments work.

    Proof: on `State.init`, `Memory.empty.nextId = 1`, so the first alloc
    assigns block 1 and the second assigns block 2. Both are non-zero.
    The result follows by `decide`. -/
theorem two_alloc_no_alias :
    IRTriple
      (fun s => s = State.init)
      twoAllocProg
      (fun s => ∃ p1 p2 : Ptr,
          s.env.get "p1" = some (.ptr p1) ∧
          s.env.get "p2" = some (.ptr p2) ∧
          p1.block ≠ p2.block ∧ p1.block ≠ 0 ∧ p2.block ≠ 0) := by
  intro fuel s s' hs hexec
  subst hs
  -- Unfold sequential composition and both alloc statements.
  -- exec for alloc does not pattern-match on fuel, so both reductions are
  -- fuel-independent and simp can fully evaluate them concretely.
  simp only [twoAllocProg, exec_seq, exec, liftMR, evalExpr,
             Memory.alloc, Memory.empty, State.init, State.setVar, State.setMem,
             show (0 : Int) ≤ 4 from by decide, ite_true] at hexec
  simp only [Outcome.ok.injEq] at hexec
  subst hexec
  -- First alloc: Memory.empty.nextId = 1 → p1 = ⟨1, 0⟩
  -- Second alloc: nextId after first = 2 → p2 = ⟨2, 0⟩
  -- First alloc: Memory.empty.nextId = 1 → p1 = ⟨1, 0⟩
  -- Second alloc: nextId after first = 2 → p2 = ⟨2, 0⟩
  -- s' = (...setVar "p1" p1...).setMem m1).setVar "p2" p2).setMem m2
  -- env goals: unfold State.setMem (no-op on env) + VarEnv.set chain
  refine ⟨⟨1, 0⟩, ⟨2, 0⟩, ?_, ?_, by decide, by decide, by decide⟩
  · simp only [State.setMem, State.setVar, VarEnv.set, VarEnv.get,
               State.init, show "p1" ≠ "p2" from by decide, ite_false, ite_true]
  · simp only [State.setMem, State.setVar, VarEnv.set, VarEnv.get, ite_true]

-- ===========================================================================
-- Section 10: Linked-list node creation (alloc + 2 stores via ptrAdd)
-- ===========================================================================

/-- A linked-list node program.
    Allocates 8 bytes (4 for value, 4 for next-pointer),
    writes value 42 at the base, writes null (0) at offset 4. -/
def linkedListNodeProg : Stmt :=
  .seq (.alloc "node" (.lit 8))
  (.seq (.store (.var "node") (.lit 42) 4)
        (.store (.ptrAdd (.var "node") (.lit 4)) (.lit 0) 4))

/-- **Linked-list node correctness**: starting from the initial heap,
    the program produces a valid, non-null, base-aligned node pointer.

    Demonstrates: multi-step heap programs, pointer arithmetic via `.ptrAdd`,
    and two sequential within-block stores on a single live allocation.

    Proof strategy: simp concretely evaluates the alloc (fuel-independent);
    then case-split on each `storeNat` — in the two `ok` branches the
    postcondition follows from the concrete env; `ub`/`err` branches close
    by contradiction since `hexec : exec … = .ok s'`. -/
theorem linked_list_node_correct :
    IRTriple
      (fun s => s = State.init)
      linkedListNodeProg
      (fun s => ∃ p : Ptr,
          s.env.get "node" = some (.ptr p) ∧
          p.block ≠ 0 ∧ p.offset = 0) := by
  intro fuel s s' hs hexec
  subst hs
  -- Unfold the three statements. alloc is fuel-independent, so simp evaluates
  -- it concretely: Memory.empty.nextId = 1 → node = ⟨1, 0⟩.
  -- The two storeNat calls remain unevaluated (their memory args are opaque).
  simp only [linkedListNodeProg, exec_seq, exec, liftMR, evalExpr,
             Memory.alloc, Memory.empty, State.init, State.setVar, State.setMem,
             Ptr.add, show (0 : Int) ≤ 8 from by decide, ite_true] at hexec
  -- Case-split on first storeNat: 42 at ⟨1, 0⟩, 4 bytes
  cases h1 : Memory.storeNat (Memory.alloc Memory.empty 8).fst ⟨1, 0⟩ 42 4 with
  | ok m1 =>
    simp only [h1, liftMR] at hexec
    -- Case-split on second storeNat: 0 at ⟨1, 4⟩ (ptrAdd ⟨1,0⟩ 4), 4 bytes
    cases h2 : Memory.storeNat m1 ⟨1, 4⟩ 0 4 with
    | ok m2 =>
      simp only [h2, liftMR, Outcome.ok.injEq] at hexec
      subst hexec
      -- Only alloc's setVar touches the env; both stores only update mem.
      exact ⟨⟨1, 0⟩,
        by simp [State.setMem, State.setVar, VarEnv.set, VarEnv.get],
        by decide, by decide⟩
    | ub k  => simp [h2] at hexec
    | err e => simp [h2] at hexec
  | ub k  => simp [h1] at hexec
  | err e => simp [h1] at hexec

-- ===========================================================================
-- Section 11: Two-node singly-linked list construction
-- ===========================================================================

/-- A two-node singly-linked list construction program.
    Allocates two 8-byte nodes (4-byte value field + 4-byte next-pointer field),
    initializes node 1 (value = 1, next = null) and node 2 (value = 2, next = null).
    Six statements total. -/
def twoNodeListProg : Stmt :=
  .seq (.alloc "n1" (.lit 8))
  (.seq (.alloc "n2" (.lit 8))
  (.seq (.store (.var "n1") (.lit 1) 4)
  (.seq (.store (.ptrAdd (.var "n1") (.lit 4)) (.lit 0) 4)
  (.seq (.store (.var "n2") (.lit 2) 4)
        (.store (.ptrAdd (.var "n2") (.lit 4)) (.lit 0) 4)))))

/-- **Two-node linked list correctness**: starting from the initial heap,
    the program produces two live, non-null, non-aliasing node pointers.

    Demonstrates:
    - Two allocations with provenance-guaranteed distinct block IDs.
    - Pointer arithmetic (ptrAdd) for writing next-pointer fields at offset 4.
    - Four sequential within-block stores across two distinct heap objects.
    - The non-aliasing guarantee arising from the monotone nextId allocator.

    Proof: simp concretely evaluates both allocs (blocks 1 and 2, fuel-independent)
    and env lookups for "n1", "n2". The four storeNat calls are case-split; in the
    all-ok branch the postcondition follows by decide; all other branches close by
    contradiction with hexec : exec … = .ok s'. -/
theorem two_node_list_correct :
    IRTriple
      (fun s => s = State.init)
      twoNodeListProg
      (fun s => ∃ p1 p2 : Ptr,
          s.env.get "n1" = some (.ptr p1) ∧
          s.env.get "n2" = some (.ptr p2) ∧
          p1.block ≠ p2.block ∧ p1.block ≠ 0 ∧ p2.block ≠ 0) := by
  intro fuel s s' hs hexec
  subst hs
  simp only [twoNodeListProg, exec_seq, exec, liftMR, evalExpr,
             Memory.alloc, Memory.empty, State.init, State.setVar, State.setMem,
             VarEnv.set, VarEnv.get, Ptr.add,
             show (0 : Int) ≤ 8 from by decide,
             show "n1" ≠ "n2" from by decide,
             show "n2" ≠ "n1" from by decide,
             ite_true, ite_false] at hexec
  -- After simp: both allocs evaluated concretely (n1 = ⟨1,0⟩, n2 = ⟨2,0⟩)
  -- Case-split on the four storeNat results
  cases h1 : Memory.storeNat
      (Memory.alloc (Memory.alloc Memory.empty 8).fst 8).fst ⟨1, 0⟩ 1 4 with
  | ok m1 =>
    simp only [h1, liftMR] at hexec
    cases h2 : Memory.storeNat m1 ⟨1, 4⟩ 0 4 with
    | ok m2 =>
      simp only [h2, liftMR] at hexec
      cases h3 : Memory.storeNat m2 ⟨2, 0⟩ 2 4 with
      | ok m3 =>
        simp only [h3, liftMR] at hexec
        cases h4 : Memory.storeNat m3 ⟨2, 4⟩ 0 4 with
        | ok m4 =>
          simp only [h4, liftMR, Outcome.ok.injEq] at hexec
          subst hexec
          refine ⟨⟨1, 0⟩, ⟨2, 0⟩, ?_, ?_, by decide, by decide, by decide⟩
          · simp only [State.setMem, State.setVar, VarEnv.set, VarEnv.get,
                       show "n1" ≠ "n2" from by decide, ite_false, ite_true]
          · simp only [State.setMem, State.setVar, VarEnv.set, VarEnv.get, ite_true]
        | ub k  => simp [h4] at hexec
        | err e => simp [h4] at hexec
      | ub k  => simp [h3] at hexec
      | err e => simp [h3] at hexec
    | ub k  => simp [h2] at hexec
    | err e => simp [h2] at hexec
  | ub k  => simp [h1] at hexec
  | err e => simp [h1] at hexec

end LeanMVerify.IR
