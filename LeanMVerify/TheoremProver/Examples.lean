import Mathlib.Tactic
import LeanMVerify.Memory.Lemmas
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

/-- Helper: extract the success witness from `liftMR r k = .ok s'`.

    The `.ub` and `.err` branches collapse the hypothesis to `False` (they
    are not equal to `.ok s'`), so the existential is reachable on either
    branch — but only the `.ok` branch contributes a concrete witness.

    This compresses the deeply-nested case-split chain that arises in
    multi-store programs (e.g. the seven-node BST below): a 21-store chain
    becomes 21 `obtain` lines instead of 21 nested `cases` blocks. -/
private theorem liftMR_ok_inv {α : Type} {r : MemResult α} {k : α → Outcome}
    {out : Outcome} (h : liftMR r k = out) (hout : ∃ s, out = .ok s) :
    ∃ a, r = .ok a ∧ k a = out := by
  obtain ⟨s, hsout⟩ := hout
  cases r with
  | ok a    => exact ⟨a, rfl, h⟩
  | ub k'   => subst hsout; simp [liftMR] at h
  | err msg => subst hsout; simp [liftMR] at h

/-- Macro: extract a single `storeNat` success from a `liftMR`-chain in
    `hexec'` and bind its post-state to a fresh name.

    Invariant: before the call, `hexec' : liftMR (Memory.storeNat …) k = .ok s'`
    for some `s'`; after the call, the post-store memory is bound as a fresh
    hypothesis and `hexec'` advances to the continuation `k m`.  Used in the
    multi-store case studies (BST, DLL, two-node list) to collapse what would
    otherwise be deeply-nested `cases` blocks into a flat linear sequence.

    Usage: `extract_store mN  hsN`  binds `mN : Memory` and
    `hsN : Memory.storeNat … = .ok mN`. -/
syntax "extract_store" ident ident : tactic
macro_rules
  | `(tactic| extract_store $m $hs) =>
    `(tactic| obtain ⟨$m, $hs, hexec'⟩ := liftMR_ok_inv hexec' ⟨_, rfl⟩)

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
  -- Unfold exec on the concrete initial state.  The alloc reduces concretely
  -- because `evalExpr (.lit 4)` is `.ok (.int 4)`, the integer is non-negative,
  -- and `Memory.alloc Memory.empty 4 = (·, ⟨1, 0⟩)`.
  simp only [exec, liftMR, evalExpr, Memory.alloc, Memory.empty, State.init,
             State.setVar, State.setMem,
             show (0 : Int) ≤ 4 from by decide, ite_true,
             Outcome.ok.injEq] at hexec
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
  -- Bridge P → P' (while pre) and Q' (while post) → Q via `consequence`.
  refine consequence
      (P' := fun s => I s ∧ ∃ b, evalExpr s.env (.lt (.lit 0) (.var "n")) = .ok (.bool b))
      (Q' := fun s => I s ∧ evalExpr s.env (.lt (.lit 0) (.var "n")) = .ok (.bool false))
      ?_ ?_ ?_
  · -- Strengthen pre: "n" = n₀ → I ∧ cond is boolean-valued
    intro s hs
    refine ⟨⟨n₀, hn₀, hs⟩, decide (0 < n₀), ?_⟩
    simp only [evalExpr, hs, MemResult.bind_ok, decide_eq_true_eq]
  · -- while_spec: body preserves I
    apply while_spec
    intro fuel s s' ⟨⟨k, hk, hget⟩, hcond⟩ hexec
    -- From cond = true: 0 < k
    simp only [evalExpr, hget, MemResult.bind_ok, decide_eq_true_eq,
               MemResult.ok.injEq, Val.bool.injEq] at hcond
    have hkpos : 0 < k := hcond
    -- Execute body: n := k - 1
    simp only [exec_assign, evalExpr, hget, MemResult.bind_ok, liftMR] at hexec
    simp only [Outcome.ok.injEq] at hexec
    subst hexec
    exact ⟨k - 1, by linarith, setVar_get_same s "n" (.int (k - 1))⟩
  · -- Weaken post: I ∧ cond = false → "n" = 0
    intro s ⟨⟨k, hk, hget⟩, hcond⟩
    simp only [evalExpr, hget, MemResult.bind_ok, decide_eq_true_eq,
               MemResult.ok.injEq, Val.bool.injEq] at hcond
    have hk0 : ¬(0 < k) := by
      -- After simp with `decide_eq_true_eq` (a Bool/Prop coercion) only
      -- the `decide (0 < k)` was unfolded; the residual `... = false` is
      -- equivalent to `¬ (0 < k)`.
      simpa [decide_eq_false_iff_not] using hcond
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
  -- Reduce only the sequence and `.alloc` evaluation; leave `Memory.storeNat`
  -- opaque so we can case-split on it.
  simp only [allocStoreProg, exec_seq, exec, liftMR, evalExpr, Int.toNat,
             show (0 : Int) ≤ 1 from by decide, ite_true] at hexec
  -- Memory.alloc Memory.empty 1 = (·, ⟨1, 0⟩); name the resulting state.
  set allocSt : State :=
    (State.init.setVar "p" (.ptr ⟨1, 0⟩)).setMem (Memory.alloc Memory.empty 1).1
    with hAllocSt
  have hexec' : (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 42 1)
      (fun m' => .ok (allocSt.setMem m'))) = .ok s' := by
    convert hexec using 2 <;> rfl
  -- Case-split on the storeNat result.
  cases hstore : Memory.storeNat allocSt.mem ⟨1, 0⟩ 42 1 with
  | ok m' =>
    rw [hstore] at hexec'
    simp only [liftMR, Outcome.ok.injEq] at hexec'
    subst hexec'
    refine ⟨⟨1, 0⟩, ?_, by decide⟩
    simp [hAllocSt, State.setMem, State.setVar, State.init, VarEnv.set, VarEnv.get]
  | ub k =>
    exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | err e =>
    exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'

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
  -- Reduce the program, sequences, alloc, and ptrAdd; leave storeNat opaque.
  simp only [linkedListNodeProg, exec_seq, exec, liftMR, evalExpr,
             Ptr.add, show (0 : Int) ≤ 8 from by decide, ite_true] at hexec
  -- Name the state immediately after `.alloc "node" (.lit 8)`.
  set allocSt : State :=
    (State.init.setVar "node" (.ptr ⟨1, 0⟩)).setMem (Memory.alloc Memory.empty 8).1
    with hAllocSt
  -- After this point, hexec has shape
  --   `liftMR (Memory.storeNat allocSt.mem ⟨1,0⟩ 42 4) (fun m1 =>
  --      liftMR (Memory.storeNat m1 ⟨1,4⟩ 0 4) (fun m2 =>
  --        .ok (allocSt.setMem m2))) = .ok s'`.
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 42 4) fun m1 =>
        liftMR (Memory.storeNat m1 ⟨1, 4⟩ 0 4) fun m2 =>
          .ok (allocSt.setMem m2)) = .ok s' := by
    convert hexec using 4 <;> rfl
  cases h1 : Memory.storeNat allocSt.mem ⟨1, 0⟩ 42 4 with
  | ok m1 =>
    rw [h1] at hexec'
    simp only [liftMR] at hexec'
    cases h2 : Memory.storeNat m1 ⟨1, 4⟩ 0 4 with
    | ok m2 =>
      rw [h2] at hexec'
      simp only [liftMR, Outcome.ok.injEq] at hexec'
      subst hexec'
      refine ⟨⟨1, 0⟩, ?_, by decide, by decide⟩
      simp [hAllocSt, State.setMem, State.setVar, State.init, VarEnv.set, VarEnv.get]
    | ub k  => exfalso; rw [h2] at hexec'; simp [liftMR] at hexec'
    | err e => exfalso; rw [h2] at hexec'; simp [liftMR] at hexec'
  | ub k  => exfalso; rw [h1] at hexec'; simp [liftMR] at hexec'
  | err e => exfalso; rw [h1] at hexec'; simp [liftMR] at hexec'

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
  -- Reduce sequences, allocs, and ptrAdd; leave storeNat opaque.
  simp only [twoNodeListProg, exec_seq, exec, liftMR, evalExpr, Ptr.add,
             show (0 : Int) ≤ 8 from by decide, ite_true] at hexec
  -- Name the state immediately after the two allocs: n1 = ⟨1,0⟩, n2 = ⟨2,0⟩.
  set m_after2 : Memory := (Memory.alloc (Memory.alloc Memory.empty 8).1 8).1
  set allocSt : State :=
    (((State.init.setVar "n1" (.ptr ⟨1, 0⟩)).setMem (Memory.alloc Memory.empty 8).1
       ).setVar "n2" (.ptr ⟨2, 0⟩)).setMem m_after2
    with hAllocSt
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 1 4) fun m1 =>
        liftMR (Memory.storeNat m1 ⟨1, 4⟩ 0 4) fun m2 =>
          liftMR (Memory.storeNat m2 ⟨2, 0⟩ 2 4) fun m3 =>
            liftMR (Memory.storeNat m3 ⟨2, 4⟩ 0 4) fun m4 =>
              .ok (allocSt.setMem m4)) = .ok s' := by
    convert hexec using 6 <;> rfl
  cases h1 : Memory.storeNat allocSt.mem ⟨1, 0⟩ 1 4 with
  | ok m1 =>
    rw [h1] at hexec'; simp only [liftMR] at hexec'
    cases h2 : Memory.storeNat m1 ⟨1, 4⟩ 0 4 with
    | ok m2 =>
      rw [h2] at hexec'; simp only [liftMR] at hexec'
      cases h3 : Memory.storeNat m2 ⟨2, 0⟩ 2 4 with
      | ok m3 =>
        rw [h3] at hexec'; simp only [liftMR] at hexec'
        cases h4 : Memory.storeNat m3 ⟨2, 4⟩ 0 4 with
        | ok m4 =>
          rw [h4] at hexec'
          simp only [liftMR, Outcome.ok.injEq] at hexec'
          subst hexec'
          refine ⟨⟨1, 0⟩, ⟨2, 0⟩, ?_, ?_, by decide, by decide, by decide⟩
          · -- "n1" looked up after "n2" was set: needs n1 ≠ n2.
            simp [hAllocSt, State.setMem, State.setVar, State.init,
                  VarEnv.set, VarEnv.get, show "n1" ≠ "n2" from by decide]
          · simp [hAllocSt, State.setMem, State.setVar, State.init,
                  VarEnv.set, VarEnv.get]
        | ub _  => exfalso; rw [h4] at hexec'; simp [liftMR] at hexec'
        | err _ => exfalso; rw [h4] at hexec'; simp [liftMR] at hexec'
      | ub _  => exfalso; rw [h3] at hexec'; simp [liftMR] at hexec'
      | err _ => exfalso; rw [h3] at hexec'; simp [liftMR] at hexec'
    | ub _  => exfalso; rw [h2] at hexec'; simp [liftMR] at hexec'
    | err _ => exfalso; rw [h2] at hexec'; simp [liftMR] at hexec'
  | ub _  => exfalso; rw [h1] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [h1] at hexec'; simp [liftMR] at hexec'

-- ===========================================================================
-- Section 12: Three-node doubly-linked list — a medium-sized case study
-- ===========================================================================

/-- A three-node doubly-linked list construction program.

    Each node occupies 12 bytes: 4 for the integer value, 4 for the `prev`
    block-id pointer field, and 4 for the `next` block-id pointer field
    (we use 4-byte block-id integers as a stand-in for pointers; null is
    encoded as 0).

    The program:
    \begin{enumerate}
      \item Allocates three nodes (\texttt{n1}, \texttt{n2}, \texttt{n3});
      \item Initialises \texttt{n1} with value 10, \texttt{prev} = 0 (null),
            \texttt{next} = 2;
      \item Initialises \texttt{n2} with value 20, \texttt{prev} = 1,
            \texttt{next} = 3;
      \item Initialises \texttt{n3} with value 30, \texttt{prev} = 2,
            \texttt{next} = 0 (null).
    \end{enumerate}
    Total: 3 allocs + 9 stores = 12 IR statements, exercising three
    distinct heap objects, three offsets per node, and pointer arithmetic
    via \texttt{ptrAdd}.  This is intentionally larger than the
    \texttt{two\_node\_list} case study (6 stmts) to demonstrate that the
    proof pattern scales with the number of heap operations. -/
def doublyLinkedListProg : Stmt :=
  .seq (.alloc "n1" (.lit 12))
  (.seq (.alloc "n2" (.lit 12))
  (.seq (.alloc "n3" (.lit 12))
  -- n1: value=10, prev=null (0), next=block 2
  (.seq (.store (.var "n1") (.lit 10) 4)
  (.seq (.store (.ptrAdd (.var "n1") (.lit 4)) (.lit 0) 4)
  (.seq (.store (.ptrAdd (.var "n1") (.lit 8)) (.lit 2) 4)
  -- n2: value=20, prev=block 1, next=block 3
  (.seq (.store (.var "n2") (.lit 20) 4)
  (.seq (.store (.ptrAdd (.var "n2") (.lit 4)) (.lit 1) 4)
  (.seq (.store (.ptrAdd (.var "n2") (.lit 8)) (.lit 3) 4)
  -- n3: value=30, prev=block 2, next=null (0)
  (.seq (.store (.var "n3") (.lit 30) 4)
  (.seq (.store (.ptrAdd (.var "n3") (.lit 4)) (.lit 2) 4)
        (.store (.ptrAdd (.var "n3") (.lit 8)) (.lit 0) 4)))))))))))

/-- **Doubly-linked-list construction correctness**.

    Starting from the initial empty heap, after executing
    \texttt{doublyLinkedListProg} the environment holds three pointers
    \texttt{n1}, \texttt{n2}, \texttt{n3} that are pairwise distinct
    (provenance-based non-aliasing), all non-null, and all at offset 0
    (i.e. base pointers).

    The proof has the same structure as \texttt{two\_node\_list\_correct}:
    reduce sequences, allocs, and pointer arithmetic; name the
    post-three-alloc state; then case-split on the nine \texttt{storeNat}
    results, with the all-\texttt{ok} branch yielding the postcondition
    and every \texttt{ub}/\texttt{err} branch closing by contradiction
    with \texttt{hexec : exec\;\ldots = .ok\;s'}. -/
theorem doubly_linked_list_correct :
    IRTriple
      (fun s => s = State.init)
      doublyLinkedListProg
      (fun s => ∃ p1 p2 p3 : Ptr,
          s.env.get "n1" = some (.ptr p1) ∧
          s.env.get "n2" = some (.ptr p2) ∧
          s.env.get "n3" = some (.ptr p3) ∧
          p1.block ≠ p2.block ∧ p2.block ≠ p3.block ∧ p1.block ≠ p3.block ∧
          p1.block ≠ 0 ∧ p2.block ≠ 0 ∧ p3.block ≠ 0 ∧
          p1.offset = 0 ∧ p2.offset = 0 ∧ p3.offset = 0) := by
  intro fuel s s' hs hexec
  subst hs
  -- Reduce sequences, allocs, and ptrAdd; leave storeNat opaque.
  simp only [doublyLinkedListProg, exec_seq, exec, liftMR, evalExpr, Ptr.add,
             show (0 : Int) ≤ 12 from by decide, ite_true] at hexec
  -- Name the post-3-alloc state: n1 = ⟨1,0⟩, n2 = ⟨2,0⟩, n3 = ⟨3,0⟩.
  set m1mem : Memory := (Memory.alloc Memory.empty 12).1
  set m2mem : Memory := (Memory.alloc m1mem 12).1
  set m3mem : Memory := (Memory.alloc m2mem 12).1
  set allocSt : State :=
    ((((((State.init.setVar "n1" (.ptr ⟨1, 0⟩)).setMem m1mem
        ).setVar "n2" (.ptr ⟨2, 0⟩)).setMem m2mem
      ).setVar "n3" (.ptr ⟨3, 0⟩)).setMem m3mem)
    with hAllocSt
  -- After the three allocs, hexec is a nine-deep `liftMR (storeNat …) …` chain.
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 10 4) fun m1 =>
        liftMR (Memory.storeNat m1 ⟨1, 4⟩ 0 4) fun m2 =>
          liftMR (Memory.storeNat m2 ⟨1, 8⟩ 2 4) fun m3 =>
            liftMR (Memory.storeNat m3 ⟨2, 0⟩ 20 4) fun m4 =>
              liftMR (Memory.storeNat m4 ⟨2, 4⟩ 1 4) fun m5 =>
                liftMR (Memory.storeNat m5 ⟨2, 8⟩ 3 4) fun m6 =>
                  liftMR (Memory.storeNat m6 ⟨3, 0⟩ 30 4) fun m7 =>
                    liftMR (Memory.storeNat m7 ⟨3, 4⟩ 2 4) fun m8 =>
                      liftMR (Memory.storeNat m8 ⟨3, 8⟩ 0 4) fun m9 =>
                        .ok (allocSt.setMem m9)) = .ok s' := by
    convert hexec using 11 <;> rfl
  -- Helper: every ub/err branch of any storeNat contradicts hexec'.
  -- Each `simp [liftMR]` reduces the liftMR of a ub/err to ub/err itself.
  cases h1 : Memory.storeNat allocSt.mem ⟨1, 0⟩ 10 4 with
  | ub _  => exfalso; rw [h1] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [h1] at hexec'; simp [liftMR] at hexec'
  | ok m1 =>
    rw [h1] at hexec'; simp only [liftMR] at hexec'
    cases h2 : Memory.storeNat m1 ⟨1, 4⟩ 0 4 with
    | ub _  => exfalso; rw [h2] at hexec'; simp [liftMR] at hexec'
    | err _ => exfalso; rw [h2] at hexec'; simp [liftMR] at hexec'
    | ok m2 =>
      rw [h2] at hexec'; simp only [liftMR] at hexec'
      cases h3 : Memory.storeNat m2 ⟨1, 8⟩ 2 4 with
      | ub _  => exfalso; rw [h3] at hexec'; simp [liftMR] at hexec'
      | err _ => exfalso; rw [h3] at hexec'; simp [liftMR] at hexec'
      | ok m3 =>
        rw [h3] at hexec'; simp only [liftMR] at hexec'
        cases h4 : Memory.storeNat m3 ⟨2, 0⟩ 20 4 with
        | ub _  => exfalso; rw [h4] at hexec'; simp [liftMR] at hexec'
        | err _ => exfalso; rw [h4] at hexec'; simp [liftMR] at hexec'
        | ok m4 =>
          rw [h4] at hexec'; simp only [liftMR] at hexec'
          cases h5 : Memory.storeNat m4 ⟨2, 4⟩ 1 4 with
          | ub _  => exfalso; rw [h5] at hexec'; simp [liftMR] at hexec'
          | err _ => exfalso; rw [h5] at hexec'; simp [liftMR] at hexec'
          | ok m5 =>
            rw [h5] at hexec'; simp only [liftMR] at hexec'
            cases h6 : Memory.storeNat m5 ⟨2, 8⟩ 3 4 with
            | ub _  => exfalso; rw [h6] at hexec'; simp [liftMR] at hexec'
            | err _ => exfalso; rw [h6] at hexec'; simp [liftMR] at hexec'
            | ok m6 =>
              rw [h6] at hexec'; simp only [liftMR] at hexec'
              cases h7 : Memory.storeNat m6 ⟨3, 0⟩ 30 4 with
              | ub _  => exfalso; rw [h7] at hexec'; simp [liftMR] at hexec'
              | err _ => exfalso; rw [h7] at hexec'; simp [liftMR] at hexec'
              | ok m7 =>
                rw [h7] at hexec'; simp only [liftMR] at hexec'
                cases h8 : Memory.storeNat m7 ⟨3, 4⟩ 2 4 with
                | ub _  => exfalso; rw [h8] at hexec'; simp [liftMR] at hexec'
                | err _ => exfalso; rw [h8] at hexec'; simp [liftMR] at hexec'
                | ok m8 =>
                  rw [h8] at hexec'; simp only [liftMR] at hexec'
                  cases h9 : Memory.storeNat m8 ⟨3, 8⟩ 0 4 with
                  | ub _  => exfalso; rw [h9] at hexec'; simp [liftMR] at hexec'
                  | err _ => exfalso; rw [h9] at hexec'; simp [liftMR] at hexec'
                  | ok m9 =>
                    rw [h9] at hexec'
                    simp only [liftMR, Outcome.ok.injEq] at hexec'
                    subst hexec'
                    refine ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩,
                      ?_, ?_, ?_,
                      by decide, by decide, by decide,
                      by decide, by decide, by decide,
                      rfl, rfl, rfl⟩
                    -- All three lookups: n2 set last for "n2", n3 set last for "n3".
                    -- For "n1": setVar chain is n1, n2, n3; n1 was set first.
                    · simp [hAllocSt, State.setMem, State.setVar, State.init,
                            VarEnv.set, VarEnv.get,
                            show "n1" ≠ "n3" from by decide,
                            show "n1" ≠ "n2" from by decide]
                    · simp [hAllocSt, State.setMem, State.setVar, State.init,
                            VarEnv.set, VarEnv.get,
                            show "n2" ≠ "n3" from by decide]
                    · simp [hAllocSt, State.setMem, State.setVar, State.init,
                            VarEnv.set, VarEnv.get]

-- ===========================================================================
-- Section 13: Seven-node balanced binary search tree
-- ===========================================================================

/-- A seven-node balanced binary search tree (BST) construction program.

    Each node occupies 12 bytes: 4 for the integer value, 4 for the
    left-child block-id pointer, and 4 for the right-child block-id pointer
    (we use 4-byte block-id integers as a stand-in for pointers; null is 0).

    The BST has the in-order sequence $[1,2,3,4,5,6,7]$ with shape
    \begin{verbatim}
              4 (n1)
            /      \
         2 (n2)    6 (n3)
         /   \     /    \
       1     3   5      7
      (n4) (n5)(n6)   (n7)
    \end{verbatim}

    Total: 7 allocs + 21 stores = 28 IR statements.  Models the typical
    \texttt{malloc + struct-init} pattern of an unsafe C/Rust tree
    construction. -/
def bstProg : Stmt :=
  .seq (.alloc "n1" (.lit 12))
  (.seq (.alloc "n2" (.lit 12))
  (.seq (.alloc "n3" (.lit 12))
  (.seq (.alloc "n4" (.lit 12))
  (.seq (.alloc "n5" (.lit 12))
  (.seq (.alloc "n6" (.lit 12))
  (.seq (.alloc "n7" (.lit 12))
  -- Root n1: value=4, left=block 2, right=block 3
  (.seq (.store (.var "n1") (.lit 4) 4)
  (.seq (.store (.ptrAdd (.var "n1") (.lit 4)) (.lit 2) 4)
  (.seq (.store (.ptrAdd (.var "n1") (.lit 8)) (.lit 3) 4)
  -- n2: value=2, left=block 4, right=block 5
  (.seq (.store (.var "n2") (.lit 2) 4)
  (.seq (.store (.ptrAdd (.var "n2") (.lit 4)) (.lit 4) 4)
  (.seq (.store (.ptrAdd (.var "n2") (.lit 8)) (.lit 5) 4)
  -- n3: value=6, left=block 6, right=block 7
  (.seq (.store (.var "n3") (.lit 6) 4)
  (.seq (.store (.ptrAdd (.var "n3") (.lit 4)) (.lit 6) 4)
  (.seq (.store (.ptrAdd (.var "n3") (.lit 8)) (.lit 7) 4)
  -- n4 (leaf): value=1, left=null, right=null
  (.seq (.store (.var "n4") (.lit 1) 4)
  (.seq (.store (.ptrAdd (.var "n4") (.lit 4)) (.lit 0) 4)
  (.seq (.store (.ptrAdd (.var "n4") (.lit 8)) (.lit 0) 4)
  -- n5 (leaf): value=3, left=null, right=null
  (.seq (.store (.var "n5") (.lit 3) 4)
  (.seq (.store (.ptrAdd (.var "n5") (.lit 4)) (.lit 0) 4)
  (.seq (.store (.ptrAdd (.var "n5") (.lit 8)) (.lit 0) 4)
  -- n6 (leaf): value=5, left=null, right=null
  (.seq (.store (.var "n6") (.lit 5) 4)
  (.seq (.store (.ptrAdd (.var "n6") (.lit 4)) (.lit 0) 4)
  (.seq (.store (.ptrAdd (.var "n6") (.lit 8)) (.lit 0) 4)
  -- n7 (leaf): value=7, left=null, right=null
  (.seq (.store (.var "n7") (.lit 7) 4)
  (.seq (.store (.ptrAdd (.var "n7") (.lit 4)) (.lit 0) 4)
        (.store (.ptrAdd (.var "n7") (.lit 8)) (.lit 0) 4)
        ))))))))))))))))))))))))))

/-- **Seven-node BST construction correctness**.

    Starting from the initial empty heap, after executing
    \texttt{bstProg} the environment binds seven pointers
    $n_1, \ldots, n_7$ to the seven freshly-allocated blocks $1, \ldots, 7$
    (in allocation order).  All seven pointers are non-null, base-aligned,
    and pairwise non-aliasing — the provenance-based non-aliasing
    guarantee scales to seven heap objects.

    The proof structure is the same as
    \texttt{doubly\_linked\_list\_correct} extended from 9 to 21
    sequential stores; the proof-script length grows roughly linearly. -/
theorem bst_correct :
    IRTriple
      (fun s => s = State.init)
      bstProg
      (fun s =>
        s.env.get "n1" = some (.ptr ⟨1, 0⟩) ∧
        s.env.get "n2" = some (.ptr ⟨2, 0⟩) ∧
        s.env.get "n3" = some (.ptr ⟨3, 0⟩) ∧
        s.env.get "n4" = some (.ptr ⟨4, 0⟩) ∧
        s.env.get "n5" = some (.ptr ⟨5, 0⟩) ∧
        s.env.get "n6" = some (.ptr ⟨6, 0⟩) ∧
        s.env.get "n7" = some (.ptr ⟨7, 0⟩)) := by
  intro fuel s s' hs hexec
  subst hs
  -- Reduce sequences, allocs, and ptrAdd; leave storeNat opaque.
  simp only [bstProg, exec_seq, exec, liftMR, evalExpr, Ptr.add,
             show (0 : Int) ≤ 12 from by decide, ite_true] at hexec
  -- Name the seven cumulative post-alloc memories and the post-7-alloc state.
  set ma1 : Memory := (Memory.alloc Memory.empty 12).1
  set ma2 : Memory := (Memory.alloc ma1 12).1
  set ma3 : Memory := (Memory.alloc ma2 12).1
  set ma4 : Memory := (Memory.alloc ma3 12).1
  set ma5 : Memory := (Memory.alloc ma4 12).1
  set ma6 : Memory := (Memory.alloc ma5 12).1
  set ma7 : Memory := (Memory.alloc ma6 12).1
  set allocSt : State :=
    (((((((((((((State.init.setVar "n1" (.ptr ⟨1, 0⟩)).setMem ma1
                 ).setVar "n2" (.ptr ⟨2, 0⟩)).setMem ma2
               ).setVar "n3" (.ptr ⟨3, 0⟩)).setMem ma3
             ).setVar "n4" (.ptr ⟨4, 0⟩)).setMem ma4
           ).setVar "n5" (.ptr ⟨5, 0⟩)).setMem ma5
         ).setVar "n6" (.ptr ⟨6, 0⟩)).setMem ma6
       ).setVar "n7" (.ptr ⟨7, 0⟩)).setMem ma7
    with hAllocSt
  -- Reshape `hexec` to the 21-deep `liftMR (storeNat …) …` chain.
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 4 4) fun m1 =>
        liftMR (Memory.storeNat m1 ⟨1, 4⟩ 2 4) fun m2 =>
          liftMR (Memory.storeNat m2 ⟨1, 8⟩ 3 4) fun m3 =>
            liftMR (Memory.storeNat m3 ⟨2, 0⟩ 2 4) fun m4 =>
              liftMR (Memory.storeNat m4 ⟨2, 4⟩ 4 4) fun m5 =>
                liftMR (Memory.storeNat m5 ⟨2, 8⟩ 5 4) fun m6 =>
                  liftMR (Memory.storeNat m6 ⟨3, 0⟩ 6 4) fun m7 =>
                    liftMR (Memory.storeNat m7 ⟨3, 4⟩ 6 4) fun m8 =>
                      liftMR (Memory.storeNat m8 ⟨3, 8⟩ 7 4) fun m9 =>
                        liftMR (Memory.storeNat m9 ⟨4, 0⟩ 1 4) fun m10 =>
                          liftMR (Memory.storeNat m10 ⟨4, 4⟩ 0 4) fun m11 =>
                            liftMR (Memory.storeNat m11 ⟨4, 8⟩ 0 4) fun m12 =>
                              liftMR (Memory.storeNat m12 ⟨5, 0⟩ 3 4) fun m13 =>
                                liftMR (Memory.storeNat m13 ⟨5, 4⟩ 0 4) fun m14 =>
                                  liftMR (Memory.storeNat m14 ⟨5, 8⟩ 0 4) fun m15 =>
                                    liftMR (Memory.storeNat m15 ⟨6, 0⟩ 5 4) fun m16 =>
                                      liftMR (Memory.storeNat m16 ⟨6, 4⟩ 0 4) fun m17 =>
                                        liftMR (Memory.storeNat m17 ⟨6, 8⟩ 0 4) fun m18 =>
                                          liftMR (Memory.storeNat m18 ⟨7, 0⟩ 7 4) fun m19 =>
                                            liftMR (Memory.storeNat m19 ⟨7, 4⟩ 0 4) fun m20 =>
                                              liftMR (Memory.storeNat m20 ⟨7, 8⟩ 0 4) fun m21 =>
                                                .ok (allocSt.setMem m21)) = .ok s' := by
    convert hexec using 23 <;> rfl
  -- 21-deep case-split on each storeNat result.  Each ub / err branch
  -- contradicts `hexec'` via `simp [liftMR]`; the all-`ok` branch threads
  -- the post-store memory forward and finishes via the postcondition.
  obtain ⟨m1, hs1, hexec'⟩ : ∃ m, Memory.storeNat allocSt.mem ⟨1, 0⟩ 4 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m2, hs2, hexec'⟩ : ∃ m, Memory.storeNat m1 ⟨1, 4⟩ 2 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m3, hs3, hexec'⟩ : ∃ m, Memory.storeNat m2 ⟨1, 8⟩ 3 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m4, hs4, hexec'⟩ : ∃ m, Memory.storeNat m3 ⟨2, 0⟩ 2 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m5, hs5, hexec'⟩ : ∃ m, Memory.storeNat m4 ⟨2, 4⟩ 4 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m6, hs6, hexec'⟩ : ∃ m, Memory.storeNat m5 ⟨2, 8⟩ 5 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m7, hs7, hexec'⟩ : ∃ m, Memory.storeNat m6 ⟨3, 0⟩ 6 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m8, hs8, hexec'⟩ : ∃ m, Memory.storeNat m7 ⟨3, 4⟩ 6 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m9, hs9, hexec'⟩ : ∃ m, Memory.storeNat m8 ⟨3, 8⟩ 7 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m10, hs10, hexec'⟩ : ∃ m, Memory.storeNat m9 ⟨4, 0⟩ 1 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m11, hs11, hexec'⟩ : ∃ m, Memory.storeNat m10 ⟨4, 4⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m12, hs12, hexec'⟩ : ∃ m, Memory.storeNat m11 ⟨4, 8⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m13, hs13, hexec'⟩ : ∃ m, Memory.storeNat m12 ⟨5, 0⟩ 3 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m14, hs14, hexec'⟩ : ∃ m, Memory.storeNat m13 ⟨5, 4⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m15, hs15, hexec'⟩ : ∃ m, Memory.storeNat m14 ⟨5, 8⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m16, hs16, hexec'⟩ : ∃ m, Memory.storeNat m15 ⟨6, 0⟩ 5 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m17, hs17, hexec'⟩ : ∃ m, Memory.storeNat m16 ⟨6, 4⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m18, hs18, hexec'⟩ : ∃ m, Memory.storeNat m17 ⟨6, 8⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m19, hs19, hexec'⟩ : ∃ m, Memory.storeNat m18 ⟨7, 0⟩ 7 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m20, hs20, hexec'⟩ : ∃ m, Memory.storeNat m19 ⟨7, 4⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  obtain ⟨m21, hs21, hexec'⟩ : ∃ m, Memory.storeNat m20 ⟨7, 8⟩ 0 4 = .ok m ∧ _ :=
    liftMR_ok_inv hexec' ⟨s', rfl⟩
  -- `hexec'` is now `.ok (allocSt.setMem m21) = .ok s'`.
  simp only [Outcome.ok.injEq] at hexec'
  subst hexec'
  -- Prove the seven environment lookups.  Each variable was set in the
  -- alloc chain, with later sets shadowing earlier ones; lookups for
  -- `n1, …, n6` therefore need the `ni ≠ nj` inequalities for shadowing.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [hAllocSt, State.setMem, State.setVar, State.init,
          VarEnv.set, VarEnv.get,
          show "n1" ≠ "n2" from by decide, show "n1" ≠ "n3" from by decide,
          show "n1" ≠ "n4" from by decide, show "n1" ≠ "n5" from by decide,
          show "n1" ≠ "n6" from by decide, show "n1" ≠ "n7" from by decide,
          show "n2" ≠ "n3" from by decide, show "n2" ≠ "n4" from by decide,
          show "n2" ≠ "n5" from by decide, show "n2" ≠ "n6" from by decide,
          show "n2" ≠ "n7" from by decide, show "n3" ≠ "n4" from by decide,
          show "n3" ≠ "n5" from by decide, show "n3" ≠ "n6" from by decide,
          show "n3" ≠ "n7" from by decide, show "n4" ≠ "n5" from by decide,
          show "n4" ≠ "n6" from by decide, show "n4" ≠ "n7" from by decide,
          show "n5" ≠ "n6" from by decide, show "n5" ≠ "n7" from by decide,
          show "n6" ≠ "n7" from by decide]

-- ===========================================================================
-- Section 14: Read-back case studies (exercises the typed-load round-trip)
-- ===========================================================================

/-- A single-cell read-back program: allocate a 4-byte cell, store 42 in
    it, then load it back into a variable.  The first case study that
    actually \emph{reads} what it wrote. -/
def storeLoadProg : Stmt :=
  .seq (.alloc "p" (.lit 4))
  (.seq (.store (.var "p") (.lit 42) 4)
        (.load "v" (.var "p") 4))

/-- **Read-back correctness.**

    Starting from \texttt{State.init}, executing \texttt{storeLoadProg}
    binds variable \texttt{"v"} to \texttt{.int 42} — i.e., the value
    that was stored at the freshly-allocated cell is recovered exactly.

    This is the first case study in the suite to exercise the typed-load
    round-trip lemma \texttt{loadNat\_storeNat\_same}; previous case
    studies were pure-write or non-aliasing claims. -/
theorem store_load_correct :
    IRTriple
      (fun s => s = State.init)
      storeLoadProg
      (fun s => s.env.get "v" = some (.int 42)) := by
  intro fuel s s' hs hexec
  subst hs
  -- Reduce sequences and the .alloc; leave storeNat/loadNat opaque so we
  -- can apply the round-trip lemma.
  simp only [storeLoadProg, exec_seq, exec, liftMR, evalExpr,
             show (0 : Int) ≤ 4 from by decide, ite_true] at hexec
  -- Name the state immediately after .alloc "p" (.lit 4).  After the
  -- simp, hexec mentions Memory.alloc Memory.empty 4 directly.
  set allocSt : State :=
    (State.init.setVar "p" (.ptr ⟨1, 0⟩)).setMem (Memory.alloc Memory.empty 4).1
    with hAllocSt
  -- Reshape hexec to use allocSt and have storeNat / loadNat as the
  -- only opaque pieces.  The match-block produced by exec for store-then-load
  -- collapses to the expected form via `convert`.
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 42 4) fun m_after =>
        liftMR (Memory.loadNat m_after ⟨1, 0⟩ 4) fun n_val =>
          .ok ((allocSt.setMem m_after).setVar "v" (.int (Int.ofNat n_val)))) = .ok s' := by
    convert hexec using 4 <;> rfl
  -- Case-split on storeNat.
  cases hstore : Memory.storeNat allocSt.mem ⟨1, 0⟩ 42 4 with
  | ub _  => exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | ok m_after =>
    rw [hstore] at hexec'
    simp only [liftMR] at hexec'
    -- Apply the round-trip lemma: loadNat m_after = ok (42 % 2^32) = ok 42.
    have hload : Memory.loadNat m_after ⟨1, 0⟩ 4 = .ok (42 % 2 ^ (8 * 4)) :=
      Memory.loadNat_storeNat_same allocSt.mem ⟨1, 0⟩ 42 4 m_after hstore
    have h42 : (42 : Nat) % 2 ^ (8 * 4) = 42 := by decide
    rw [h42] at hload
    rw [hload] at hexec'
    simp only [liftMR, Outcome.ok.injEq] at hexec'
    subst hexec'
    -- s'.env.get "v" = some (.int (Int.ofNat 42)) = some (.int 42)
    simp [hAllocSt, State.setMem, State.setVar, State.init, VarEnv.set, VarEnv.get]

/-- A read-back through pointer arithmetic: store at offset 4 of an
    8-byte allocation, then load from the same offset.  Verifies that
    \texttt{loadNat\_storeNat\_same} composes correctly with
    \texttt{ptrAdd} arithmetic. -/
def storeLoadOffsetProg : Stmt :=
  .seq (.alloc "p" (.lit 8))
  (.seq (.store (.ptrAdd (.var "p") (.lit 4)) (.lit 99) 4)
        (.load "v" (.ptrAdd (.var "p") (.lit 4)) 4))

/-- **Offset read-back correctness.**  After storing 99 at offset 4 of a
    fresh 8-byte allocation and loading the same 4 bytes back, the value
    is exactly 99. -/
theorem store_load_offset_correct :
    IRTriple
      (fun s => s = State.init)
      storeLoadOffsetProg
      (fun s => s.env.get "v" = some (.int 99)) := by
  intro fuel s s' hs hexec
  subst hs
  simp only [storeLoadOffsetProg, exec_seq, exec, liftMR, evalExpr, Ptr.add,
             show (0 : Int) ≤ 8 from by decide, ite_true] at hexec
  set allocSt : State :=
    (State.init.setVar "p" (.ptr ⟨1, 0⟩)).setMem (Memory.alloc Memory.empty 8).1
    with hAllocSt
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 4⟩ 99 4) fun m_after =>
        liftMR (Memory.loadNat m_after ⟨1, 4⟩ 4) fun n_val =>
          .ok ((allocSt.setMem m_after).setVar "v" (.int (Int.ofNat n_val)))) = .ok s' := by
    convert hexec using 6 <;> rfl
  cases hstore : Memory.storeNat allocSt.mem ⟨1, 4⟩ 99 4 with
  | ub _  => exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [hstore] at hexec'; simp [liftMR] at hexec'
  | ok m_after =>
    rw [hstore] at hexec'
    simp only [liftMR] at hexec'
    have hload : Memory.loadNat m_after ⟨1, 4⟩ 4 = .ok (99 % 2 ^ (8 * 4)) :=
      Memory.loadNat_storeNat_same allocSt.mem ⟨1, 4⟩ 99 4 m_after hstore
    have h99 : (99 : Nat) % 2 ^ (8 * 4) = 99 := by decide
    rw [h99] at hload
    rw [hload] at hexec'
    simp only [liftMR, Outcome.ok.injEq] at hexec'
    subst hexec'
    simp [hAllocSt, State.setMem, State.setVar, State.init, VarEnv.set, VarEnv.get]

/-- Two-cell read-back: allocate two cells, store distinct values at each,
    then load both back.  Exercises the multi-block round-trip via the
    new `loadBytes_storeBytes_diff_block` lemma: storing at the second
    cell does not affect the first cell's contents. -/
def twoCellReadBackProg : Stmt :=
  .seq (.alloc "p1" (.lit 4))
  (.seq (.alloc "p2" (.lit 4))
  (.seq (.store (.var "p1") (.lit 10) 4)
  (.seq (.store (.var "p2") (.lit 20) 4)
  (.seq (.load "v1" (.var "p1") 4)
        (.load "v2" (.var "p2") 4)))))

/-- **Two-cell read-back correctness.**  After allocating two cells,
    storing distinct values, and loading both back, the variables hold
    the originally stored values.  This is the first case study to
    chain multiple non-aliasing stores with subsequent loads — the
    pattern that linked-list traversal and other heap-algorithm proofs
    will reuse. -/
theorem two_cell_read_back_correct :
    IRTriple
      (fun s => s = State.init)
      twoCellReadBackProg
      (fun s => s.env.get "v1" = some (.int 10) ∧
                s.env.get "v2" = some (.int 20)) := by
  intro fuel s s' hs hexec
  subst hs
  -- Reduce sequences, both allocs, and leave storeNat / loadNat opaque.
  simp only [twoCellReadBackProg, exec_seq, exec, liftMR, evalExpr,
             show (0 : Int) ≤ 4 from by decide, ite_true] at hexec
  -- Name the post-two-allocs state.  Allocs deterministically pick
  -- blocks 1 and 2 starting from Memory.empty (nextId = 1).
  set m1mem : Memory := (Memory.alloc Memory.empty 4).1
  set m2mem : Memory := (Memory.alloc m1mem 4).1
  set allocSt : State :=
    (((State.init.setVar "p1" (.ptr ⟨1, 0⟩)).setMem m1mem
      ).setVar "p2" (.ptr ⟨2, 0⟩)).setMem m2mem
    with hAllocSt
  -- Reshape hexec.  Note: the load order matters — v1 is loaded BEFORE v2,
  -- but the stores already finished.
  have hexec' :
      (liftMR (Memory.storeNat allocSt.mem ⟨1, 0⟩ 10 4) fun m_s1 =>
        liftMR (Memory.storeNat m_s1 ⟨2, 0⟩ 20 4) fun m_s2 =>
          liftMR (Memory.loadNat m_s2 ⟨1, 0⟩ 4) fun n1 =>
            liftMR (Memory.loadNat m_s2 ⟨2, 0⟩ 4) fun n2 =>
              .ok (((allocSt.setMem m_s2).setVar "v1" (.int (Int.ofNat n1))
                   ).setVar "v2" (.int (Int.ofNat n2)))) = .ok s' := by
    convert hexec using 8 <;> rfl
  -- Discharge each storeNat / loadNat.
  cases hs1 : Memory.storeNat allocSt.mem ⟨1, 0⟩ 10 4 with
  | ub _  => exfalso; rw [hs1] at hexec'; simp [liftMR] at hexec'
  | err _ => exfalso; rw [hs1] at hexec'; simp [liftMR] at hexec'
  | ok m_s1 =>
    rw [hs1] at hexec'; simp only [liftMR] at hexec'
    cases hs2 : Memory.storeNat m_s1 ⟨2, 0⟩ 20 4 with
    | ub _  => exfalso; rw [hs2] at hexec'; simp [liftMR] at hexec'
    | err _ => exfalso; rw [hs2] at hexec'; simp [liftMR] at hexec'
    | ok m_s2 =>
      rw [hs2] at hexec'; simp only [liftMR] at hexec'
      -- Round-trip for v1: load m_s2 at ⟨1,0⟩.  The store at ⟨2,0⟩ does not
      -- affect block 1 (diff_block); the load at ⟨1,0⟩ sees the value from
      -- the FIRST store (m_s1 ⟨1,0⟩ = encoded 10).
      have hload_v1_step1 : Memory.loadNat m_s1 ⟨1, 0⟩ 4 = .ok (10 % 2 ^ (8 * 4)) :=
        Memory.loadNat_storeNat_same allocSt.mem ⟨1, 0⟩ 10 4 m_s1 hs1
      have hload_v1 : Memory.loadNat m_s2 ⟨1, 0⟩ 4 = .ok (10 % 2 ^ (8 * 4)) := by
        -- loadNat = loadBytes >>= decodeNat; loadBytes is unchanged across
        -- the m_s1 → m_s2 store (diff_block: 1 ≠ 2).
        unfold Memory.loadNat
        rw [Memory.storeNat] at hs2
        have hlb : Memory.loadBytes m_s2 ⟨1, 0⟩ 4 = Memory.loadBytes m_s1 ⟨1, 0⟩ 4 :=
          Memory.loadBytes_storeBytes_diff_block m_s1 ⟨2, 0⟩ ⟨1, 0⟩ 4 4
            (Memory.encodeNat 20 4) m_s2 hs2 (by decide)
        rw [hlb]
        unfold Memory.loadNat at hload_v1_step1
        exact hload_v1_step1
      have h10 : (10 : Nat) % 2 ^ (8 * 4) = 10 := by decide
      rw [h10] at hload_v1
      rw [hload_v1] at hexec'; simp only [liftMR] at hexec'
      -- Round-trip for v2.
      have hload_v2 : Memory.loadNat m_s2 ⟨2, 0⟩ 4 = .ok (20 % 2 ^ (8 * 4)) :=
        Memory.loadNat_storeNat_same m_s1 ⟨2, 0⟩ 20 4 m_s2 hs2
      have h20 : (20 : Nat) % 2 ^ (8 * 4) = 20 := by decide
      rw [h20] at hload_v2
      rw [hload_v2] at hexec'; simp only [liftMR, Outcome.ok.injEq] at hexec'
      subst hexec'
      -- s' now has v1 = .int 10 and v2 = .int 20.
      refine ⟨?_, ?_⟩
      · simp [hAllocSt, State.setMem, State.setVar, State.init, VarEnv.set, VarEnv.get,
              show "p1" ≠ "v2" from by decide, show "p1" ≠ "v1" from by decide,
              show "v1" ≠ "v2" from by decide]
      · simp [hAllocSt, State.setMem, State.setVar, State.init, VarEnv.set, VarEnv.get]

end LeanMVerify.IR
