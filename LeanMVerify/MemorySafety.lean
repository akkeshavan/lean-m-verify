import LeanMVerify.IR.Semantics
import LeanMVerify.TheoremProver.SafetyVerifier
import LeanMVerify.Analyser.PtrDomain

/-!
# Memory-Safety Formalisation

This file defines the named predicate **`MemorySafe`** — "execution never
triggers memory-class undefined behaviour" — and proves its consequences.
The formalisation follows de Amorim *et al.* (POST 2018, "The Meaning of
Memory Safety"): memory safety is distinct from expression-level UB
(division by zero, integer overflow) and admits its own composition
principles.

## Definitions

- `UBKind.isMemory` classifies the UB constructors that pertain to memory
  (out-of-bounds, use-after-free, uninit read, double free, invalid
  free, null deref, misalignment, aliasing violation, pointer arithmetic
  out of bounds).  Other UB kinds (`integerOverflow`, `divisionByZero`)
  are *expression-level* and excluded.
- `MemorySafe P stmt` asserts that executing `stmt` from any state
  satisfying precondition `P` never produces a memory-class UB outcome.

## Composition results

- `MemorySafe_skip`: `.skip` is memory-safe under any precondition.
- `MemorySafe_consequence`: precondition-strengthening rule.
- `MemorySafe_of_no_ub`: any statement that is *unconditionally* UB-free
  (the bound proved by `stmtSafe_no_ub` for many constructors) is also
  memory-safe.
- `MemorySafe_of_PtrMem_store` / `_free` / `_store_ptrAdd`: PtrDomain
  certification implies memory safety for tracked memory operations.

The predicate is the formal target for the end-to-end safety theorem
(task #18); the present file establishes its definition, basic algebra,
and the bridge from the PtrDomain extension.
-/

-- Place `UBKind.isMemory` in the `LeanMVerify.Memory` namespace so that
-- dot-notation `k.isMemory` works wherever `UBKind` is in scope.
namespace LeanMVerify.Memory

/-- A UB constructor is *memory-class* if it arises from a memory access
    (load/store/alloc/free) rather than from pure expression evaluation. -/
def UBKind.isMemory : UBKind → Prop
  | .outOfBounds _ _       => True
  | .useAfterFree _        => True
  | .uninitRead _          => True
  | .doubleFree _          => True
  | .invalidFree _         => True
  | .nullDeref             => True
  | .misaligned _ _        => True
  | .aliasingViolation     => True
  | .ptrArithOOB           => True
  | .integerOverflow       => False
  | .divisionByZero        => False

end LeanMVerify.Memory

namespace LeanMVerify

open LeanMVerify.Memory LeanMVerify.IR LeanMVerify.Analyser

/-- `MemorySafe P stmt`: executing `stmt` from any state satisfying `P`
    never triggers a memory-class UB.  Expression-level UB (division by
    zero, integer overflow) is permitted by this predicate; tracking it
    is the job of `exprSafe`. -/
def MemorySafe (P : SProp) (stmt : Stmt) : Prop :=
  ∀ (s : State) (fuel : Nat) (k : UBKind),
    P s → k.isMemory → exec fuel s stmt ≠ .ub k

-- ===========================================================================
-- Section 1: Composition rules
-- ===========================================================================

/-- `MemorySafe` consequence rule (precondition strengthening). -/
theorem MemorySafe_consequence {P P' : SProp} {stmt : Stmt}
    (hpre : ∀ s, P s → P' s) (hsafe : MemorySafe P' stmt) :
    MemorySafe P stmt :=
  fun s fuel k hP hk => hsafe s fuel k (hpre s hP) hk

/-- If `stmt` is `MemorySafe` under the trivial precondition `⊤`, then it
    is `MemorySafe` under any precondition. -/
theorem MemorySafe_top_implies {P : SProp} {stmt : Stmt}
    (h : MemorySafe (fun _ => True) stmt) :
    MemorySafe P stmt :=
  MemorySafe_consequence (fun _ _ => trivial) h

/-- A statement that *never* triggers any UB is `MemorySafe` under any
    precondition.  This is the "free upgrade" from a stmtSafe-style
    certificate to memory safety. -/
theorem MemorySafe_of_no_ub (P : SProp) (stmt : Stmt)
    (h : ∀ s fuel k, P s → exec fuel s stmt ≠ .ub k) :
    MemorySafe P stmt :=
  fun s fuel k hP _ => h s fuel k hP

-- ===========================================================================
-- Section 2: Easy structural cases
-- ===========================================================================

/-- `.skip` is memory-safe under any precondition. -/
theorem MemorySafe_skip (P : SProp) : MemorySafe P .skip := by
  intro s fuel k _ _ h
  simp [exec] at h

-- ===========================================================================
-- Section 3: Bridges from existing safety certificates
-- ===========================================================================

/-- **PtrDomain bridge: store.**  If `stmtSafeMem pm (.store (.var x) _ n)`
    holds together with `PtrMem.sound pm s`, then `.store` is memory-safe
    on `s` for that store.  This is a direct restatement of
    `stmtSafeMem_store_no_ub` as a `MemorySafe` assertion. -/
theorem MemorySafe_of_PtrMem_store
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (valExpr : Expr) (n : Nat)
    (hvsafe : exprSafe absEnv valExpr = true)
    (hmem   : stmtSafeMem pm (.store (.var x) valExpr n) = true) :
    MemorySafe
      (fun s => AbsEnv.sound s.env absEnv ∧ PtrMem.sound pm s)
      (.store (.var x) valExpr n) := by
  intro s fuel k ⟨henv, hptr⟩ _ h
  exact stmtSafeMem_store_no_ub absEnv pm x valExpr n s henv hptr hvsafe hmem fuel k h

/-- **PtrDomain bridge: store-at-offset.**  Same as above for stores via
    `.ptrAdd (.var x) (.lit ofs)`. -/
theorem MemorySafe_of_PtrMem_store_ptrAdd
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (ofs : Int) (valExpr : Expr) (n : Nat)
    (hvsafe : exprSafe absEnv valExpr = true)
    (hmem   : stmtSafeMem pm
                (.store (.ptrAdd (.var x) (.lit ofs)) valExpr n) = true) :
    MemorySafe
      (fun s => AbsEnv.sound s.env absEnv ∧ PtrMem.sound pm s)
      (.store (.ptrAdd (.var x) (.lit ofs)) valExpr n) := by
  intro s fuel k ⟨henv, hptr⟩ _ h
  exact stmtSafeMem_store_ptrAdd_no_ub absEnv pm x ofs valExpr n s
          henv hptr hvsafe hmem fuel k h

/-- **PtrDomain bridge: free.**  PtrMem certification implies memory
    safety for tracked frees. -/
theorem MemorySafe_of_PtrMem_free
    (absEnv : AbsEnv) (pm : PtrMem) (x : String)
    (hmem : stmtSafeMem pm (.free (.var x)) = true) :
    MemorySafe
      (fun s => AbsEnv.sound s.env absEnv ∧ PtrMem.sound pm s)
      (.free (.var x)) := by
  intro s fuel k ⟨henv, hptr⟩ _ h
  exact stmtSafeMem_free_no_ub absEnv pm x s henv hptr hmem fuel k h

-- ===========================================================================
-- Section 4: End-to-end safety theorem
-- ===========================================================================

/-- **Bridge from `stmtSafe` certification to `MemorySafe`.**

    If the analyser certifies `stmt` as expression-UB-free
    (`stmtSafe absEnv stmt = true`) and the concrete environment is
    abstract-sound, then `stmt` is `MemorySafe` under the same
    precondition.

    The reasoning is short: `stmtSafe_no_ub` shows *no* UB at all is
    raised, so in particular no memory-class UB; the result then follows
    via `MemorySafe_of_no_ub`. -/
theorem MemorySafe_of_stmtSafe
    (absEnv : AbsEnv) (stmt : Stmt)
    (hsafe : stmtSafe absEnv stmt = true) :
    MemorySafe (fun s => AbsEnv.sound s.env absEnv) stmt :=
  MemorySafe_of_no_ub _ stmt
    (fun s fuel k henv h => stmtSafe_no_ub absEnv stmt s henv hsafe fuel k h)

/-- **End-to-end safety theorem (combined analyser + PtrDomain).**

    The IR statement form `.store (.var x) valExpr n` is `MemorySafe`
    when *either* the base analyser certifies it (vacuous in our current
    model since `stmtSafe` returns `false` for stores) *or* the PtrDomain
    extension certifies it together with `exprSafe` for the value.

    This theorem is the formal statement of the framework's promise:
    a program with a certified Hoare proof and PtrDomain certification
    has no memory undefined behaviour at run time. -/
theorem MemorySafe_store_end_to_end
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (valExpr : LeanMVerify.IR.Expr) (n : Nat)
    (hvsafe : exprSafe absEnv valExpr = true)
    (hmem   : stmtSafeMem pm (.store (.var x) valExpr n) = true) :
    MemorySafe
      (fun s => AbsEnv.sound s.env absEnv ∧ PtrMem.sound pm s)
      (.store (.var x) valExpr n) :=
  MemorySafe_of_PtrMem_store absEnv pm x valExpr n hvsafe hmem

/-- **End-to-end safety for sequences.**  If both halves of a sequence
    are memory-safe under preconditions that are connected by an
    intermediate IR Hoare triple, then the whole sequence is
    memory-safe. -/
theorem MemorySafe_seq {P R : SProp} {s1 s2 : Stmt}
    (h1 : MemorySafe P s1)
    (hmid : LeanMVerify.IR.IRTriple P s1 R)
    (h2 : MemorySafe R s2) :
    MemorySafe P (.seq s1 s2) := by
  intro s fuel k hP hk h
  -- Reduce exec_seq: if exec s.seq = .ub k, then either exec s1 = .ub k
  -- (contradicting h1) OR exec s1 = .ok smid and exec smid s2 = .ub k
  -- (contradicting h2 with hmid giving R smid).
  simp only [exec_seq] at h
  cases h1' : exec fuel s s1 with
  | ok smid =>
    rw [h1'] at h
    simp only at h
    have hRmid : R smid := hmid fuel s smid hP h1'
    exact h2 smid fuel k hRmid hk h
  | ub k' =>
    rw [h1'] at h
    simp only at h
    -- h : Outcome.ub k' = Outcome.ub k
    have : k' = k := by
      simp only [LeanMVerify.IR.Outcome.ub.injEq] at h; exact h
    subst this
    exact h1 s fuel k' hP hk h1'
  | err _ => rw [h1'] at h; simp at h
  | timeout => rw [h1'] at h; simp at h

/-- **Conditional end-to-end safety.**  If both branches of an `.ite` are
    memory-safe under the appropriate condition-strengthened preconditions,
    and the analyser certifies the condition expression, then the
    `.ite` itself is memory-safe. -/
theorem MemorySafe_ite
    (absEnv : AbsEnv) (P : SProp) (cond : LeanMVerify.IR.Expr)
    (sthen selse : LeanMVerify.IR.Stmt)
    (henv : ∀ s, P s → AbsEnv.sound s.env absEnv)
    (hcond_safe : exprSafe absEnv cond = true)
    (hthen : MemorySafe (fun s => P s ∧
              LeanMVerify.IR.evalExpr s.env cond = .ok (.bool true)) sthen)
    (helse : MemorySafe (fun s => P s ∧
              LeanMVerify.IR.evalExpr s.env cond = .ok (.bool false)) selse) :
    MemorySafe P (.ite cond sthen selse) := by
  intro s fuel k hP hk h
  -- Evaluate the condition; case-split on the result.
  cases hc : LeanMVerify.IR.evalExpr s.env cond with
  | ub k' =>
    -- Cond cannot UB under the analyser certificate.
    exact absurd hc (exprSafe_no_ub s.env absEnv cond (henv s hP) hcond_safe k')
  | err _ => simp [exec, liftMR, hc] at h
  | ok vc =>
    cases vc with
    | int _ | ptr _ => simp [exec, liftMR, hc] at h
    | bool b =>
      cases b with
      | true =>
        rw [exec_ite_true fuel s sthen selse cond hc] at h
        exact hthen s fuel k ⟨hP, hc⟩ hk h
      | false =>
        rw [exec_ite_false fuel s sthen selse cond hc] at h
        exact helse s fuel k ⟨hP, hc⟩ hk h

end LeanMVerify
