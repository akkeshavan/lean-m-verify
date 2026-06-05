import Mathlib.Tactic
import LeanMVerify.MIR.Semantics
import LeanMVerify.MIR.Translator

/-!
# MIR → IR Translation Correctness

Proves that the MIR → IR translator preserves execution semantics via a
simulation relation.

## Simulation relation

`MIRState.Sound ms s` asserts that:
- Every defined MIR local `_n` maps to the same value as IR variable `"_n"`.
- The memory components are identical.

## Proof status

**Proved:**
- `evalOperand_correct` — operand evaluation agrees across the translation.
- `execStatement_correct` — single-statement simulation (uses `evalRvalue_correct`
  for `assign`; straight-line cases are trivial).
- `execStatements_correct` — list simulation by induction.

**Admitted:**
- `localName_injective` — `"_" ++ toString` is injective on `Nat`; routine
  but requires digit-encoding lemmas.
- `evalRvalue_correct` for `binaryOp`, `unaryOp`, `cast` — per-operator
  case analysis; key cases are routine but tedious.
- `translateBody_correct` — requires CFG simulation argument.
-/

namespace LeanMVerify.MIR

open LeanMVerify.IR
open LeanMVerify.Memory

-- ===========================================================================
-- Section 0: MemResult simp helpers
-- ===========================================================================

@[simp] private theorem mr_bind_ok {α β} (a : α) (f : α → MemResult β) :
    (MemResult.ok a : MemResult α) >>= f = f a := rfl

-- Option.bind (some a) f = f a  (not always @[simp] in all Lean versions)
@[simp] private theorem opt_bind_some {α β} (a : α) (f : α → Option β) :
    (some a : Option α) >>= f = f a := rfl

-- ===========================================================================
-- Section 1: Simulation relation
-- ===========================================================================

/-- `ms.Sound s` holds when every defined MIR local `_n` agrees with IR
    variable `"_n"` in `s`, and the heaps are identical. -/
def MIRState.Sound (ms : MIRState) (s : State) : Prop :=
  (∀ n v, ms.locals n = some v → s.env.get (localName n) = some v) ∧
  ms.mem = s.mem

-- ===========================================================================
-- Section 2: localName injectivity (admitted)
-- ===========================================================================

/-- `localName` (= `"_" ++ toString n`) is injective on `Nat`.
    The proof uses `String.append_right_inj` to cancel the `"_"` prefix and
    `Nat.repr_injective` (Lean 4 Std) to conclude from the decimal representations. -/
theorem localName_injective : Function.Injective localName := by
  intro m n h
  simp only [localName] at h
  -- Cancel the common "_" prefix to get: toString m = toString n
  have heq : toString m = toString n := (String.append_right_inj "_").mp h
  -- toString (n : Nat) = Nat.repr n by definition
  simp only [Nat.toString_eq_repr] at heq
  -- Nat.repr is injective (round-trip via toNat?)
  exact Nat.repr_injective heq

-- ===========================================================================
-- Section 3: Operand correctness
-- ===========================================================================

/-- If `ms.Sound s` and `evalOperand ms op = some v`, then
    `evalExpr s.env (translateOperand op) = .ok v`. -/
theorem evalOperand_correct
    (ms : MIRState) (s : State) (op : Operand) (v : Val)
    (hSound : ms.Sound s)
    (hEval : evalOperand ms op = some v) :
    evalExpr s.env (translateOperand op) = .ok v := by
  cases op with
  | copy p | move p =>
    simp only [evalOperand] at hEval
    have hget := hSound.1 p.local_ v hEval
    simp only [translateOperand, translatePlace, evalExpr, hget]
  | const sc =>
    simp only [evalOperand, Option.some.injEq] at hEval
    subst hEval
    cases sc <;> rfl   -- definitional reduction: translateScalar then evalExpr

-- ===========================================================================
-- Section 4: Rvalue correctness (partial)
-- ===========================================================================

/-- If `ms.Sound s` and `evalRvalue ms rv = some v`, then
    `evalExpr s.env (translateRvalue rv) = .ok v`.

    Proved for `use`, `ref`, `rawPtr`. Other cases admitted. -/
theorem evalRvalue_correct
    (ms : MIRState) (s : State) (rv : Rvalue) (v : Val)
    (hSound : ms.Sound s)
    (hEval : evalRvalue ms rv = some v) :
    evalExpr s.env (translateRvalue rv) = .ok v := by
  cases rv with
  | use op =>
    simp only [translateRvalue]
    exact evalOperand_correct ms s op v hSound hEval
  | binaryOp op l r =>
    simp only [evalRvalue] at hEval
    cases h_l : evalOperand ms l with
    | none => simp [h_l] at hEval
    | some lv =>
      simp only [h_l, opt_bind_some] at hEval
      cases h_r : evalOperand ms r with
      | none => simp [h_r] at hEval
      | some rv =>
        simp only [h_r, opt_bind_some] at hEval
        have hEl := evalOperand_correct ms s l lv hSound h_l
        have hEr := evalOperand_correct ms s r rv hSound h_r
        simp only [translateRvalue, translateBinOp]
        -- Handle .div separately because the divisor-zero case needs by_cases.
        cases op with
        | div =>
          cases lv with
          | int a =>
            cases rv with
            | int b =>
              by_cases h0 : b = 0
              · -- b = 0: evalBinOp gives none → contradicts hEval
                simp [evalBinOp, h0] at hEval
              · -- b ≠ 0: both sides reduce to int (a / b)
                simp only [evalBinOp, Option.some.injEq] at hEval
                subst hEval
                simp [evalExpr, hEl, hEr, mr_bind_ok, h0]
            | ptr _ | bool _ => simp [evalBinOp] at hEval
          | ptr _ | bool _ => simp [evalBinOp] at hEval
        | _ =>
          -- All other ops and all value-type mismatches: simp_all closes.
          cases lv <;> cases rv <;>
            simp_all [evalBinOp, evalExpr, mr_bind_ok]
  | unaryOp op operand =>
    simp only [evalRvalue] at hEval
    cases h_v : evalOperand ms operand with
    | none => simp [h_v] at hEval
    | some opv =>
      simp only [h_v, opt_bind_some] at hEval
      have hE := evalOperand_correct ms s operand opv hSound h_v
      simp only [translateRvalue, translateUnOp]
      cases op <;> cases opv <;>
        simp_all [evalUnOp, evalExpr, mr_bind_ok]
  | ref p | rawPtr p =>
    simp only [translateRvalue]
    exact evalOperand_correct ms s (.copy p) v hSound hEval
  | cast kind op =>
    cases kind with
    | intToInt =>
      simp only [translateRvalue]
      exact evalOperand_correct ms s op v hSound hEval
    | intToPtr =>
      -- MIR semantics: identity (passes operand value through)
      -- Translation: translateOperand op (also identity, fixed to avoid IR error)
      simp only [translateRvalue]
      exact evalOperand_correct ms s op v hSound hEval
    | ptrToInt =>
      simp only [translateRvalue]
      -- Unfold evalRvalue in hEval so h_v can be applied
      simp only [evalRvalue] at hEval
      cases h_v : evalOperand ms op with
      | none => simp [h_v] at hEval
      | some opv =>
        simp only [h_v, opt_bind_some] at hEval
        have hE := evalOperand_correct ms s op opv hSound h_v
        cases opv <;> simp_all [evalExpr, mr_bind_ok]

-- ===========================================================================
-- Section 5: setLocal / setVar agreement
-- ===========================================================================

/-- Setting local `n` in MIR and variable `"_n"` in IR preserves soundness. -/
theorem setLocal_setVar_sound
    (ms : MIRState) (s : State) (n : LocalIdx) (v : Val)
    (hSound : ms.Sound s) :
    (ms.setLocal n v).Sound (s.setVar (localName n) v) := by
  constructor
  · intro k w hk
    simp only [MIRState.setLocal] at hk
    by_cases heq : k = n
    · -- Same local: value just written
      simp only [heq, ite_true] at hk
      have hw : w = v := (Option.some.inj hk).symm
      subst hw
      simp [State.setVar, VarEnv.set, VarEnv.get, heq]
    · -- Different local: unchanged
      simp only [heq, ite_false] at hk
      have hget := hSound.1 k w hk
      have hne : localName k ≠ localName n := fun h => heq (localName_injective h)
      simp only [State.setVar, VarEnv.set, VarEnv.get, if_neg hne]
      exact hget
  · simp only [MIRState.setLocal, State.setVar, hSound.2]

-- ===========================================================================
-- Section 6: Statement correctness
-- ===========================================================================

/-- Single-statement simulation: if `ms.Sound s` and `execStatement ms stmt = some ms'`,
    then executing the translated IR statement in `s` yields `ok s'` with `ms'.Sound s'`.

    Proved for all cases (assign uses `evalRvalue_correct`). -/
theorem execStatement_correct
    (ms : MIRState) (s : State) (stmt : StatementKind) (ms' : MIRState)
    (hSound : ms.Sound s)
    (hExec : execStatement ms stmt = some ms') :
    ∃ s' : State,
      exec 1 s (translateStatement stmt) = .ok s' ∧
      ms'.Sound s' := by
  cases stmt with
  | assign dest rv =>
    simp only [execStatement] at hExec
    cases h_rv : evalRvalue ms rv with
    | none => simp [h_rv] at hExec
    | some w =>
      -- Rewrite evalRvalue ms rv → some w, then reduce the bind, then strip .ok.
      simp only [h_rv, opt_bind_some, Option.some.injEq] at hExec
      subst hExec
      simp only [translateStatement, exec_assign, liftMR]
      have hIR := evalRvalue_correct ms s rv w hSound h_rv
      rw [hIR]
      exact ⟨_, rfl, setLocal_setVar_sound ms s dest.local_ w hSound⟩
  | storageLive _ | storageDead _ | noop =>
    simp only [execStatement, Option.some.injEq] at hExec
    subst hExec
    simp only [translateStatement]
    exact ⟨s, exec_skip 1 s, hSound⟩

-- ===========================================================================
-- Section 7: Statement-list correctness
-- ===========================================================================

/-- List simulation: executing a list of MIR statements is simulated by the
    translated IR sequence.  Proved by induction. -/
theorem execStatements_correct
    (stmts : List StatementKind)
    (ms : MIRState) (s : State) (ms' : MIRState)
    (hSound : ms.Sound s)
    (hExec : execStatements ms stmts = some ms') :
    ∃ s' : State,
      exec 1 s (translateStatements stmts) = .ok s' ∧
      ms'.Sound s' := by
  induction stmts generalizing ms s with
  | nil =>
    simp only [execStatements, Option.some.injEq] at hExec
    subst hExec
    exact ⟨s, exec_skip 1 s, hSound⟩
  | cons stmt rest ih =>
    simp only [execStatements] at hExec
    cases h_stmt : execStatement ms stmt with
    | none => simp [h_stmt] at hExec
    | some ms_mid =>
      simp only [h_stmt] at hExec
      -- hExec : execStatements ms_mid rest = some ms'
      obtain ⟨s_mid, hexec_stmt, hSound_mid⟩ :=
        execStatement_correct ms s stmt ms_mid hSound h_stmt
      cases rest with
      | nil =>
        -- hExec is in bind form: (some ms_mid >>= fun m => execStatements m []) = some ms'
        -- Reduce the bind, then reduce execStatements ms_mid [] = some ms_mid.
        simp only [opt_bind_some] at hExec
        -- Now hExec : execStatements ms_mid [] = some ms', which reduces to some ms_mid = some ms'
        change some ms_mid = some ms' at hExec
        have hms' : ms_mid = ms' := Option.some.inj hExec
        subst hms'
        simp only [translateStatements]
        exact ⟨s_mid, hexec_stmt, hSound_mid⟩
      | cons s2 rest2 =>
        obtain ⟨s', hexec_rest, hSound'⟩ := ih ms_mid s_mid hSound_mid hExec
        simp only [translateStatements, exec_seq, hexec_stmt]
        exact ⟨s', hexec_rest, hSound'⟩

-- ===========================================================================
-- Section 8: CFG-level translation correctness
-- ===========================================================================

-- (Deprecated helper: `Terminator.simpleSuccessor` was a draft predicate
-- replaced by `Body.SimpleForwardCFG` below.)

/-- A body has a \emph{simple forward CFG} when every terminator is either
    `return_`/`unreachable` (no successor) or `goto t` with `t > bb`
    (forward edge).  This excludes `switchInt`, `assert_`, and `call`
    terminators, which require additional reasoning about discriminant
    values and external call effects.  Loops (back edges) are also
    excluded by the strict-greater-than condition. -/
def Body.SimpleForwardCFG (body : Body) : Prop :=
  ∀ bb : BBIdx, ∀ blk : BasicBlock, body.getBlock bb = some blk →
    match blk.terminator with
    | .return_       => True
    | .unreachable   => True
    | .goto t        => t > bb
    | .assert_ _ _ t => t > bb
    | .call _ _ _ t  => t > bb
    | .switchInt _ [(_, t1)] t2 => t1 > bb ∧ t2 > bb
    | _              => False

/-- **Generalized translation correctness for simple forward CFGs.**

    For bodies whose terminators are only `return_`, `unreachable`, or
    `goto t` (with `t > bb`), MIR `execBody` and IR `exec` of the
    `translateFrom` linearisation simulate each other.  Proved by
    induction on `fuel`; the forward-CFG hypothesis ensures translateFrom's
    back-edge short-circuit never fires.

    \emph{Out of scope for this lemma:} `switchInt`, `assert_`, `call` —
    each requires extra discriminant / boolean / call-effect reasoning
    that we identify as future work. -/
theorem translateFrom_correct
    (body : Body) (hFwd : body.SimpleForwardCFG) :
    ∀ (fuel : Nat) (bb : BBIdx) (visited : List BBIdx)
      (_hVis : ∀ b ∈ visited, b < bb)
      (ms : MIRState) (s : State) (ms' : MIRState),
      ms.Sound s →
      execBody body ms fuel bb = some ms' →
      ∃ s' : State,
        exec 1 s (translateFrom body fuel bb visited) = .ok s' ∧
        ms'.Sound s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro bb visited _ ms s ms' _ hExec
    simp [execBody] at hExec
  | succ n ih =>
    intro bb visited hVis ms s ms' hSound hExec
    -- `bb ∉ visited`: every visited entry has index `< bb` so cannot equal `bb`.
    have hNotMem : bb ∉ visited := fun hmem => absurd (hVis bb hmem) (Nat.lt_irrefl _)
    have hNotVis : ¬ visited.contains bb = true := by
      intro h
      have hex := List.contains_iff_exists_mem_beq.mp h
      obtain ⟨b, hb_mem, hb_eq⟩ := hex
      have hb_eq' : bb = b := beq_iff_eq.mp hb_eq
      subst hb_eq'
      exact absurd (hVis bb hb_mem) (Nat.lt_irrefl _)
    simp [execBody] at hExec
    -- Dispatch on the block lookup.
    cases hblk : body.getBlock bb with
    | none => rw [hblk] at hExec; simp at hExec
    | some block =>
      rw [hblk] at hExec
      simp only [Option.bind] at hExec
      cases hstmts : execStatements ms block.stmts with
      | none => rw [hstmts] at hExec; simp at hExec
      | some ms_mid =>
        rw [hstmts] at hExec
        simp only at hExec
        obtain ⟨s_mid, hexec_stmts, hSound_mid⟩ :=
          execStatements_correct block.stmts ms s ms_mid hSound hstmts
        have hterm_fwd := hFwd bb block hblk
        -- Convert hNotVis to the equational form used by `simp [if_false]`.
        have hNotVis' : visited.contains bb = false := by
          cases h : visited.contains bb
          · rfl
          · exact absurd h hNotVis
        -- Dispatch on the terminator BEFORE unfolding translateFrom.
        cases hterm : block.terminator with
        | return_ =>
          rw [hterm] at hExec
          simp at hExec
          subst hExec
          refine ⟨s_mid, ?_, hSound_mid⟩
          show exec 1 s (translateFrom body (n+1) bb visited) = .ok s_mid
          unfold translateFrom
          simp only [hNotVis', Bool.false_eq_true, if_false, hblk, hterm]
          rw [exec_seq, hexec_stmts]
          exact exec_skip 1 s_mid
        | unreachable =>
          rw [hterm] at hExec
          simp at hExec
        | goto target =>
          rw [hterm] at hExec
          simp only at hExec
          have htarget : target > bb := by rw [hterm] at hterm_fwd; exact hterm_fwd
          have hVis' : ∀ b ∈ (bb :: visited), b < target := by
            intro b hb
            cases hb with
            | head => exact htarget
            | tail _ hb' => exact Nat.lt_trans (hVis b hb') htarget
          obtain ⟨s', hexec_rest, hSound'⟩ :=
            ih target (bb :: visited) hVis' ms_mid s_mid ms' hSound_mid hExec
          refine ⟨s', ?_, hSound'⟩
          show exec 1 s (translateFrom body (n+1) bb visited) = .ok s'
          unfold translateFrom
          simp only [hNotVis', Bool.false_eq_true, if_false, hblk, hterm]
          rw [exec_seq, hexec_stmts]
          exact hexec_rest
        | switchInt disc targets otherwise =>
          rw [hterm] at hExec hterm_fwd
          simp only at hExec
          -- ForwardCFG forces targets to a single-arm list.  Case on targets.
          rcases htargets : targets with _ | ⟨⟨val, thenBB⟩, rest⟩
          · -- targets = []  → hterm_fwd : False.
            rw [htargets] at hterm_fwd
            exact absurd hterm_fwd id
          · cases rest with
            | cons _ _ =>
              -- targets has ≥ 2 entries → hterm_fwd : False.
              rw [htargets] at hterm_fwd
              exact absurd hterm_fwd id
            | nil =>
              -- targets = [(val, thenBB)].
              rw [htargets] at hterm_fwd hExec
              -- hterm_fwd : thenBB > bb ∧ otherwise > bb
              obtain ⟨hThen, hOther⟩ := hterm_fwd
              have hVisThen : ∀ b ∈ (bb :: visited), b < thenBB := by
                intro b hb
                cases hb with
                | head => exact hThen
                | tail _ hb' => exact Nat.lt_trans (hVis b hb') hThen
              have hVisOther : ∀ b ∈ (bb :: visited), b < otherwise := by
                intro b hb
                cases hb with
                | head => exact hOther
                | tail _ hb' => exact Nat.lt_trans (hVis b hb') hOther
              -- MIR: evalOperand ms_mid disc = some (.int z).
              cases hdisc : evalOperand ms_mid disc with
              | none => rw [hdisc] at hExec; simp at hExec
              | some v =>
                cases v with
                | bool _ | ptr _ => rw [hdisc] at hExec; simp at hExec
                | int z =>
                  rw [hdisc] at hExec; simp only at hExec
                  have hE := evalOperand_correct ms_mid s_mid disc (.int z) hSound_mid hdisc
                  by_cases hVal : val = z
                  · -- Taken branch.
                    simp only [switchIntTarget, if_pos hVal] at hExec
                    obtain ⟨s', hexec_rest, hSound'⟩ :=
                      ih thenBB (bb :: visited) hVisThen ms_mid s_mid ms' hSound_mid hExec
                    refine ⟨s', ?_, hSound'⟩
                    show exec 1 s (translateFrom body (n + 1) bb visited) = .ok s'
                    unfold translateFrom
                    simp only [hNotVis', Bool.false_eq_true, if_false, hblk, hterm, htargets]
                    rw [exec_seq, hexec_stmts]
                    show exec 1 s_mid
                      (.ite (.eq (translateOperand disc) (.lit val))
                            (translateFrom body n thenBB (bb :: visited))
                            (translateFrom body n otherwise (bb :: visited)))
                      = .ok s'
                    have hcond : evalExpr s_mid.env
                      (.eq (translateOperand disc) (.lit val)) = .ok (.bool true) := by
                      simp [evalExpr, hE, hVal]
                    rw [exec_ite_true _ _ _ _ _ hcond]
                    exact hexec_rest
                  · -- Otherwise branch.
                    simp only [switchIntTarget, if_neg hVal] at hExec
                    obtain ⟨s', hexec_rest, hSound'⟩ :=
                      ih otherwise (bb :: visited) hVisOther ms_mid s_mid ms' hSound_mid hExec
                    refine ⟨s', ?_, hSound'⟩
                    show exec 1 s (translateFrom body (n + 1) bb visited) = .ok s'
                    unfold translateFrom
                    simp only [hNotVis', Bool.false_eq_true, if_false, hblk, hterm, htargets]
                    rw [exec_seq, hexec_stmts]
                    show exec 1 s_mid
                      (.ite (.eq (translateOperand disc) (.lit val))
                            (translateFrom body n thenBB (bb :: visited))
                            (translateFrom body n otherwise (bb :: visited)))
                      = .ok s'
                    have hValNeq : (z == val) = false := by
                      by_cases hb : (z == val) = true
                      · exact absurd (beq_iff_eq.mp hb).symm hVal
                      · exact eq_false_of_ne_true hb
                    have hcond : evalExpr s_mid.env
                      (.eq (translateOperand disc) (.lit val)) = .ok (.bool false) := by
                      simp [evalExpr, hE, hValNeq]
                    rw [exec_ite_false _ _ _ _ _ hcond]
                    exact hexec_rest
        | assert_ cond expected target =>
          rw [hterm] at hExec
          simp only at hExec
          -- MIR exec for assert_: evalOperand ms_mid cond = some (.bool b), b = expected,
          -- then recurse to target.
          have htarget : target > bb := by rw [hterm] at hterm_fwd; exact hterm_fwd
          have hVis' : ∀ b ∈ (bb :: visited), b < target := by
            intro b hb
            cases hb with
            | head => exact htarget
            | tail _ hb' => exact Nat.lt_trans (hVis b hb') htarget
          -- Case-split on evalOperand cond in m_mid.
          cases hcond : evalOperand ms_mid cond with
          | none => rw [hcond] at hExec; simp at hExec
          | some v =>
            cases v with
            | int _ | ptr _ => rw [hcond] at hExec; simp at hExec
            | bool b =>
              rw [hcond] at hExec; simp only at hExec
              by_cases hb_exp : b = expected
              · rw [if_pos hb_exp] at hExec
                obtain ⟨s', hexec_rest, hSound'⟩ :=
                  ih target (bb :: visited) hVis' ms_mid s_mid ms' hSound_mid hExec
                refine ⟨s', ?_, hSound'⟩
                -- IR translation: `.seq stmts (.seq (.assert_ check) (translateFrom body n target vis'))`
                -- where check = e if expected else (.not e), e = translateOperand cond.
                show exec 1 s (translateFrom body (n+1) bb visited) = .ok s'
                unfold translateFrom
                simp only [hNotVis', Bool.false_eq_true, if_false, hblk, hterm]
                rw [exec_seq, hexec_stmts]
                -- The outer match on `.ok s_mid` reduces; now goal is
                -- `exec 1 s_mid (.seq (.assert_ check) (translateFrom ...)) = .ok s'`.
                simp only []
                rw [exec_seq]
                -- Show the assert_ passes.
                have hE := evalOperand_correct ms_mid s_mid cond (.bool b) hSound_mid hcond
                cases expected with
                | true =>
                  -- check = e = translateOperand cond.  evalExpr = .ok (.bool true).
                  have hb_eq : b = true := hb_exp
                  subst hb_eq
                  simp only [if_pos rfl]
                  show (match exec 1 s_mid (.assert_ (translateOperand cond)) with
                        | .ok s'' => exec 1 s'' (translateFrom body n target (bb :: visited))
                        | other => other) = .ok s'
                  simp only [exec, liftMR, hE]
                  exact hexec_rest
                | false =>
                  -- check = .not e.  evalExpr (.not e) = .ok (.bool (!false)) = .ok (.bool true).
                  have hb_eq : b = false := hb_exp
                  subst hb_eq
                  -- Compute evalExpr of `.not e`.
                  have hE_not : evalExpr s_mid.env (.not (translateOperand cond)) =
                      .ok (.bool true) := by
                    simp [evalExpr, hE]
                  show (match exec 1 s_mid (.assert_ (.not (translateOperand cond))) with
                        | .ok s'' => exec 1 s''
                            (translateFrom body n target (bb :: visited))
                        | other => other) = .ok s'
                  simp only [exec, liftMR, hE_not]
                  exact hexec_rest
              · rw [if_neg hb_exp] at hExec; simp at hExec
        | call _ _ dest target =>
          rw [hterm] at hExec
          simp only at hExec
          -- MIR exec for call: ms_mid.setLocal dest.local_ (.int 0), then recurse.
          have htarget : target > bb := by rw [hterm] at hterm_fwd; exact hterm_fwd
          have hVis' : ∀ b ∈ (bb :: visited), b < target := by
            intro b hb
            cases hb with
            | head => exact htarget
            | tail _ hb' => exact Nat.lt_trans (hVis b hb') htarget
          -- Build s_call: IR state after `.assign (localName dest.local_) (.lit 0)`.
          let s_call := s_mid.setVar (localName dest.local_) (.int 0)
          have hSound_call : (ms_mid.setLocal dest.local_ (.int 0)).Sound s_call :=
            setLocal_setVar_sound ms_mid s_mid dest.local_ (.int 0) hSound_mid
          obtain ⟨s', hexec_rest, hSound'⟩ :=
            ih target (bb :: visited) hVis'
              (ms_mid.setLocal dest.local_ (.int 0)) s_call ms' hSound_call hExec
          refine ⟨s', ?_, hSound'⟩
          show exec 1 s (translateFrom body (n+1) bb visited) = .ok s'
          unfold translateFrom
          simp only [hNotVis', Bool.false_eq_true, if_false, hblk, hterm]
          rw [exec_seq, hexec_stmts]
          -- After the outer match reduces, goal is exec on the inner seq.
          show exec 1 s_mid (.seq (.assign (localName dest.local_) (.lit 0))
                                  (translateFrom body n target (bb :: visited))) = .ok s'
          rw [exec_seq]
          -- `exec 1 s_mid (.assign (localName dest.local_) (.lit 0)) = .ok s_call`.
          have hassign : exec 1 s_mid (.assign (localName dest.local_) (.lit 0)) = .ok s_call := by
            simp only [exec_assign, liftMR, evalExpr]
            rfl
          rw [hassign]
          exact hexec_rest

/-- **Translation correctness** for terminating-entry bodies.

    The MIR semantics models only intra-block statement execution
    (`execStatements`), so a meaningful simulation theorem can connect MIR
    to IR only for blocks whose terminator translates to `.skip` —
    i.e. `return_` or `unreachable`.  Under this restriction the proof is
    the entry-block instance of `execStatements_correct`.

    \emph{This is a special case of `translateFrom_correct` above (for
    \texttt{Body.SimpleForwardCFG} bodies); see also that theorem for
    multi-block extension to \texttt{goto t} terminators with $t > bb$. -/
theorem translateBody_correct
    (body : Body) (ms ms' : MIRState) (s : State)
    (hSound : ms.Sound s)
    (hExec : execStatements ms (body.getBlock 0 |>.map (·.stmts) |>.getD []) = some ms')
    (hTerm : ∀ blk, body.getBlock 0 = some blk →
              blk.terminator = .return_ ∨ blk.terminator = .unreachable) :
    ∃ s' : State,
      exec 1 s (translateBody body) = .ok s' ∧
      ms'.Sound s' := by
  -- Discriminate on whether the entry block exists.
  cases hblk : body.getBlock 0 with
  | none =>
    -- Empty CFG: `translateBody` is `.skip`; `hExec` collapses to `ms = ms'`.
    rw [hblk] at hExec
    simp only [Option.map, Option.getD, execStatements,
               Option.some.injEq] at hExec
    subst hExec
    refine ⟨s, ?_, hSound⟩
    -- translateBody body = translateFrom body (n+1) 0 [] → match getBlock = none → .skip
    show exec 1 s (translateFrom body (body.blocks.length + 1) 0 []) = .ok s
    unfold translateFrom
    simp [hblk]
  | some block0 =>
    -- Entry block exists.  Use `execStatements_correct` on its statements.
    rw [hblk] at hExec
    simp only [Option.map, Option.getD] at hExec
    obtain ⟨s_mid, hexec_stmts, hSound_mid⟩ :=
      execStatements_correct block0.stmts ms s ms' hSound hExec
    refine ⟨s_mid, ?_, hSound_mid⟩
    -- The terminator translation produces `.skip` by `hTerm`.
    have hTerm0 := hTerm block0 hblk
    show exec 1 s (translateFrom body (body.blocks.length + 1) 0 []) = .ok s_mid
    unfold translateFrom
    -- Reduce: fuel = .succ n, visited.contains 0 = false, getBlock = some block0.
    simp only [hblk, List.contains_nil, Bool.false_eq_true, if_false]
    rcases hTerm0 with hret | hunr
    · -- `return_` terminator: rest = .skip.  Conclusion is `.seq stmts .skip`.
      rw [hret]
      simp only []
      rw [exec_seq, hexec_stmts]
      exact exec_skip 1 s_mid
    · -- `unreachable` terminator: same shape.
      rw [hunr]
      simp only []
      rw [exec_seq, hexec_stmts]
      exact exec_skip 1 s_mid

end LeanMVerify.MIR
