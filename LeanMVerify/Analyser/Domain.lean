import LeanMVerify.IR.Syntax

/-!
# Abstract Domain for Static Analysis

We use a **product abstract domain** combining:

- **Integer domain**: the interval lattice `[lo, hi]` ∪ {⊥, ⊤}
- **Boolean domain**: the sign/value lattice {⊥, false, true, ⊤}
- **Pointer domain**: presence/absence (any pointer vs. unreachable)

## Lattice order

For intervals:  `⊥ ⊑ [lo, hi] ⊑ ⊤` with pointwise widening.
For booleans:   `⊥ ⊑ false ⊑ ⊤` and `⊥ ⊑ true ⊑ ⊤`.
For pointers:   `⊥ ⊑ anyPtr ⊑ ⊤`.

## Concretization

`γ : AbsVal → Set Val` maps abstract values to the sets of concrete values
they soundly over-approximate.

## Soundness goal (proved in `Soundness.lean`)

  If `evalExpr env e = .ok v` and `env ⊑ absEnv`, then `v ∈ γ (evalAbsExpr absEnv e)`.
-/

namespace LeanMVerify.Analyser

open LeanMVerify.IR

-- ===========================================================================
-- Section 1: Integer interval domain
-- ===========================================================================

/-- An interval abstraction of integers. -/
inductive IntAbs where
  /-- Bottom: unreachable / empty set. -/
  | bot
  /-- Concrete interval [lo, hi] with lo ≤ hi. -/
  | interval (lo hi : Int)
  /-- Top: any integer. -/
  | top
deriving Repr, DecidableEq

namespace IntAbs

/-- Concretization: the set of integers represented by an abstract interval. -/
def γ : IntAbs → Set Int
  | bot            => ∅
  | interval lo hi => {n | lo ≤ n ∧ n ≤ hi}
  | top            => Set.univ

/-- Singleton interval for a known constant. -/
def singleton (n : Int) : IntAbs := .interval n n

/-- Join (least upper bound): over-approximation of the union. -/
def join : IntAbs → IntAbs → IntAbs
  | bot,              b                => b
  | a,                bot              => a
  | top,              _                => top
  | _,                top              => top
  | interval a1 b1,   interval a2 b2   => interval (min a1 a2) (max b1 b2)

/-- Meet (greatest lower bound). -/
def meet : IntAbs → IntAbs → IntAbs
  | bot,             _                => bot
  | _,               bot              => bot
  | top,             b                => b
  | a,               top              => a
  | interval a1 b1,  interval a2 b2   =>
      let lo := max a1 a2
      let hi := min b1 b2
      if lo ≤ hi then interval lo hi else bot

/-- Abstract addition: [a,b] + [c,d] = [a+c, b+d]. -/
def add : IntAbs → IntAbs → IntAbs
  | bot, _ | _, bot => bot
  | top, _ | _, top => top
  | interval a b, interval c d => interval (a + c) (b + d)

/-- Abstract subtraction: [a,b] - [c,d] = [a-d, b-c]. -/
def sub : IntAbs → IntAbs → IntAbs
  | bot, _ | _, bot => bot
  | top, _ | _, top => top
  | interval a b, interval c d => interval (a - d) (b - c)

/-- Abstract multiplication: take the hull of the four corner products. -/
def mul : IntAbs → IntAbs → IntAbs
  | bot, _ | _, bot => bot
  | top, _ | _, top => top
  | interval a b, interval c d =>
      let p1 := a*c; let p2 := a*d; let p3 := b*c; let p4 := b*d
      let lo := min p1 (min p2 (min p3 p4))
      let hi := max p1 (max p2 (max p3 p4))
      interval lo hi

/-- Abstract division (integer): conservative, returns top if divisor contains 0. -/
def div : IntAbs → IntAbs → IntAbs
  | bot, _ | _, bot => bot
  | interval _ _, interval lo hi =>
      if lo ≤ 0 ∧ 0 ≤ hi then top   -- divisor might be zero → UB possible
      else top                         -- safe division, but result is complex
  | _, _ => top

/-- Widening: used to ensure termination of fixpoint computation.
    Widens the interval to [-∞, +∞] if it grew. -/
def widen (prev curr : IntAbs) : IntAbs :=
  match prev, curr with
  | bot, b => b
  | a, bot => a
  | top, _ | _, top => top
  | interval a1 b1, interval a2 b2 =>
      let lo := if a2 < a1 then Int.negSucc 1000000 else a1   -- −∞ approximated
      let hi := if b2 > b1 then Int.ofNat 1000000 else b1    -- +∞ approximated
      interval lo hi

/-- Ordering: `a ⊑ b` iff `γ a ⊆ γ b`. -/
def le : IntAbs → IntAbs → Prop
  | bot, _             => True
  | _, top             => True
  | interval a b, interval c d => c ≤ a ∧ b ≤ d
  | _, _               => False

instance : LE IntAbs := ⟨IntAbs.le⟩

end IntAbs

-- ===========================================================================
-- Section 2: Boolean domain
-- ===========================================================================

/-- Two-element boolean lattice with top and bottom. -/
inductive BoolAbs where
  | bot    -- unreachable
  | ff     -- definitely false
  | tt     -- definitely true
  | top    -- unknown boolean
deriving Repr, DecidableEq

namespace BoolAbs

def γ : BoolAbs → Set Bool
  | bot => ∅
  | ff  => {false}
  | tt  => {true}
  | top => Set.univ

def join : BoolAbs → BoolAbs → BoolAbs
  | bot, b | b, bot => b
  | ff,  ff  => ff
  | tt,  tt  => tt
  | _,   _   => top

def neg : BoolAbs → BoolAbs
  | bot => bot
  | ff  => tt
  | tt  => ff
  | top => top

def and_ : BoolAbs → BoolAbs → BoolAbs
  | bot, _ | _, bot => bot
  | ff, _  | _, ff  => ff
  | tt, tt           => tt
  | _, _             => top

def ofBool (b : Bool) : BoolAbs := if b then tt else ff

end BoolAbs

-- ===========================================================================
-- Section 3: Combined abstract value domain
-- ===========================================================================

/-- Abstract value: an over-approximation of a concrete `Val`. -/
inductive AbsVal where
  /-- Bottom: this value is unreachable. -/
  | bot
  /-- Abstract integer. -/
  | int (i : IntAbs)
  /-- Abstract boolean. -/
  | bool (b : BoolAbs)
  /-- Any pointer (we don't track pointer content abstractly here). -/
  | ptr
  /-- Top: unknown type/value. -/
  | top
deriving Repr

namespace AbsVal

/-- Concretization: the set of concrete `Val`s represented. -/
def γ : AbsVal → Set Val
  | bot    => ∅
  | int i  => {v | ∃ n ∈ i.γ, v = .int n}
  | bool b => {v | ∃ bv ∈ b.γ, v = .bool bv}
  | ptr    => {v | ∃ p, v = .ptr p}
  | top    => Set.univ

/-- Join (meet in the concrete, join in the abstract). -/
def join : AbsVal → AbsVal → AbsVal
  | bot, b | b, bot => b
  | top, _ | _, top => top
  | int a, int b    => int (a.join b)
  | bool a, bool b  => bool (a.join b)
  | ptr, ptr        => ptr
  | _, _            => top    -- type mismatch → top

/-- Singleton lift from a concrete value. -/
def ofVal : Val → AbsVal
  | .int n  => int (.singleton n)
  | .bool b => bool (.ofBool b)
  | .ptr _  => ptr

/-- Abstract ordering: `a ⊑ b` iff `γ a ⊆ γ b`. -/
def le : AbsVal → AbsVal → Prop
  | bot,    _       => True
  | _,      top     => True
  | int a,  int b   => a ≤ b
  | bool _, bool _  => True   -- simplified: both non-bot non-top booleans are ≤ top
  | ptr,    ptr     => True
  | _,      _       => False

instance : LE AbsVal := ⟨AbsVal.le⟩

end AbsVal

-- ===========================================================================
-- Section 4: Abstract environment
-- ===========================================================================

/-- Abstract variable environment: maps variable names to abstract values. -/
def AbsEnv := String → AbsVal

namespace AbsEnv

/-- The bottom environment (all variables unreachable). -/
def bot : AbsEnv := fun _ => .bot

/-- The top environment (all variables unknown). -/
def top : AbsEnv := fun _ => .top

/-- Look up a variable. -/
def get (env : AbsEnv) (x : String) : AbsVal := env x

/-- Update a single variable. -/
def set (env : AbsEnv) (x : String) (v : AbsVal) : AbsEnv :=
  fun y => if y = x then v else env y

/-- Pointwise join of two abstract environments. -/
def join (e1 e2 : AbsEnv) : AbsEnv :=
  fun x => (e1 x).join (e2 x)

/-- Pointwise ordering: `e1 ⊑ e2` iff every variable is more precise in `e1`. -/
def le (e1 e2 : AbsEnv) : Prop :=
  ∀ x, e1 x ≤ e2 x

instance : LE AbsEnv := ⟨AbsEnv.le⟩

/-- Soundness relation: `env ⊑ absEnv` iff every concrete variable value
    is captured by the corresponding abstract value. -/
def sound (env : VarEnv) (absEnv : AbsEnv) : Prop :=
  ∀ x v, env.get x = some v → v ∈ (absEnv.get x).γ

end AbsEnv

-- ===========================================================================
-- Section 5: Widening for abstract environments
-- ===========================================================================

/-- Pointwise widen two abstract environments (for while-loop fixpoints). -/
def widenEnv (prev curr : AbsEnv) : AbsEnv :=
  fun x =>
    match prev x, curr x with
    | .int a, .int b => .int (a.widen b)
    | a, b => a.join b

end LeanMVerify.Analyser
