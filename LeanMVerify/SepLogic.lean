import LeanMVerify.SepLogic.Heap
import LeanMVerify.SepLogic.Connectives
import LeanMVerify.SepLogic.Properties
import LeanMVerify.SepLogic.HoareTriple
import LeanMVerify.SepLogic.Examples

/-!
# Separation Logic for Unsafe Rust / C Verification

This module provides the separation logic layer built on top of
the concrete memory model (`LeanMVerify.Memory`).

Module hierarchy:
  Heap        — `Heap = Ptr → Option Byte`, Disjoint, union
  Connectives — `HProp`, emp, ↦, ∗, -∗, entailment (⊢ₛ)
  Properties  — algebraic laws: commutativity, associativity, unit
  HoareTriple — `{P} c {Q}`, frame rule, consequence, sequencing
-/