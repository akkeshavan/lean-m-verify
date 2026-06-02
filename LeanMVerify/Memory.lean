import LeanMVerify.Memory.Basic
import LeanMVerify.Memory.Operations
import LeanMVerify.Memory.Encoding
import LeanMVerify.Memory.Lemmas

/-!
# LeanMVerify.Memory

The memory model for unsafe Rust / C verification.
Re-exports all sub-modules in dependency order.

Module hierarchy:
  Basic      — core types: Ptr, Byte, Block, UBKind, MemResult
  Operations — Memory state and byte-level operations
  Encoding   — typed value encode / decode (Int, Ptr)
  Lemmas     — machine-checked correctness theorems
-/
