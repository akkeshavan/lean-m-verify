import LeanMVerify.Memory.Operations

/-!
# Typed Value Encoding

Defines the correspondence between typed values (unsigned/signed integers,
pointers) and their byte-level representation in memory.

## Conventions

- **Integers** are stored in **little-endian** byte order (byte 0 = LSB).
  Each byte is `Byte.concrete b` for some `b : Fin 256`.

- **Pointers** are stored as 8 `Byte.ptrByte bid off i` bytes (i = 0..7).
  Encoding both `bid` (block identity) and `off` (offset) in every byte
  preserves full provenance through any sequence of byte-level copies.

## Round-Trip Property

The central correctness property (proved in `Lemmas.lean`):

    decodeNat n (encodeNat v n) = ok v       (for v < 2^(8*n))
    decodePtr   (encodePtr p)   = ok p

These follow immediately from the definitions without memory reads,
making them easy to prove and use as rewrite rules.
-/

namespace LeanMVerify.Memory

open MemResult

-- ---------------------------------------------------------------------------
-- Integer encoding / decoding
-- ---------------------------------------------------------------------------

/-- Encode natural number `v` as `n` little-endian bytes.
    Byte `i` carries bits `[8i, 8(i+1))` of `v`. Values ≥ 2^(8n) are
    silently truncated (the upper bits are dropped). -/
def encodeNat (v : Nat) (n : Nat) : Fin n → Byte :=
  fun i => .concrete ⟨(v >>> (8 * i.val)) % 256, Nat.mod_lt _ (by omega)⟩

/-- Decode `n` little-endian bytes to a natural number.

    Accumulates bytes from index 0 to n−1, shifting each by 8·i bits.
    Returns `uninitRead` if any byte is uninitialized; returns `uninitRead`
    (as a proxy) if a pointer byte is read as an integer (type confusion). -/
def decodeNat (n : Nat) (bs : Fin n → Byte) : MemResult Nat :=
  (List.range n).foldlM (fun acc k =>
    if h : k < n then
      match bs ⟨k, h⟩ with
      | .uninit       => throw (.uninitRead Ptr.null)
      | .ptrByte ..   => throw (.uninitRead Ptr.null)
      | .concrete c   => ok (acc ||| (c.val <<< (8 * k)))
    else ok acc   -- unreachable: List.range n only yields k < n
  ) 0

-- ---------------------------------------------------------------------------
-- Pointer encoding / decoding
-- ---------------------------------------------------------------------------

/-- Encode pointer `p` as 8 bytes.
    Each byte records the full (block, offset) pair plus its own index,
    so any 8-byte subsequence contains complete provenance. -/
def encodePtr (p : Ptr) : Fin 8 → Byte :=
  fun i => .ptrByte p.block p.offset i

/-- Decode 8 pointer bytes back to a `Ptr`.

    All 8 bytes must be `ptrByte` with the same `(block, offset)`.
    Any inconsistency (uninit, concrete, or differing provenance)
    raises `uninitRead` or `aliasingViolation`. -/
def decodePtr (bs : Fin 8 → Byte) : MemResult Ptr :=
  match bs ⟨0, by omega⟩ with
  | .uninit          => throw (.uninitRead Ptr.null)
  | .concrete _      => throw (.uninitRead Ptr.null)
  | .ptrByte bid off _ =>
    -- Verify all 8 bytes agree on (bid, off).
    (List.range 8).foldlM (fun _ k =>
      if h : k < 8 then
        match bs ⟨k, h⟩ with
        | .uninit              => throw (.uninitRead Ptr.null)
        | .concrete _          => throw (.uninitRead Ptr.null)
        | .ptrByte bid' off' _ =>
          if bid' = bid && off' = off then ok ()
          else throw .aliasingViolation
      else ok ()
    ) () >>= fun _ => ok ⟨bid, off⟩

-- ---------------------------------------------------------------------------
-- Typed memory loads
-- ---------------------------------------------------------------------------

/-- Load an `n`-byte unsigned integer from address `p`.
    Performs bounds/liveness checks, then decodes bytes little-endian. -/
def loadNat (m : Memory) (p : Ptr) (n : Nat) : MemResult Nat := do
  let bs ← loadBytes m p n
  decodeNat n bs

/-- Load a 1-byte unsigned integer (u8). -/
abbrev loadU8  (m : Memory) (p : Ptr) : MemResult Nat := loadNat m p 1

/-- Load a 2-byte unsigned integer (u16). -/
abbrev loadU16 (m : Memory) (p : Ptr) : MemResult Nat := loadNat m p 2

/-- Load a 4-byte unsigned integer (u32). -/
abbrev loadU32 (m : Memory) (p : Ptr) : MemResult Nat := loadNat m p 4

/-- Load an 8-byte unsigned integer (u64). -/
abbrev loadU64 (m : Memory) (p : Ptr) : MemResult Nat := loadNat m p 8

/-- Load an `n`-byte signed integer from address `p`.
    Interprets the unsigned two's-complement representation as a signed
    `Int` in the range `[-(2^(8n-1)), 2^(8n-1))`. -/
def loadInt (m : Memory) (p : Ptr) (n : Nat) : MemResult Int := do
  let v   ← loadNat m p n
  let half := 2 ^ (n * 8 - 1)
  if v < half then ok (Int.ofNat v)
  else ok (Int.ofNat v - Int.ofNat (2 ^ (n * 8)))

/-- Load an 8-byte pointer from address `p`.
    Reconstructs the full provenance from the `ptrByte` representation. -/
def loadPtr (m : Memory) (p : Ptr) : MemResult Ptr := do
  let bs ← loadBytes m p 8
  decodePtr bs

-- ---------------------------------------------------------------------------
-- Typed memory stores
-- ---------------------------------------------------------------------------

/-- Store natural number `v` as `n` little-endian bytes at address `p`. -/
def storeNat (m : Memory) (p : Ptr) (v : Nat) (n : Nat) : MemResult Memory :=
  storeBytes m p n (encodeNat v n)

/-- Store signed integer `v` as `n` two's-complement bytes at address `p`. -/
def storeInt (m : Memory) (p : Ptr) (v : Int) (n : Nat) : MemResult Memory :=
  let pow2n := (2 : Nat) ^ (n * 8)
  -- Reduce v modulo 2^(8n) to its unsigned representation.
  let uv := (v % pow2n + pow2n).toNat % pow2n
  storeNat m p uv n

/-- Store pointer `q` at address `p` (writes 8 `ptrByte` bytes). -/
def storePtr (m : Memory) (p : Ptr) (q : Ptr) : MemResult Memory :=
  storeBytes m p 8 (encodePtr q)

end LeanMVerify.Memory
