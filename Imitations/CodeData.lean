module

@[expose] public section

/-!
# Finite checks for a block code

Ten blocks of 210 letters, with letters 1 and 2 written as the bits 0 and 1. The checks run in the kernel on the bits
of natural numbers.
-/

namespace Imitations.Internal

/-- The forbidden length for the period `p`. -/
def Lp (p : Nat) : Nat := if p = 1 then 3 else if p = 2 then 5 else if p = 3 then 9 else 3 * p - 5

/-- The blocks. Bit `o` is the letter at the place `o`. -/
def bk : Nat → Nat
  | 1 => 0x1b259349b26964d2d36964b64d26cb4da5934b4d92d934b49b269
  | 2 => 0x1b25934b64b26969b49b2d934b269365a6d2d26964b65a6d2d969
  | 4 => 0x1b26964b4d96c96cb4b25b2d26c9696cb4da4d2c9b4b64b65a6d2
  | 6 => 0x1b25a5b26964b4d92c9b2d26964b4b25a6c9a592d969365a6d269
  | 8 => 0x1b2d36934b4d92d9369b2d3696c96936934b26c964d96934b64da
  | 9 => 0x1b25b2d369364b26d26964d2c969b4b65a6d26969b26d26d364da
  | 11 => 0x1b26936964b49a5a6d2696cb4b26d2c96cb4b26964b64b26964da
  | 13 => 0x1b25934b65a6d2696c9a4d92c9b4b25a592d26d26964b49b2d269
  | 14 => 0x1b2d26d364b4b26d364d96c9b2d92d9369b2d92d934b64b4b64d2
  | 15 => 0x1b2d36934b65a4da592d2c96c969b259369b2d9349b2d26d364da
  | _ => 0

/-- The pairs of blocks that may be adjacent. -/
def pairs : List (Nat × Nat) :=
  [(2, 13), (13, 1), (13, 6), (13, 11), (1, 13), (6, 13), (11, 13), (13, 4),
    (14, 4), (14, 8), (14, 9), (15, 4), (15, 8), (15, 9), (4, 14), (8, 14), (9, 14), (4, 15), (8, 15), (9, 15)]

/-- Two adjacent blocks. -/
def two (a : Nat × Nat) : Nat := bk a.1 ||| (bk a.2 <<< 210)

/-! ### Runs of zeros -/

/-- Bit `q` of the result is one unless the bits `q, …, q + m` of `X` are zero. -/
def cov : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, X => X
  | f + 1, s, m, X =>
    match X with
    | 0 => 0
    | Y + 1 => bif Nat.ble m s then (Y + 1) ||| ((Y + 1) >>> m)
      else cov f (2 * s) (m - s) ((Y + 1) ||| ((Y + 1) >>> s))

/-- The words `X` and `Y` disagree somewhere on the places `q, …, q + m`, for every `q < k`. -/
def apart (m k X Y : Nat) : Bool := Nat.beq (cov 8 1 m (X ^^^ Y) % 2 ^ k) (2 ^ k - 1)

/-! ### The checks -/

/-- No short period in two adjacent blocks. -/
theorem check_short : (pairs.all fun a => (List.range 47).all fun p =>
    apart (Lp (p + 1) - (p + 1) - 1) (421 - Lp (p + 1)) (two a) (two a >>> (p + 1))) = true := by decide +kernel

/-- The windows of ninety letters in the pairs `a` and `b` are different when their places differ by `1, …, 209`. -/
def syncAt (a : Nat × Nat) : Bool := pairs.all fun b => (List.range 209).all fun d =>
  apart 89 (209 - d) (two a) (two b >>> (d + 1))

theorem sync_0 : syncAt (2, 13) = true := by decide +kernel
theorem sync_1 : syncAt (13, 1) = true := by decide +kernel
theorem sync_2 : syncAt (13, 6) = true := by decide +kernel
theorem sync_3 : syncAt (13, 11) = true := by decide +kernel
theorem sync_4 : syncAt (1, 13) = true := by decide +kernel
theorem sync_5 : syncAt (6, 13) = true := by decide +kernel
theorem sync_6 : syncAt (11, 13) = true := by decide +kernel
theorem sync_7 : syncAt (13, 4) = true := by decide +kernel
theorem sync_8 : syncAt (14, 4) = true := by decide +kernel
theorem sync_9 : syncAt (14, 8) = true := by decide +kernel
theorem sync_10 : syncAt (14, 9) = true := by decide +kernel
theorem sync_11 : syncAt (15, 4) = true := by decide +kernel
theorem sync_12 : syncAt (15, 8) = true := by decide +kernel
theorem sync_13 : syncAt (15, 9) = true := by decide +kernel
theorem sync_14 : syncAt (4, 14) = true := by decide +kernel
theorem sync_15 : syncAt (8, 14) = true := by decide +kernel
theorem sync_16 : syncAt (9, 14) = true := by decide +kernel
theorem sync_17 : syncAt (4, 15) = true := by decide +kernel
theorem sync_18 : syncAt (8, 15) = true := by decide +kernel
theorem sync_19 : syncAt (9, 15) = true := by decide +kernel

/-- A window of ninety letters determines its place in the block. -/
theorem check_sync : pairs.all syncAt = true := by
  simp only [pairs, List.all_cons, List.all_nil, sync_0, sync_1, sync_2, sync_3, sync_4, sync_5, sync_6, sync_7, sync_8, sync_9, sync_10, sync_11, sync_12, sync_13, sync_14, sync_15, sync_16, sync_17, sync_18, sync_19, Bool.and_true]

/-- The first 206 letters determine the block. -/
theorem check_prefix : (pairs.all fun a => pairs.all fun b =>
    Nat.beq a.1 b.1 || !Nat.beq (bk a.1 % 2 ^ 206) (bk b.1 % 2 ^ 206)) = true := by decide +kernel

theorem check_size : (pairs.all fun a => Nat.ble (bk a.1 + 1) (2 ^ 210) && Nat.ble (bk a.2 + 1) (2 ^ 210)) = true := by
  decide +kernel


end Imitations.Internal
