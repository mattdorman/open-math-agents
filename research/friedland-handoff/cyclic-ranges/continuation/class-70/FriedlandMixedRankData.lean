import FriedlandPackedDefs
import MixedCapData

/-! Packed left inverses for the mixed-cap binary test. -/

namespace FriedlandMixedRankData
open FriedlandPackedRows
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def spread240_240 (mask : ℕ) : ℕ :=
  let w := mask
  let w := (w ||| (w <<< 30592)) &&& (geom 30720 2 * (2^128-1))
  let w := (w ||| (w <<< 15296)) &&& (geom 15360 4 * (2^64-1))
  let w := (w ||| (w <<< 7648)) &&& (geom 7680 8 * (2^32-1))
  let w := (w ||| (w <<< 3824)) &&& (geom 3840 15 * (2^16-1))
  let w := (w ||| (w <<< 1912)) &&& (geom 1920 30 * (2^8-1))
  let w := (w ||| (w <<< 956)) &&& (geom 960 60 * (2^4-1))
  let w := (w ||| (w <<< 478)) &&& (geom 480 120 * (2^2-1))
  let w := (w ||| (w <<< 239)) &&& (geom 240 240 * (2^1-1))
  w &&& geom 240 240

theorem mask240 (x : ℕ) : (spread240_240 x &&& geom 240 240) = spread240_240 x := by
  unfold spread240_240
  rw [Nat.and_assoc, Nat.and_self]

def spread746_746 (mask : ℕ) : ℕ :=
  let w := mask
  let w := (w ||| (w <<< 381440)) &&& (geom 381952 2 * (2^512-1))
  let w := (w ||| (w <<< 190720)) &&& (geom 190976 3 * (2^256-1))
  let w := (w ||| (w <<< 95360)) &&& (geom 95488 6 * (2^128-1))
  let w := (w ||| (w <<< 47680)) &&& (geom 47744 12 * (2^64-1))
  let w := (w ||| (w <<< 23840)) &&& (geom 23872 24 * (2^32-1))
  let w := (w ||| (w <<< 11920)) &&& (geom 11936 47 * (2^16-1))
  let w := (w ||| (w <<< 5960)) &&& (geom 5968 94 * (2^8-1))
  let w := (w ||| (w <<< 2980)) &&& (geom 2984 187 * (2^4-1))
  let w := (w ||| (w <<< 1490)) &&& (geom 1492 373 * (2^2-1))
  let w := (w ||| (w <<< 745)) &&& (geom 746 746 * (2^1-1))
  w &&& geom 746 746

theorem mask746 (x : ℕ) : (spread746_746 x &&& geom 746 746) = spread746_746 x := by
  unfold spread746_746
  rw [Nat.and_assoc, Nat.and_self]

def Certificate (s n m : ℕ) (rows : ℕ → ℕ) : Prop :=
  (∀ k : Fin m, rows k.val < 2^s) ∧ ∃ f : ℕ → ℕ,
    (∀ k : Fin m, f k.val &&& geom s n = f k.val) ∧
    acc rows f m = geom (s+1) n

end FriedlandMixedRankData
