import Init

/-! Replicated binary selector lanes for row certificates. -/

namespace FriedlandPackedRows

/-- A mask whose nonzero bits are the starts of the n lanes of width s. -/
def geom (s n : Nat) : Nat := (2^(s*n)-1)/(2^s-1)

/-- Extract lane i from a word with s-bit lanes. -/
def digit (s i w : Nat) : Nat := (w >>> (s*i)) % 2^s

/-- Each product places a binary row into all selected lanes at once. -/
def acc (rows selectors : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => acc rows selectors k ^^^ (selectors k * rows k)

end FriedlandPackedRows
