import SignedSplitCapacity

/-! # Capacities and extremal cuts of a heptagon-free split tree

The finite table covers cup and cap budgets from one through six. The
audit checks every possible pair of child budgets and both mixed signs.
An extremal cut must saturate the capacity in both children.
-/

namespace E107SplitBudget
open E107SignedSplit

structure Cut where
  ul : ℕ
  dl : ℕ
  ur : ℕ
  dr : ℕ
  s : Bool
  t : Bool
  deriving DecidableEq, BEq, Repr

/-- Maximum size at these budgets in the split recurrence. -/
def limit (u d : ℕ) : ℕ :=
  match u with
  | 1 => [0, 1, 1, 1, 1, 1, 1][d]?.getD 0
  | 2 => [0, 1, 2, 3, 4, 5, 6][d]?.getD 0
  | 3 => [0, 1, 3, 6, 10, 15, 16][d]?.getD 0
  | 4 => [0, 1, 4, 10, 20, 25, 26][d]?.getD 0
  | 5 => [0, 1, 5, 15, 25, 30, 31][d]?.getD 0
  | 6 => [0, 1, 6, 16, 26, 31, 32][d]?.getD 0
  | _ => 0

/-- The optimal cuts, indexed by parent budgets. Each listed row is
checked against the full product of the possible child budgets. -/
def optimal : ℕ → ℕ → List Cut
  | 2, 2 => [
      ⟨1, 1, 1, 1, false, false⟩, ⟨1, 1, 1, 1, false, true⟩,
      ⟨1, 1, 1, 1, true, false⟩, ⟨1, 1, 1, 1, true, true⟩,
      ⟨1, 1, 1, 2, false, true⟩, ⟨1, 1, 1, 2, true, true⟩,
      ⟨1, 1, 2, 1, false, false⟩, ⟨1, 1, 2, 1, true, false⟩,
      ⟨1, 2, 1, 1, true, false⟩, ⟨1, 2, 1, 1, true, true⟩,
      ⟨1, 2, 1, 2, true, true⟩, ⟨1, 2, 2, 1, true, false⟩,
      ⟨2, 1, 1, 1, false, false⟩, ⟨2, 1, 1, 1, false, true⟩,
      ⟨2, 1, 1, 2, false, true⟩, ⟨2, 1, 2, 1, false, false⟩]
  | 2, 3 => [
      ⟨1, 1, 2, 2, false, false⟩, ⟨1, 1, 2, 2, true, false⟩,
      ⟨1, 2, 2, 2, true, false⟩, ⟨1, 3, 2, 2, true, false⟩,
      ⟨2, 1, 2, 2, false, false⟩, ⟨2, 2, 1, 1, false, false⟩,
      ⟨2, 2, 1, 1, false, true⟩, ⟨2, 2, 1, 2, false, true⟩,
      ⟨2, 2, 1, 3, false, true⟩, ⟨2, 2, 2, 1, false, false⟩]
  | 2, 4 => [
      ⟨1, 1, 2, 3, false, false⟩, ⟨1, 1, 2, 3, true, false⟩,
      ⟨1, 2, 2, 3, true, false⟩, ⟨1, 3, 2, 3, true, false⟩,
      ⟨1, 4, 2, 3, true, false⟩, ⟨2, 1, 2, 3, false, false⟩,
      ⟨2, 2, 2, 2, false, false⟩, ⟨2, 3, 1, 1, false, false⟩,
      ⟨2, 3, 1, 1, false, true⟩, ⟨2, 3, 1, 2, false, true⟩,
      ⟨2, 3, 1, 3, false, true⟩, ⟨2, 3, 1, 4, false, true⟩,
      ⟨2, 3, 2, 1, false, false⟩]
  | 2, 5 => [
      ⟨1, 1, 2, 4, false, false⟩, ⟨1, 1, 2, 4, true, false⟩,
      ⟨1, 2, 2, 4, true, false⟩, ⟨1, 3, 2, 4, true, false⟩,
      ⟨1, 4, 2, 4, true, false⟩, ⟨1, 5, 2, 4, true, false⟩,
      ⟨2, 1, 2, 4, false, false⟩, ⟨2, 2, 2, 3, false, false⟩,
      ⟨2, 3, 2, 2, false, false⟩, ⟨2, 4, 1, 1, false, false⟩,
      ⟨2, 4, 1, 1, false, true⟩, ⟨2, 4, 1, 2, false, true⟩,
      ⟨2, 4, 1, 3, false, true⟩, ⟨2, 4, 1, 4, false, true⟩,
      ⟨2, 4, 1, 5, false, true⟩, ⟨2, 4, 2, 1, false, false⟩]
  | 2, 6 => [
      ⟨1, 1, 2, 5, false, false⟩, ⟨1, 1, 2, 5, true, false⟩,
      ⟨1, 2, 2, 5, true, false⟩, ⟨1, 3, 2, 5, true, false⟩,
      ⟨1, 4, 2, 5, true, false⟩, ⟨1, 5, 2, 5, true, false⟩,
      ⟨1, 6, 2, 5, true, false⟩, ⟨2, 1, 2, 5, false, false⟩,
      ⟨2, 2, 2, 4, false, false⟩, ⟨2, 3, 2, 3, false, false⟩,
      ⟨2, 4, 2, 2, false, false⟩, ⟨2, 5, 1, 1, false, false⟩,
      ⟨2, 5, 1, 1, false, true⟩, ⟨2, 5, 1, 2, false, true⟩,
      ⟨2, 5, 1, 3, false, true⟩, ⟨2, 5, 1, 4, false, true⟩,
      ⟨2, 5, 1, 5, false, true⟩, ⟨2, 5, 1, 6, false, true⟩,
      ⟨2, 5, 2, 1, false, false⟩]
  | 3, 2 => [
      ⟨1, 1, 2, 2, false, true⟩, ⟨1, 1, 2, 2, true, true⟩,
      ⟨1, 2, 2, 2, true, true⟩, ⟨2, 1, 2, 2, false, true⟩,
      ⟨2, 2, 1, 1, true, false⟩, ⟨2, 2, 1, 1, true, true⟩,
      ⟨2, 2, 1, 2, true, true⟩, ⟨2, 2, 2, 1, true, false⟩,
      ⟨2, 2, 3, 1, true, false⟩, ⟨3, 1, 2, 2, false, true⟩]
  | 3, 3 => [
      ⟨2, 3, 3, 2, true, false⟩, ⟨3, 2, 2, 3, false, true⟩]
  | 3, 4 => [
      ⟨2, 4, 3, 3, true, false⟩, ⟨3, 3, 2, 4, false, true⟩]
  | 3, 5 => [
      ⟨2, 5, 3, 4, true, false⟩, ⟨3, 4, 2, 5, false, true⟩]
  | 3, 6 => [
      ⟨1, 1, 3, 5, false, false⟩, ⟨1, 1, 3, 5, true, false⟩,
      ⟨1, 2, 3, 5, true, false⟩, ⟨1, 3, 3, 5, true, false⟩,
      ⟨1, 4, 3, 5, true, false⟩, ⟨1, 5, 3, 5, true, false⟩,
      ⟨1, 6, 3, 5, true, false⟩, ⟨2, 1, 3, 5, false, false⟩,
      ⟨2, 6, 3, 4, true, false⟩, ⟨3, 1, 3, 5, false, false⟩,
      ⟨3, 4, 2, 6, false, true⟩, ⟨3, 5, 1, 1, false, false⟩,
      ⟨3, 5, 1, 1, false, true⟩, ⟨3, 5, 1, 2, false, true⟩,
      ⟨3, 5, 1, 3, false, true⟩, ⟨3, 5, 1, 4, false, true⟩,
      ⟨3, 5, 1, 5, false, true⟩, ⟨3, 5, 1, 6, false, true⟩,
      ⟨3, 5, 2, 1, false, false⟩, ⟨3, 5, 3, 1, false, false⟩]
  | 4, 2 => [
      ⟨1, 1, 3, 2, false, true⟩, ⟨1, 1, 3, 2, true, true⟩,
      ⟨1, 2, 3, 2, true, true⟩, ⟨2, 1, 3, 2, false, true⟩,
      ⟨2, 2, 2, 2, true, true⟩, ⟨3, 1, 3, 2, false, true⟩,
      ⟨3, 2, 1, 1, true, false⟩, ⟨3, 2, 1, 1, true, true⟩,
      ⟨3, 2, 1, 2, true, true⟩, ⟨3, 2, 2, 1, true, false⟩,
      ⟨3, 2, 3, 1, true, false⟩, ⟨3, 2, 4, 1, true, false⟩,
      ⟨4, 1, 3, 2, false, true⟩]
  | 4, 3 => [
      ⟨3, 3, 4, 2, true, false⟩, ⟨4, 2, 3, 3, false, true⟩]
  | 4, 4 => [
      ⟨3, 4, 4, 3, true, false⟩, ⟨4, 3, 3, 4, false, true⟩]
  | 4, 5 => [
      ⟨2, 5, 4, 4, true, false⟩, ⟨3, 5, 4, 3, true, false⟩,
      ⟨4, 3, 3, 5, false, true⟩, ⟨4, 4, 2, 5, false, true⟩]
  | 4, 6 => [
      ⟨1, 1, 4, 5, false, false⟩, ⟨1, 1, 4, 5, true, false⟩,
      ⟨1, 2, 4, 5, true, false⟩, ⟨1, 3, 4, 5, true, false⟩,
      ⟨1, 4, 4, 5, true, false⟩, ⟨1, 5, 4, 5, true, false⟩,
      ⟨1, 6, 4, 5, true, false⟩, ⟨2, 1, 4, 5, false, false⟩,
      ⟨2, 6, 4, 4, true, false⟩, ⟨3, 1, 4, 5, false, false⟩,
      ⟨3, 6, 4, 3, true, false⟩, ⟨4, 1, 4, 5, false, false⟩,
      ⟨4, 3, 3, 6, false, true⟩, ⟨4, 4, 2, 6, false, true⟩,
      ⟨4, 5, 1, 1, false, false⟩, ⟨4, 5, 1, 1, false, true⟩,
      ⟨4, 5, 1, 2, false, true⟩, ⟨4, 5, 1, 3, false, true⟩,
      ⟨4, 5, 1, 4, false, true⟩, ⟨4, 5, 1, 5, false, true⟩,
      ⟨4, 5, 1, 6, false, true⟩, ⟨4, 5, 2, 1, false, false⟩,
      ⟨4, 5, 3, 1, false, false⟩, ⟨4, 5, 4, 1, false, false⟩]
  | 5, 2 => [
      ⟨1, 1, 4, 2, false, true⟩, ⟨1, 1, 4, 2, true, true⟩,
      ⟨1, 2, 4, 2, true, true⟩, ⟨2, 1, 4, 2, false, true⟩,
      ⟨2, 2, 3, 2, true, true⟩, ⟨3, 1, 4, 2, false, true⟩,
      ⟨3, 2, 2, 2, true, true⟩, ⟨4, 1, 4, 2, false, true⟩,
      ⟨4, 2, 1, 1, true, false⟩, ⟨4, 2, 1, 1, true, true⟩,
      ⟨4, 2, 1, 2, true, true⟩, ⟨4, 2, 2, 1, true, false⟩,
      ⟨4, 2, 3, 1, true, false⟩, ⟨4, 2, 4, 1, true, false⟩,
      ⟨4, 2, 5, 1, true, false⟩, ⟨5, 1, 4, 2, false, true⟩]
  | 5, 3 => [
      ⟨4, 3, 5, 2, true, false⟩, ⟨5, 2, 4, 3, false, true⟩]
  | 5, 4 => [
      ⟨3, 4, 5, 3, true, false⟩, ⟨4, 4, 5, 2, true, false⟩,
      ⟨5, 2, 4, 4, false, true⟩, ⟨5, 3, 3, 4, false, true⟩]
  | 5, 5 => [
      ⟨2, 5, 5, 4, true, false⟩, ⟨3, 5, 5, 3, true, false⟩,
      ⟨4, 5, 5, 2, true, false⟩, ⟨5, 2, 4, 5, false, true⟩,
      ⟨5, 3, 3, 5, false, true⟩, ⟨5, 4, 2, 5, false, true⟩]
  | 5, 6 => [
      ⟨1, 1, 5, 5, false, false⟩, ⟨1, 1, 5, 5, true, false⟩,
      ⟨1, 2, 5, 5, true, false⟩, ⟨1, 3, 5, 5, true, false⟩,
      ⟨1, 4, 5, 5, true, false⟩, ⟨1, 5, 5, 5, true, false⟩,
      ⟨1, 6, 5, 5, true, false⟩, ⟨2, 1, 5, 5, false, false⟩,
      ⟨2, 6, 5, 4, true, false⟩, ⟨3, 1, 5, 5, false, false⟩,
      ⟨3, 6, 5, 3, true, false⟩, ⟨4, 1, 5, 5, false, false⟩,
      ⟨4, 6, 5, 2, true, false⟩, ⟨5, 1, 5, 5, false, false⟩,
      ⟨5, 2, 4, 6, false, true⟩, ⟨5, 3, 3, 6, false, true⟩,
      ⟨5, 4, 2, 6, false, true⟩, ⟨5, 5, 1, 1, false, false⟩,
      ⟨5, 5, 1, 1, false, true⟩, ⟨5, 5, 1, 2, false, true⟩,
      ⟨5, 5, 1, 3, false, true⟩, ⟨5, 5, 1, 4, false, true⟩,
      ⟨5, 5, 1, 5, false, true⟩, ⟨5, 5, 1, 6, false, true⟩,
      ⟨5, 5, 2, 1, false, false⟩, ⟨5, 5, 3, 1, false, false⟩,
      ⟨5, 5, 4, 1, false, false⟩, ⟨5, 5, 5, 1, false, false⟩]
  | 6, 2 => [
      ⟨1, 1, 5, 2, false, true⟩, ⟨1, 1, 5, 2, true, true⟩,
      ⟨1, 2, 5, 2, true, true⟩, ⟨2, 1, 5, 2, false, true⟩,
      ⟨2, 2, 4, 2, true, true⟩, ⟨3, 1, 5, 2, false, true⟩,
      ⟨3, 2, 3, 2, true, true⟩, ⟨4, 1, 5, 2, false, true⟩,
      ⟨4, 2, 2, 2, true, true⟩, ⟨5, 1, 5, 2, false, true⟩,
      ⟨5, 2, 1, 1, true, false⟩, ⟨5, 2, 1, 1, true, true⟩,
      ⟨5, 2, 1, 2, true, true⟩, ⟨5, 2, 2, 1, true, false⟩,
      ⟨5, 2, 3, 1, true, false⟩, ⟨5, 2, 4, 1, true, false⟩,
      ⟨5, 2, 5, 1, true, false⟩, ⟨5, 2, 6, 1, true, false⟩,
      ⟨6, 1, 5, 2, false, true⟩]
  | 6, 3 => [
      ⟨1, 1, 5, 3, false, true⟩, ⟨1, 1, 5, 3, true, true⟩,
      ⟨1, 2, 5, 3, true, true⟩, ⟨1, 3, 5, 3, true, true⟩,
      ⟨2, 1, 5, 3, false, true⟩, ⟨3, 1, 5, 3, false, true⟩,
      ⟨4, 1, 5, 3, false, true⟩, ⟨4, 3, 6, 2, true, false⟩,
      ⟨5, 1, 5, 3, false, true⟩, ⟨5, 3, 1, 1, true, false⟩,
      ⟨5, 3, 1, 1, true, true⟩, ⟨5, 3, 1, 2, true, true⟩,
      ⟨5, 3, 1, 3, true, true⟩, ⟨5, 3, 2, 1, true, false⟩,
      ⟨5, 3, 3, 1, true, false⟩, ⟨5, 3, 4, 1, true, false⟩,
      ⟨5, 3, 5, 1, true, false⟩, ⟨5, 3, 6, 1, true, false⟩,
      ⟨6, 1, 5, 3, false, true⟩, ⟨6, 2, 4, 3, false, true⟩]
  | 6, 4 => [
      ⟨1, 1, 5, 4, false, true⟩, ⟨1, 1, 5, 4, true, true⟩,
      ⟨1, 2, 5, 4, true, true⟩, ⟨1, 3, 5, 4, true, true⟩,
      ⟨1, 4, 5, 4, true, true⟩, ⟨2, 1, 5, 4, false, true⟩,
      ⟨3, 1, 5, 4, false, true⟩, ⟨3, 4, 6, 3, true, false⟩,
      ⟨4, 1, 5, 4, false, true⟩, ⟨4, 4, 6, 2, true, false⟩,
      ⟨5, 1, 5, 4, false, true⟩, ⟨5, 4, 1, 1, true, false⟩,
      ⟨5, 4, 1, 1, true, true⟩, ⟨5, 4, 1, 2, true, true⟩,
      ⟨5, 4, 1, 3, true, true⟩, ⟨5, 4, 1, 4, true, true⟩,
      ⟨5, 4, 2, 1, true, false⟩, ⟨5, 4, 3, 1, true, false⟩,
      ⟨5, 4, 4, 1, true, false⟩, ⟨5, 4, 5, 1, true, false⟩,
      ⟨5, 4, 6, 1, true, false⟩, ⟨6, 1, 5, 4, false, true⟩,
      ⟨6, 2, 4, 4, false, true⟩, ⟨6, 3, 3, 4, false, true⟩]
  | 6, 5 => [
      ⟨1, 1, 5, 5, false, true⟩, ⟨1, 1, 5, 5, true, true⟩,
      ⟨1, 2, 5, 5, true, true⟩, ⟨1, 3, 5, 5, true, true⟩,
      ⟨1, 4, 5, 5, true, true⟩, ⟨1, 5, 5, 5, true, true⟩,
      ⟨2, 1, 5, 5, false, true⟩, ⟨2, 5, 6, 4, true, false⟩,
      ⟨3, 1, 5, 5, false, true⟩, ⟨3, 5, 6, 3, true, false⟩,
      ⟨4, 1, 5, 5, false, true⟩, ⟨4, 5, 6, 2, true, false⟩,
      ⟨5, 1, 5, 5, false, true⟩, ⟨5, 5, 1, 1, true, false⟩,
      ⟨5, 5, 1, 1, true, true⟩, ⟨5, 5, 1, 2, true, true⟩,
      ⟨5, 5, 1, 3, true, true⟩, ⟨5, 5, 1, 4, true, true⟩,
      ⟨5, 5, 1, 5, true, true⟩, ⟨5, 5, 2, 1, true, false⟩,
      ⟨5, 5, 3, 1, true, false⟩, ⟨5, 5, 4, 1, true, false⟩,
      ⟨5, 5, 5, 1, true, false⟩, ⟨5, 5, 6, 1, true, false⟩,
      ⟨6, 1, 5, 5, false, true⟩, ⟨6, 2, 4, 5, false, true⟩,
      ⟨6, 3, 3, 5, false, true⟩, ⟨6, 4, 2, 5, false, true⟩]
  | 6, 6 => [
      ⟨1, 1, 5, 6, false, true⟩, ⟨1, 1, 5, 6, true, true⟩,
      ⟨1, 1, 6, 5, false, false⟩, ⟨1, 1, 6, 5, true, false⟩,
      ⟨1, 2, 5, 6, true, true⟩, ⟨1, 2, 6, 5, true, false⟩,
      ⟨1, 3, 5, 6, true, true⟩, ⟨1, 3, 6, 5, true, false⟩,
      ⟨1, 4, 5, 6, true, true⟩, ⟨1, 4, 6, 5, true, false⟩,
      ⟨1, 5, 5, 6, true, true⟩, ⟨1, 5, 6, 5, true, false⟩,
      ⟨1, 6, 5, 6, true, true⟩, ⟨1, 6, 6, 5, true, false⟩,
      ⟨2, 1, 5, 6, false, true⟩, ⟨2, 1, 6, 5, false, false⟩,
      ⟨2, 6, 4, 6, true, true⟩, ⟨2, 6, 6, 4, true, false⟩,
      ⟨3, 1, 5, 6, false, true⟩, ⟨3, 1, 6, 5, false, false⟩,
      ⟨3, 6, 3, 6, true, true⟩, ⟨3, 6, 6, 3, true, false⟩,
      ⟨4, 1, 5, 6, false, true⟩, ⟨4, 1, 6, 5, false, false⟩,
      ⟨4, 6, 2, 6, true, true⟩, ⟨4, 6, 6, 2, true, false⟩,
      ⟨5, 1, 5, 6, false, true⟩, ⟨5, 1, 6, 5, false, false⟩,
      ⟨5, 6, 1, 1, true, false⟩, ⟨5, 6, 1, 1, true, true⟩,
      ⟨5, 6, 1, 2, true, true⟩, ⟨5, 6, 1, 3, true, true⟩,
      ⟨5, 6, 1, 4, true, true⟩, ⟨5, 6, 1, 5, true, true⟩,
      ⟨5, 6, 1, 6, true, true⟩, ⟨5, 6, 2, 1, true, false⟩,
      ⟨5, 6, 3, 1, true, false⟩, ⟨5, 6, 4, 1, true, false⟩,
      ⟨5, 6, 5, 1, true, false⟩, ⟨5, 6, 6, 1, true, false⟩,
      ⟨6, 1, 5, 6, false, true⟩, ⟨6, 1, 6, 5, false, false⟩,
      ⟨6, 2, 4, 6, false, true⟩, ⟨6, 2, 6, 4, false, false⟩,
      ⟨6, 3, 3, 6, false, true⟩, ⟨6, 3, 6, 3, false, false⟩,
      ⟨6, 4, 2, 6, false, true⟩, ⟨6, 4, 6, 2, false, false⟩,
      ⟨6, 5, 1, 1, false, false⟩, ⟨6, 5, 1, 1, false, true⟩,
      ⟨6, 5, 1, 2, false, true⟩, ⟨6, 5, 1, 3, false, true⟩,
      ⟨6, 5, 1, 4, false, true⟩, ⟨6, 5, 1, 5, false, true⟩,
      ⟨6, 5, 1, 6, false, true⟩, ⟨6, 5, 2, 1, false, false⟩,
      ⟨6, 5, 3, 1, false, false⟩, ⟨6, 5, 4, 1, false, false⟩,
      ⟨6, 5, 5, 1, false, false⟩, ⟨6, 5, 6, 1, false, false⟩]
  | _, _ => []

private def levels (n : ℕ) := (List.range n).map Nat.succ

private def candidates (u d : ℕ) : List Cut :=
  (levels u).flatMap fun ul => (levels d).flatMap fun dl =>
    (levels u).flatMap fun ur => (levels d).flatMap fun dr =>
      [false,true].flatMap fun s => [false,true].map fun t => ⟨ul,dl,ur,dr,s,t⟩

private def Fits (u d : ℕ) (c : Cut) : Prop :=
  (if c.s then c.ul else 1) + (if c.t then c.ur else 1) ≤ u ∧
  (if c.s then 1 else c.dl) + (if c.t then 1 else c.dr) ≤ d ∧
  (if c.s then c.ul else c.dl) + (if c.t then c.ur else c.dr) ≤ 6

private instance (u d : ℕ) (c : Cut) : Decidable (Fits u d c) := by unfold Fits; infer_instance

private def weight (c : Cut) := limit c.ul c.dl + limit c.ur c.dr

/-- Independent enumeration over positive child budgets through the parent
limits. The mixed polygon budget is always six. -/
private def audit (u d : ℕ) : Bool :=
  let cuts := (candidates u d).filter fun c => decide (Fits u d c)
  cuts.all (fun c => decide (weight c ≤ limit u d)) &&
    decide (cuts.filter (fun c => decide (weight c = limit u d)) = optimal u d)

private def rowAudit (u : ℕ) := (levels 6).all (audit u)

private theorem audited : (levels 6).all rowAudit = true := by decide +kernel

private theorem level_mem {x n : ℕ} (h : 0 < x) (hn : x ≤ n) : x ∈ levels n := by
  cases x with
  | zero => omega
  | succ k => exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩

private theorem audit_of_range {u d : ℕ} (pu : 0<u) (du : u≤6) (pd : 0<d) (dd : d≤6) :
    audit u d = true :=
  List.all_eq_true.mp (List.all_eq_true.mp audited _ (level_mem pu du)) _ (level_mem pd dd)

private theorem cap_positive {u d : ℕ} (pu : 0<u) (du : u≤6) (pd : 0<d) (dd : d≤6) :
    0 < limit u d := by
  have ok : (levels 6).all (fun a => (levels 6).all (fun b => decide (0 < limit a b))) = true := by decide +kernel
  exact of_decide_eq_true <| List.all_eq_true.mp (List.all_eq_true.mp ok _ (level_mem pu du)) _ (level_mem pd dd)

private theorem in_candidates {u d : ℕ} (c : Cut)
    (plu : 0<c.ul) (q1 : c.ul≤u) (pld : 0<c.dl) (q2 : c.dl≤d)
    (pru : 0<c.ur) (q3 : c.ur≤u) (prd : 0<c.dr) (q4 : c.dr≤d) :
    c ∈ candidates u d := by
  have bits (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  simp only [candidates,List.mem_flatMap,List.mem_map]
  exact ⟨c.ul,level_mem plu q1,c.dl,level_mem pld q2,c.ur,level_mem pru q3,c.dr,level_mem prd q4,
    c.s,bits c.s,c.t,bits c.t,rfl⟩

private theorem cut_input {u d : ℕ} {s t : Bool} {L R : Tree}
    (up : (Tree.cut s t L R).capacities.up ≤ u) (down : (Tree.cut s t L R).capacities.down ≤ d)
    (poly : (Tree.cut s t L R).capacities.poly ≤ 6) :
    let c := Cut.mk L.capacities.up L.capacities.down R.capacities.up R.capacities.down s t
    c ∈ candidates u d ∧ Fits u d c ∧ L.capacities.poly≤6 ∧ R.capacities.poly≤6 := by
  have hu : max (max L.capacities.up R.capacities.up) _ ≤ u := up
  obtain ⟨⟨ul,ur⟩,mixu⟩ := (max_le_iff.mp hu).imp_left max_le_iff.mp
  have hd : max (max L.capacities.down R.capacities.down) _ ≤ d := down
  obtain ⟨⟨dl,dr⟩,mixd⟩ := (max_le_iff.mp hd).imp_left max_le_iff.mp
  obtain ⟨lp,rp,mix⟩ := cut_budgets poly
  exact ⟨in_candidates _ L.capacities_pos.1 ul L.capacities_pos.2.1 dl R.capacities_pos.1 ur
    R.capacities_pos.2.1 dr, ⟨mixu,mixd,mix⟩,lp,rp⟩

private theorem in_checked_row {u d : ℕ} {c : Cut} (aud : audit u d = true)
    (mem : c ∈ candidates u d) (fit : Fits u d c) :
    weight c ≤ limit u d ∧ (weight c = limit u d → c ∈ optimal u d) := by
  obtain ⟨all,table⟩ := Bool.and_eq_true_iff.mp aud
  have hm : c ∈ (candidates u d).filter (fun k => decide (Fits u d k)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true fit⟩
  exact ⟨of_decide_eq_true (List.all_eq_true.mp all _ hm), fun eq => (of_decide_eq_true table) ▸
    List.mem_filter.mpr ⟨hm,decide_eq_true eq⟩⟩

/-- A tree with no attained heptagon fits the tabulated size at any
admissible cup and cap budgets. -/
theorem size_le_limit (T : Tree) {u d : ℕ} (hu : u≤6) (hd : d≤6)
    (up : T.capacities.up≤u) (down : T.capacities.down≤d) (poly : T.capacities.poly≤6) :
    T.size ≤ limit u d := by
  induction T generalizing u d with
  | leaf =>
    exact cap_positive (lt_of_lt_of_le Tree.leaf.capacities_pos.1 up) hu
      (lt_of_lt_of_le Tree.leaf.capacities_pos.2.1 down) hd
  | cut s t L R ihL ihR =>
    obtain ⟨mem,fit,lp,rp⟩ := cut_input up down poly
    have lhs := ihL (L.chains_le_poly.1.trans lp) (L.chains_le_poly.2.trans lp) le_rfl le_rfl lp
    have rhs := ihR (R.chains_le_poly.1.trans rp) (R.chains_le_poly.2.trans rp) le_rfl le_rfl rp
    have pos := (Tree.cut s t L R).capacities_pos
    exact (Nat.add_le_add lhs rhs).trans (in_checked_row
      (audit_of_range (pos.1.trans_le up) hu (pos.2.1.trans_le down) hd) mem fit).1

/-- Equality forces the actual child capacities to give a listed cut,
with equality in each child size bound. -/
theorem optimal_cut {s t : Bool} {L R : Tree} {u d : ℕ} (hu : u≤6) (hd : d≤6)
    (up : (Tree.cut s t L R).capacities.up≤u) (down : (Tree.cut s t L R).capacities.down≤d)
    (poly : (Tree.cut s t L R).capacities.poly≤6) (full : (Tree.cut s t L R).size = limit u d) :
    Cut.mk L.capacities.up L.capacities.down R.capacities.up R.capacities.down s t ∈ optimal u d ∧
    L.size = limit L.capacities.up L.capacities.down ∧ R.size = limit R.capacities.up R.capacities.down := by
  obtain ⟨mem,fit,lp,rp⟩ := cut_input up down poly
  have lhs := size_le_limit L (L.chains_le_poly.1.trans lp) (L.chains_le_poly.2.trans lp) le_rfl le_rfl lp
  have rhs := size_le_limit R (R.chains_le_poly.1.trans rp) (R.chains_le_poly.2.trans rp) le_rfl le_rfl rp
  have pos := (Tree.cut s t L R).capacities_pos
  obtain ⟨le,row⟩ := in_checked_row (audit_of_range (pos.1.trans_le up) hu (pos.2.1.trans_le down) hd) mem fit
  change limit L.capacities.up L.capacities.down + limit R.capacities.up R.capacities.down ≤ limit u d at le
  change L.size + R.size = limit u d at full
  refine ⟨row (by change limit L.capacities.up L.capacities.down + limit R.capacities.up R.capacities.down = limit u d; omega),?_,?_⟩ <;> omega

#print axioms size_le_limit
#print axioms optimal_cut
end E107SplitBudget
