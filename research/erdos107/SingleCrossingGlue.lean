import SingleCrossingInsertion

/-! # Matching a parsed DIMACS refutation to geometric and crossing rows

The comparison is on complete signed one-based rows. It checks every
literal, polarity, row boundary and position in both source blocks. -/
namespace E107SingleCrossingGlue
open E107SingleCrossingCounter (assumptions bounded)
open E107SingleCrossingInsertion (gridCheck values UniqueCrossing)
open E107ZeroCrossing (Label Ordinary Above Below Witness)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (actual)
open E107ManyWedgeCertificate (Atoms)

def dimacsNumber : Sat.Literal → ℤ
  | .pos i => (i:ℤ)+1
  | .neg i => -((i:ℤ)+1)

def numbers (f : Sat.Fmla) : List (List ℤ) :=
  f.map fun c => (c : List Sat.Literal).map dimacsNumber

private theorem number_injective : Function.Injective dimacsNumber := by
  intro a b eq
  cases a with
  | pos i =>
    cases b with
    | pos j => exact congrArg Sat.Literal.pos (by simp only [dimacsNumber] at eq;omega)
    | neg j => simp only [dimacsNumber] at eq;omega
  | neg i =>
    cases b with
    | pos j => simp only [dimacsNumber] at eq;omega
    | neg j => exact congrArg Sat.Literal.neg (by simp only [dimacsNumber] at eq;omega)

theorem numbers_injective : Function.Injective numbers :=
  number_injective.list_map.list_map

def splitCheck (full geometry : Sat.Fmla) : Bool :=
  decide (numbers full = numbers geometry ++ numbers assumptions)

theorem proof_from_split {full geometry : Sat.Fmla} (matchRows : splitCheck full geometry=true)
    (refutation : full.proof Sat.Clause.nil) : (geometry.and assumptions).proof Sat.Clause.nil := by
  have h : numbers full = numbers geometry ++ numbers assumptions := of_decide_eq_true matchRows
  have eq : full=geometry.and assumptions := numbers_injective (h.trans
    (@List.map_append Sat.Clause (List ℤ) (fun c => (c : List Sat.Literal).map dimacsNumber)
      geometry assumptions).symm)
  exact eq ▸ refutation

/-- The original parsed formula may serve as the refutation once its
prefix and assumption suffix are identified with the checked inputs. -/
theorem acceptance {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matchRows : splitCheck full geometry=true) (grid : gridCheck vars=true)
    (bound : bounded geometry=true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p) (one : UniqueCrossing p)
    (source : ¬Witness p → (values vars (actual p)).satisfies_fmla geometry) : Witness p :=
  E107SingleCrossingInsertion.force_prefix grid bound (proof_from_split matchRows refutation)
    p gp hi lo one source

#print axioms numbers_injective
#print axioms proof_from_split
#print axioms acceptance
end E107SingleCrossingGlue
