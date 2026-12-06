import NormalizedInsertionCertificate

/-! # Kernel reduction of cyclic source rows

List the 35 triples once. This avoids retesting all 343 triples of a
seven-label cyclic ordering separately for each use of every source.
-/
namespace E107NormalizedInsertion
open E107JointInsertion (Literal Triple Rule Seven)

private def cyclicIndices : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),
    (0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),
    (0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),
    (1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),
    (2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]

private def fastRequests {N : ℕ} (r : Rule N) : List (Literal N) :=
  match r with
  | .cyclic s => cyclicIndices.map fun t =>
      ((E107JointInsertion.vertex s t.1,E107JointInsertion.vertex s t.2.1,E107JointInsertion.vertex s t.2.2),true)
  | _ => E107JointInsertion.requests r

private theorem fastRequests_eq {N : ℕ} (r : Rule N) : fastRequests r = E107JointInsertion.requests r := by
  cases r <;> rfl

private def shape {N : ℕ} (base : ℕ) : Rule N → Bool
  | .radial _ _ _ _ _ mask =>
    let product i j := mask.testBit i == mask.testBit j
    (product 0 1 != product 2 3) && (product 0 1 == product 4 5)
  | .cyclic s => (List.finRange 7).any fun i => decide (base ≤ (E107JointInsertion.vertex s i).val)
  | .halfplane a b z => E107JointInsertion.unknown base (a,b,z)

def fastCheck {N : ℕ} (base : ℕ) (coords : Array (ℤ×ℤ)) (r : Rule N) :=
  let req := fastRequests r
  ((req.all (fun l => decide (l.1.1≠l.1.2.1 ∧ l.1.1≠l.1.2.2 ∧ l.1.2.1≠l.1.2.2)) && shape base r) &&
    E107ManyWedgeCertificate.ranked base r &&
    (req.filter (fun l => !E107JointInsertion.unknown base l.1)).all (E107ManyWedgeCertificate.correct coords))

def fastRow {N : ℕ} (σ : Substitution N) (base : ℕ) (r : Rule N) :=
  let active := (fastRequests r).filter fun l => E107JointInsertion.unknown base l.1
  let transformed := active.map fun l => σ (E107JointInsertion.normalize (l.1,!l.2))
  (transformed.filter (fun a => a != .known false)).eraseDups

theorem fastCheck_eq {N : ℕ} (base : ℕ) (coords : Array (ℤ×ℤ)) (r : Rule N) :
    fastCheck base coords r = E107ManyWedgeCertificate.validInput base coords r := by
  dsimp only [fastCheck,fastRequests_eq]
  cases r <;> rfl

theorem fastRow_eq {N : ℕ} (σ : Substitution N) (base : ℕ) (r : Rule N) :
    fastRow σ base r = reducedRow σ base r := by
  simp only [fastRow,reducedRow,E107JointInsertion.row,fastRequests_eq,List.map_map,Function.comp_def]
#print axioms fastRow_eq
#print axioms fastCheck_eq
end E107NormalizedInsertion
