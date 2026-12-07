import SingleCrossingInsertion
import ZeroCrossingData

/-! # Nine independent stationary orientation variables

An unused orientation column through label 19 represents each free stationary
turn. A physical truth assignment therefore supplies its actual determinant
sign at the reassigned column. The mixed comparisons at the anchor grid keep
their original indices.
-/
namespace E107GuardedSeedProjection
open E107JointInsertion (Literal Triple Rule normalize)
open E107NormalizedInsertion (Image Substitution)
open E107ManyWedgeCertificate (Atoms inputTriples atomTable referenceTurn)
open E107ZeroCrossing (Label)

/-- Order of the nine physical guard columns, corresponding to mutation indices 1 through 9. -/
def freeTriples : List (Triple 33) :=
  [(2,3,8),(2,7,8),(2,11,12),(2,17,18),(4,6,12),(6,7,8),(8,9,18),(9,10,11),(10,11,12)]

def freeAt (j : Fin 9) : Triple 33 := (freeTriples[j.val]?).getD (0,0,0)

def free (t : Triple 33) : Bool := freeTriples.contains (normalize (t,true)).1

noncomputable def reference (t : Triple 33) : Bool :=
  decide (0 < referenceTurn E107ZeroCrossingSources.coords t.1 t.2.1 t.2.2)

/-- Sorted fixed-seed turns outside the nine guards use their reference sign.
Other literals retain the ordinary chord and angular-order substitution. -/
noncomputable def projection : Substitution 33
  | ((i,j,k),s) =>
    if i<j ∧ j<k ∧ k.val<19 ∧ free (i,j,k)=false then .known (s == reference (i,j,k))
    else E107SingleCrossingInsertion.constants ((i,j,k),s)

/-- The zero-based orientation variable of the original triple (0,19,20+j). -/
def slot (j : Fin 9) : ℕ := 18+190*j.val

def replacement (t : Triple 33) : Triple 33 :=
  if t.1=0 ∧ t.2.1=19 ∧ 20≤t.2.2.val then (freeTriples[t.2.2.val-20]?).getD t else t

def physicalTable : Atoms 33 := atomTable ((inputTriples 33 20).map replacement)

/-- A cyclic clause must select a genuine old point even when every request
is treated as an orientation variable during source checking. -/
def hasOld : Rule 33 → Bool
  | .radial .. => true
  | .cyclic s => (List.finRange 7).any fun i => decide (20 ≤ (E107JointInsertion.vertex s i).val)
  | .halfplane .. => false

theorem valid_twenty {r : Rule 33} (valid : E107JointInsertion.valid 0 r=true) (old : hasOld r=true) :
    E107JointInsertion.valid 20 r=true := by
  cases r with
  | radial o a b c d s => exact valid
  | cyclic s => exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp valid).1,old⟩
  | halfplane a b z => cases old

/-- Each free turn is interpreted literally for both signs. -/
theorem free_identity : ∀ j : Fin 9, ∀ s : Bool, projection (freeAt j,s)=.literal (freeAt j,s) := by decide +kernel

#print axioms valid_twenty
#print axioms free_identity
end E107GuardedSeedProjection
