import JointInsertionRules

/-! # Stationary triangles whose orientations may vary in the common certificate -/
namespace E107SeedFamily
open E107JointInsertion (Triple normalize)

/-- Label numbers in the nineteen-point stationary seed. Both anchor orders are fixed. -/
def freeTriples : List (Triple 33) := [(2,7,8),(4,6,12),(8,9,18)]

def omitted (t : Triple 33) : Bool := freeTriples.contains (normalize (t,true)).1

theorem no_anchor_triangle : ∀ i j k : Fin 19,
    (i.val<2 ∨ j.val<2 ∨ k.val<2) →
      omitted (i.castLE (by decide),j.castLE (by decide),k.castLE (by decide)) = false := by
  decide +kernel

#print axioms no_anchor_triangle
end E107SeedFamily
