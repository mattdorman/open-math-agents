import NormalizedInsertionSource

/-! # Geometric source rows for two forbidden regions near the ten-observer wall

Each capsule assumes the new observer lies below the chord and fixes
the agreed signs at one flank. A radial row applies the Grassmann–Plücker
identity and a cyclic row describes six stationary points and the
new observer. Both capsules use exclusively stationary points.
-/
namespace E107TenObserverGate
open E107NormalizedInsertion

abbrev Label := Fin 30

def substitute (gate : Label) (side : Bool) : Substitution 30
  | ((i,j,k),s) =>
    if i=0 ∧ j=1 ∧ k=29 then .known (!s)
    else if (i=0 ∨ i=1) ∧ j=gate ∧ k=29 then .known (s==side)
    else .literal ((i,j,k),s)

namespace Left
abbrev sub := substitute 2 false
set_option maxHeartbeats 0
set_option maxRecDepth 70000
set_option Elab.async false
load_normalized_wedge_data "tenth_flank_2.json" fixed 29 of 30
check_normalized_wedge "tenth_flank_2.json" fixed 29 of 30 using sub
#print axioms sources
end Left

namespace Right
abbrev sub := substitute 4 true
set_option maxHeartbeats 0
set_option maxRecDepth 70000
set_option Elab.async false
load_normalized_wedge_data "tenth_flank_4.json" fixed 29 of 30
check_normalized_wedge "tenth_flank_4.json" fixed 29 of 30 using sub
#print axioms sources
end Right
end E107TenObserverGate
