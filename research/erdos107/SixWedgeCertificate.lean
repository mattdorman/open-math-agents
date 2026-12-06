import SixWedgeRefutation

/-! # Six arbitrary opposite-side insertions

The 25 fixed labels contain the two anchors, the seventeen side points,
five specified old points and the moving label. The remaining six are
numbered in angular order from the first anchor.
-/
namespace E107SixWedgeCertificate

abbrev Label := Fin 31
abbrev base := 25

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false in
interpret_many_wedge "wedge_six_insertions.json" fixed 25 of 31

#print axioms certificate
#print axioms audit
end E107SixWedgeCertificate
