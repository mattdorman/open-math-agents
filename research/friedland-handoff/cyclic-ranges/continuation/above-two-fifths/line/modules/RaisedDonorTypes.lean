import FriedlandTwoFifthsPropagation

/-! Integral rectangular certificates for positive-mass source blocks. -/

namespace FriedlandRaisedDonors

/-- Source (i,c,r), target third dimension C and target budget R. The pure cross
has i=24f+u, C-c=24k+v, with a balanced positive-surplus tiling. -/
abbrev CrossFits (i c r C R : ℕ) : Prop :=
  ∃ f u k v : ℕ, 0<u ∧ u≤f ∧ 0<v ∧ v*(f ⌈/⌉ u)≤k ∧
    i=24*f+u ∧ r=215*f+9*u ∧ C-c=24*k+v ∧ R-r=25*k+v

end FriedlandRaisedDonors
