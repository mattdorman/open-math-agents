import HullChord

/-! # Convex extensions across the diagonal of a hull ear

For consecutive oriented supporting edges a,b and b,c, points on opposite
sides of ac form a convex quadruple with a,c. If a and c individually
extend a polygon that straddles ac, they extend the whole polygon together.
-/

namespace E107EarDiagonal
open Finset E107AdjacentHull E107RepairClique
open scoped Classical

private theorem positive_quad {M : Finset Point} (gp : GP M) {a x y z : Point}
    (am : a∈M) (xm : x∈M) (ym : y∈M) (zm : z∈M)
    (ax : a≠x) (ay : a≠y) (az : a≠z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (value : 0≤four a x y z) : 0<four a x y z :=
  lt_of_le_of_ne value (Ne.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (gp _ am _ xm _ ym ax ay xy) (gp _ am _ xm _ zm ax az xz))
    (gp _ am _ ym _ zm ay az yz)) (gp _ xm _ ym _ zm xy xz yz)))

/-- A segment joining opposite sides of the ear diagonal crosses that
diagonal in its relative interior. In particular the four endpoints are convex. -/
theorem opposite_quad {M : Finset Point} {a b c x y : Point}
    (ac : a≠c) (ab : Edge M a b) (bc : Edge M b c) (xm : x∈M) (ym : y∈M)
    (opposite : area a c x * area a c y<0) : 0<four a c x y := by
  exact E107HullChord.opposite_quad ac ⟨b,Or.inl ab⟩ ⟨b,Or.inr bc⟩ xm ym opposite

/-- The two individual extensions and two points on opposite sides suffice
for the simultaneous extension, for any size of the old polygon. -/
theorem straddling_chord {M P : Finset Point} {a c : Point}
    (gp : GP M) (ps : P⊆M) (ac : a≠c) (sa : E107HullChord.Supported M a) (sc : E107HullChord.Supported M c)
    (freshA : a∉P) (freshC : c∉P)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (low : ∃l∈P,area a c l<0) (high : ∃h∈P,0<area a c h) :
    E107AdjacentHull.Poly (insert a (insert c P)) := by
  have am:=E107HullChord.supported_mem sa
  have cm:=E107HullChord.supported_mem sc
  apply (poly_insert a _).mpr
  refine ⟨oneC,(faces_insert a c _).mpr ⟨((poly_insert a P).mp oneA).2,?_⟩⟩
  intro x hx y hy
  by_cases xy : x=y
  · subst y
    simp [four,area,mul_comm]
  have outside {t} (ht : t∈P) : a≠t ∧ c≠t := ⟨fun e=>freshA (e ▸ ht),fun e=>freshC (e ▸ ht)⟩
  have nonzero {t} (ht : t∈P) := gp _ am _ cm _ (ps ht) ac (outside ht).1 (outside ht).2
  by_cases cross : area a c x*area a c y<0
  · exact (E107HullChord.opposite_quad ac sa sc (ps hx) (ps hy) cross).le
  obtain ⟨z,hz,xz,yz⟩ : ∃z∈P, area a c x*area a c z<0 ∧ area a c y*area a c z<0 := by
    rcases lt_or_gt_of_ne (nonzero hx) with nx|px <;> rcases lt_or_gt_of_ne (nonzero hy) with ny|py
    · obtain ⟨z,hz,pos⟩:=high
      exact ⟨z,hz,mul_neg_of_neg_of_pos nx pos,mul_neg_of_neg_of_pos ny pos⟩
    · exact (cross (mul_neg_of_neg_of_pos nx py)).elim
    · exact (cross (mul_neg_of_pos_of_neg px ny)).elim
    · obtain ⟨z,hz,neg⟩:=low
      exact ⟨z,hz,mul_neg_of_pos_of_neg px neg,mul_neg_of_pos_of_neg py neg⟩
  have diff {s t : Point} (crossing : area a c s*area a c t<0) : s≠t := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt crossing
  have left := E107HullChord.opposite_quad ac sa sc (ps hx) (ps hz) xz
  have right := E107HullChord.opposite_quad ac sa sc (ps hy) (ps hz) yz
  have ua := positive_quad gp am (ps hx) (ps hy) (ps hz) (outside hx).1 (outside hy).1
    (outside hz).1 xy (diff xz) (diff yz) (((poly_insert a P).mp oneA).2 x hx y hy z hz)
  have uc := positive_quad gp cm (ps hx) (ps hy) (ps hz) (outside hx).2 (outside hy).2
    (outside hz).2 xy (diff xz) (diff yz) (((poly_insert c P).mp oneC).2 x hx y hy z hz)
  by_contra! neg
  exact (pentad a c x y z).not_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg left) right) ua) uc)

/-- Specialization to the two hull edges of the registered nontriangular case. -/
theorem straddling_extensions {M P : Finset Point} {a b c : Point}
    (gp : GP M) (ps : P⊆M) (ac : a≠c) (ab : Edge M a b) (bc : Edge M b c)
    (freshA : a∉P) (freshC : c∉P)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (low : ∃l∈P,area a c l<0) (high : ∃h∈P,0<area a c h) :
    E107AdjacentHull.Poly (insert a (insert c P)) := by
  exact straddling_chord gp ps ac ⟨b,Or.inl ab⟩ ⟨b,Or.inr bc⟩ freshA freshC oneA oneC low high

#print axioms opposite_quad
#print axioms straddling_chord
#print axioms straddling_extensions
end E107EarDiagonal
