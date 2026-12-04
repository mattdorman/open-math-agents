import AcrossEdge
import NestedLines

/-! # Which polygons can disappear at a simple collinearity?

Near an isolated crossing where b lies between a and c, the directed lines
ab, ac and bc put every other point on the same side. Among polygons
containing all three labels, deleting b leaves a polygon with edge ac.
The side on which its remaining vertices lie is determined by the turn abc.
-/

namespace E107WallEdge
open Finset E107AdjacentHull
open scoped Classical

/-- Both secants adjacent to b agree in sign with the long chord at each y. -/
def AgreesAlong (a b c : Point) (Y : Finset Point) : Prop :=
  ∀y∈Y, 0<area a c y*area a b y ∧ 0<area a c y*area b c y

private theorem same_side {d u v : ℚ} (one : 0<d*u) (two : 0<d*v) : 0<u*v := by
  rcases mul_pos_iff.mp one with ⟨p,q⟩|⟨p,q⟩
  · exact mul_pos q (((mul_pos_iff.mp two).resolve_right (fun h=>p.not_gt h.1)).2)
  · exact mul_pos_of_neg_of_neg q (((mul_pos_iff.mp two).resolve_left (fun h=>p.not_gt h.1)).2)

/-- This equivalence works at every size. A positive turn at b selects the
left side of ac, and a negative turn selects the right side. -/
theorem through_middle_iff {M Y : Finset Point} {a b c : Point}
    (gp : GP M) (ys : Y⊆M) (am : a∈M) (bm : b∈M) (cm : c∈M)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ay : a∉Y) (by' : b∉Y) (cy : c∉Y)
    (agree : AgreesAlong a b c Y) :
    E107AdjacentHull.Poly (insert b (insert a (insert c Y))) ↔
      E107AdjacentHull.Poly (insert a (insert c Y)) ∧ ∀y∈Y,0<area a b c*area a c y := by
  have compare (y : Point) (hy:y∈Y) :
      0<four a c b y ↔ 0<area a b c*area a c y := by
    obtain ⟨left,right⟩:=agree y hy
    have scale:=same_side left right
    rw [quad_swap23 a b c y,show four a b c y=(area a b c*area a c y)*(area a b y*area b c y)
      by unfold four;ring]
    exact mul_pos_iff_of_pos_right scale
  constructor
  · intro all
    refine ⟨((poly_insert b _).mp all).1,?_⟩
    intro y hy
    have fresh {u : Point} (outside : u∉Y) : u≠y := fun eq=>outside (eq ▸ hy)
    have test:=all a (by simp) c (by simp) b (by simp) y (by simp [hy])
    exact (compare y hy).mp (E107RepairClique.quad_pos_of_gp gp am cm bm (ys hy) ac ab
      (fresh ay) bc.symm (fresh cy) (fresh by') test)
  · rintro ⟨base,side⟩
    refine E107AcrossEdge.extend_across_edge gp am cm bm ys ac ab.symm bc ay cy by' base ?_
      (fun y hy=>((compare y hy).mpr (side y hy)).le)
    intro y hy
    rw [show area a c b= -area a b c by unfold area;ring,neg_mul]
    exact neg_lt_zero.mpr (side y hy)

#print axioms through_middle_iff
end E107WallEdge
