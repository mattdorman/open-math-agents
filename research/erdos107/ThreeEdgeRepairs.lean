import EdgeChainSplice

/-! # Three repairs that force a specified heptagon

On six angularly ordered interior vertices, the three four-sets 1234,
1245 and 1356 force the five-set 12356 on the same edge. Each of the three
pairs admits an integer realization avoiding all heptagons. The only
missing consecutive turn is 235, which comes from the turns 234 and 245.
-/

namespace E107EdgeChainSplice
open Finset E107AdjacentHull E107EdgeChainChart
open scoped Classical

/-- Insert a ray through y in the fan of triangles at k. -/
theorem fan_turn {a k x y z : Point}
    (kx : 0 < area a k x) (ky : 0 < area a k y) (kz : 0 < area a k z)
    (xy : 0 ≤ area k x y) (yz : 0 ≤ area k y z) : 0 ≤ area k x z := by
  have pencil : area a k y*area k x z=area a k z*area k x y+area a k x*area k y z := by
    unfold area
    ring
  apply (mul_nonneg_iff_of_pos_left ky).mp
  rw [pencil]
  exact add_nonneg (mul_nonneg kz.le xy) (mul_nonneg kx.le yz)

/-- Three individually compatible repairs force the specific heptagon
whose inner vertices are u,x,p,y,v. None of the hypotheses compares
points that do not occur together in one of the input repairs. -/
theorem three_repairs_force_seven {a c u x p q y v : Point}
    (L : OrderedPolygon a c ![u,x,p,q]) (M : OrderedPolygon a c ![u,x,q,y])
    (R : OrderedPolygon a c ![u,p,y,v]) :
    (vertices a c ![u,x,p,y,v]).card=7 ∧ E107AdjacentHull.Poly (vertices a c ![u,x,p,y,v]) := by
  let f : Fin 5→Point := ![u,x,p,y,v]
  have height (i : Fin 5) : 0 < area a c (f i) := by
    fin_cases i
    exacts [L.height 0,L.height 1,L.height 2,R.height 2,R.height 3]
  have atA (i : Fin 4) : 0 < area a (f i.castSucc) (f i.succ) := by
    fin_cases i
    exacts [L.atA 0 1 (by decide),L.atA 1 2 (by decide),R.atA 1 2 (by decide),R.atA 2 3 (by decide)]
  have atC (i : Fin 4) : 0 < area c (f i.castSucc) (f i.succ) := by
    fin_cases i
    exacts [L.atC 0 1 (by decide),L.atC 1 2 (by decide),R.atC 1 2 (by decide),R.atC 2 3 (by decide)]
  have l := (polygon_iff_turns L.height L.atA L.atC).mp L.convex
  have m := (polygon_iff_turns M.height M.atA M.atC).mp M.convex
  have r := (polygon_iff_turns R.height R.atA R.atC).mp R.convex
  have middle : 0 ≤ area x p y :=
    fan_turn (L.atA 1 2 (by decide)) (L.atA 1 3 (by decide)) (M.atA 1 3 (by decide))
      (l 1 2 3 (by decide) (by decide)) (m 1 2 3 (by decide) (by decide))
  obtain ⟨card,test⟩ := five_point_test height atA atC
  exact ⟨card,test.mpr ⟨l 0 1 2 (by decide) (by decide),middle,r 1 2 3 (by decide) (by decide)⟩⟩

#print axioms fan_turn
#print axioms three_repairs_force_seven

end E107EdgeChainSplice
