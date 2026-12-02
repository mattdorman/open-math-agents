import ExtensionGeometry

/-! # Degree restrictions for the nontriangular repair graphs

A pair of compatible vertices separated by a core secant has no common
compatible neighbor if the core cannot gain three vertices. Its two degrees
therefore sum to at most the total number of candidate vertices.
-/

namespace E107RepairDegrees

open Finset E107AdjacentHull E107ExtensionGeometry
open scoped Classical

noncomputable def neighbors (K X : Finset Point) (u : Point) : Finset Point :=
  X.filter fun w => w≠u ∧ E107AdjacentHull.Poly (insert u (insert w K))

/-- This condition concerns one edge of the repair graph; the rest of the vertices
may have arbitrary pair compatibilities. -/
theorem disjoint_neighbors_at_crossing {M K X : Finset Point} {u v : Point}
    (gp : GP M) (km : K⊆M) (xm : X⊆M) (dis : Disjoint K X)
    (hu : u∈X) (hv : v∈X) (uv : u≠v)
    (edge : E107AdjacentHull.Poly (insert u (insert v K)))
    (cross : ∃a∈K,∃b∈K,a≠b ∧ area a b u * area a b v < 0)
    (blocked : ¬GainsThree M K) : Disjoint (neighbors K X u) (neighbors K X v) := by
  classical
  rw [disjoint_left]
  intro w wu wv
  obtain ⟨hw,wu',uwPoly⟩ := mem_filter.mp wu
  obtain ⟨_,wv',vwPoly⟩ := mem_filter.mp wv
  let Y : Finset Point := {u,v,w}
  have wneq : u≠w := Ne.symm wu'
  have vneq : v≠w := Ne.symm wv'
  have ys : Y⊆X := insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have three : Y.card=3 := by simp [Y,uv,wneq,vneq]
  have pairs : ∀p∈Y,∀q∈Y,p≠q → E107AdjacentHull.Poly (insert p (insert q K)) := by
    intro p hp q hq diff
    simp only [Y,mem_insert,mem_singleton] at hp hq
    have vuPoly : E107AdjacentHull.Poly (insert v (insert u K)) := insert_comm u v K ▸ edge
    have wuPoly : E107AdjacentHull.Poly (insert w (insert u K)) := insert_comm u w K ▸ uwPoly
    have wvPoly : E107AdjacentHull.Poly (insert w (insert v K)) := insert_comm v w K ▸ vwPoly
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first | contradiction | assumption
  obtain ⟨a,ha,b,hb,ab,cut⟩ := cross
  have split : Splits K Y := ⟨a,ha,b,hb,u,by simp [Y],v,by simp [Y],ab,uv,cut⟩
  exact blocked (crossing_forces_gain gp km (ys.trans xm) (dis.mono_right ys) (by omega) pairs (Or.inl split))

theorem degree_sum_at_crossing {M K X : Finset Point} {u v : Point}
    (gp : GP M) (km : K⊆M) (xm : X⊆M) (dis : Disjoint K X)
    (hu : u∈X) (hv : v∈X) (uv : u≠v)
    (edge : E107AdjacentHull.Poly (insert u (insert v K)))
    (cross : ∃a∈K,∃b∈K,a≠b ∧ area a b u * area a b v < 0)
    (blocked : ¬GainsThree M K) :
    (neighbors K X u).card+(neighbors K X v).card ≤ X.card := by
  have apart := disjoint_neighbors_at_crossing gp km xm dis hu hv uv edge cross blocked
  rw [←card_union_of_disjoint apart]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- A strict excess in the two observed degrees supplies a heptagon containing the core. -/
theorem degree_certificate {M K X : Finset Point} {u v : Point}
    (gp : GP M) (km : K⊆M) (xm : X⊆M) (dis : Disjoint K X) (size : K.card=4)
    (hu : u∈X) (hv : v∈X) (uv : u≠v)
    (edge : E107AdjacentHull.Poly (insert u (insert v K)))
    (cross : ∃a∈K,∃b∈K,a≠b ∧ area a b u * area a b v < 0)
    (excess : X.card < (neighbors K X u).card+(neighbors K X v).card) :
    ∃H⊆M,K⊆H ∧ H.card=7 ∧ E107AdjacentHull.Poly H := by
  classical
  have gain : GainsThree M K := by
    by_contra blocked
    exact (not_lt_of_ge (degree_sum_at_crossing gp km xm dis hu hv uv edge cross blocked)) excess
  simpa only [GainsThree,size] using gain

#print axioms disjoint_neighbors_at_crossing
#print axioms degree_sum_at_crossing
#print axioms degree_certificate
end E107RepairDegrees
