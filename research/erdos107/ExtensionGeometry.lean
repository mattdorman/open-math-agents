import CommonBase
import SharpForAllSizes

/-! # The extension threshold and the geometry of a clique that cannot grow

A single core vertex tests each triangle of compatible extenders. If no such
triangle grows the core, all of its rooted quadruples have negative product.
The common-base theorem then gives a supporting edge and strict separation.
-/

namespace E107ExtensionGeometry

open Finset E107AdjacentHull E107RepairClique E107CommonBase
open scoped Classical

def Forces (m n : ℕ) : Prop :=
  ∀ K X : Finset Point, K.card=m → n≤X.card → GP (K∪X) → Disjoint K X →
    (∀x∈X,∀y∈X,x≠y → E107AdjacentHull.Poly (insert x (insert y K))) →
    ∃ H⊆K∪X, H.card=m+3 ∧ E107AdjacentHull.Poly H

/-- Least number of mutually compatible extenders, uniformly over nonempty cores of size m. -/
theorem exact_pair_threshold {m : ℕ} (positive : 0 < m) :
    IsLeast {n | Forces m n} (m+3) := by
  constructor
  · intro K X size enough general disjoint pairs
    have core : K.Nonempty := card_pos.mp (by omega)
    simpa only [size] using pairwise_extensions_force general disjoint core (by omega) pairs
  · intro n hn
    change Forces m n at hn
    by_contra! small
    obtain ⟨kc,xc,dis,gp,pairs,missing⟩ := E107SharpPairExtensions.sharpness m
    exact missing (hn _ _ kc (by omega) gp dis pairs)

/-- A polygon that retains the core and adds three points. -/
def GainsThree (M K : Finset Point) : Prop :=
  ∃ H⊆M, K⊆H ∧ H.card=K.card+3 ∧ E107AdjacentHull.Poly H

private theorem include_three {M K : Finset Point} {u v t : Point}
    (km : K⊆M) (um : u∈M) (vm : v∈M) (tm : t∈M) (uk : u∉K) (vk : v∉K) (tk : t∉K)
    (uv : u≠v) (ut : u≠t) (vt : v≠t)
    (poly : E107AdjacentHull.Poly (insert u (insert v (insert t K)))) : GainsThree M K := by
  refine ⟨insert u (insert v (insert t K)),insert_subset um (insert_subset vm (insert_subset tm km)),
    fun _ hk=>mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hk)),?_,poly⟩
  rw [card_insert_of_notMem (by simp [uv,ut,uk]),card_insert_of_notMem (by simp [vt,vk]),card_insert_of_notMem tk]

/-- Failure to gain three supplies the common-base frame from the polygon hypotheses alone. -/
theorem frame_of_no_gain {M K X : Finset Point} (gp : GP M) (km : K⊆M) (xm : X⊆M)
    (dis : Disjoint K X) (pairs : ∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (blocked : ¬GainsThree M K) : Frame K X := by
  have inside:=union_subset km xm
  have localGP : GP (K∪X) := fun a ha b hb c hc => gp a (inside ha) b (inside hb) c (inside hc)
  apply frame_of_pair_extensions localGP dis pairs
  intro e he u hu v hv t ht uv ut vt
  apply lt_of_not_ge
  intro good
  have never {x : Point} (hx:x∈X) : x∉K := fun hk=>disjoint_left.mp dis hk hx
  exact blocked (include_three km (xm hu) (xm hv) (xm ht) (never hu) (never hv) (never ht) uv ut vt
    ((triple_iff_at localGP dis he pairs hu hv ht uv ut vt).mpr good))

/-- A line through two points of A strictly separates two points of B. -/
def Splits (A B : Finset Point) : Prop :=
  ∃u∈A,∃v∈A,∃x∈B,∃y∈B, u≠v ∧ x≠y ∧ area u v x * area u v y < 0

/-- Either direction of secant splitting already grows a pairwise-compatible core by three. -/
theorem crossing_forces_gain {M K X : Finset Point} (gp : GP M) (km : K⊆M) (xm : X⊆M)
    (dis : Disjoint K X) (large : 3≤X.card)
    (pairs : ∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (split : Splits K X ∨ Splits X K) : GainsThree M K := by
  classical
  by_contra blocked
  have F:=frame_of_no_gain gp km xm dis pairs blocked
  rcases split with ⟨k,hk,l,hl,x,hx,y,hy,kl,_,wrong⟩ | ⟨x,hx,y,hy,k,hk,l,hl,xy,kl,wrong⟩
  · exact (not_lt_of_ge (core_secants F large hk hl kl hx hy).le) wrong
  · exact (not_lt_of_ge (exterior_secants F large hk hl kl hx hy xy).le) wrong

/-- With no gain the extenders form a convex set. A single base from the
extenders traps them in a triangle from every core vertex. -/
theorem shape_of_no_gain {M K X : Finset Point} (gp : GP M) (km : K⊆M) (xm : X⊆M)
    (dis : Disjoint K X) (core : 2≤K.card) (large : 3≤X.card)
    (pairs : ∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (blocked : ¬GainsThree M K) :
    E107AdjacentHull.Poly X ∧ ∃u∈X,∃v∈X, u≠v ∧ Edge (K∪X) u v ∧
      (∀k∈K,(X:Set Point)⊆convexHull ℚ ({k,u,v}:Set Point)) ∧
      convexHull ℚ (↑(K∪X):Set Point)=convexHull ℚ (↑(insert u (insert v K)):Set Point) := by
  classical
  have F:=frame_of_no_gain gp km xm dis pairs blocked
  refine ⟨?_,common_triangle_base F.general dis core large pairs F.rooted⟩
  by_contra bad
  have old : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,v,hv,t,ht,uv,ut,vt,poly⟩:=three_extenders F.general dis old pairs bad
  have fresh {x : Point} (hx:x∈X) : x∉K := fun hk=>disjoint_left.mp dis hk hx
  exact blocked (include_three km (xm hu) (xm hv) (xm ht) (fresh hu) (fresh hv) (fresh ht) uv ut vt poly)

/-- The signed area over one supporting edge gives a strictly separating affine projection. -/
theorem separating_height {M K X : Finset Point} (gp : GP M) (km : K⊆M) (xm : X⊆M)
    (dis : Disjoint K X) (core : 2≤K.card) (large : 3≤X.card)
    (pairs : ∀u∈X,∀v∈X,u≠v → E107AdjacentHull.Poly (insert u (insert v K)))
    (blocked : ¬GainsThree M K) :
    ∃u∈X,∃v∈X,u≠v ∧ ∀x∈X,∀k∈K,area u v x < area u v k := by
  have F:=frame_of_no_gain gp km xm dis pairs blocked
  obtain ⟨u,hu,v,hv,uv,base,strict⟩:=common_strict_base F core large
  refine ⟨u,hu,v,hv,uv,?_⟩
  intro x hx k hk
  have height : 0<area u v k := by
    rw [show area u v k=area k u v by unfold area;ring]
    exact base k hk
  by_cases xu:x=u
  · subst x; simpa [area] using height
  by_cases xv:x=v
  · subst x; simpa [area,mul_comm] using height
  obtain ⟨left,right,_⟩ := strict k hk x hx xu xv
  have total : area u v k=area k u x+area k x v+area u v x := by unfold area;ring
  linarith

#print axioms exact_pair_threshold
#print axioms frame_of_no_gain
#print axioms crossing_forces_gain
#print axioms shape_of_no_gain
#print axioms separating_height
end E107ExtensionGeometry
