import HullExtensions
import HullSupportCap
import CornerObstruction

/-! # How many hull vertices can extend the same pentagon?

On a nontriangular hull, three distinct hull vertices individually extending
one pentagon force a heptagon. In a certified 33-point example even the two
marked outer-corner families have empty intersection.
-/

namespace E107HullIncidence
open Finset E107AdjacentHull E107HullChord E107HullExtensions
open scoped Classical

/-- The ambient hull vertices outside P that individually extend P. -/
noncomputable def hullExtenders (M P : Finset Point) : Finset Point :=
  M.filter (fun u => u∉P ∧ Supported M u ∧ E107AdjacentHull.Poly (insert u P))

/-- Avoiding a polygon of size |P|+2 allows at most two hull extenders of P.
When two occur, the segment between them is a supporting edge. -/
theorem at_most_two_hull_extenders {M P : Finset Point} {a b c : Point}
    (gp : GP M) (ps : P⊆M) (old : P.Nonempty) (ac : a≠c)
    (ab : Edge M a b) (bc : Edge M b c) (outside : ∃z∈M,area c a z<0)
    (avoid : ¬∃H⊆M,H.card=P.card+2 ∧ E107AdjacentHull.Poly H) :
    (hullExtenders M P).card≤2 ∧
      ∀u∈hullExtenders M P, ∀v∈hullExtenders M P,u≠v → Edge M u v ∨ Edge M v u := by
  have pairs (u) (hu : u∈hullExtenders M P) (v) (hv : v∈hullExtenders M P) (uv : u≠v) :
      Edge M u v ∨ Edge M v u := by
    obtain ⟨_,up,su,oneU⟩ := mem_filter.mp hu
    obtain ⟨_,vp,sv,oneV⟩ := mem_filter.mp hv
    exact extenders_share_edge gp ps old uv su sv up vp oneU oneV avoid
  exact ⟨E107HullSupportCap.pairwise_support_card_le_two ac ab bc outside (filter_subset _ _) pairs,pairs⟩

/-- A third hull extender of a pentagon certifies the conclusion of H2. -/
theorem three_hull_extenders_force_seven {M P : Finset Point} {a b c : Point}
    (gp : GP M) (ps : P⊆M) (five : P.card=5) (ac : a≠c)
    (ab : Edge M a b) (bc : Edge M b c) (outside : ∃z∈M,area c a z<0)
    (many : 3≤(hullExtenders M P).card) :
    ∃H⊆M,H.card=7 ∧ E107AdjacentHull.Poly H := by
  by_contra no
  have avoid : ¬∃H⊆M,H.card=P.card+2 ∧ E107AdjacentHull.Poly H := by simpa only [five] using no
  have bound := (at_most_two_hull_extenders gp ps (card_pos.mp (by omega)) ac ab bc outside avoid).1
  omega

open E107UnanchoredExample in
/-- This 33-point model satisfies the registered hypotheses and has no
pentagon extended by both outer corners, even allowing the middle corner in P. -/
theorem marked_pentagon_families_disjoint :
    ¬∃P⊆S, P.card=5 ∧ emb 32∉P ∧ emb 1∉P ∧
      E107AdjacentHull.Poly (insert (emb 32) P) ∧ E107AdjacentHull.Poly (insert (emb 1) P) := by
  rintro ⟨P,ps,five,ap,cp,oneA,oneC⟩
  obtain ⟨gp,_,_,⟨ac,ab,bc⟩,_,⟨z,zm,out⟩,_⟩ := satisfies_nontriangular_step
  rw [union_self] at gp ab bc
  obtain ⟨H,hm,ah,_,sz,_,poly⟩ := outer_corners_heptagon gp ps five ac ab bc ap cp oneA oneC zm out
  exact (E107FreeCorners.all_corners_omitted H hm sz poly).1 ah

#print axioms at_most_two_hull_extenders
#print axioms three_hull_extenders_force_seven
#print axioms marked_pentagon_families_disjoint
end E107HullIncidence
