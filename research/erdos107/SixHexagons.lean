import OppositeViews

/-! # Six hexagons on the three pairs of a common triple

Two four-point cores each extend with every pair drawn from three candidate
points. If a line through a candidate pair separates the two reference
vertices for an odd number of the three pairs, exactly one core extends
with all three candidates. The sign of the candidate triangle is not needed.
-/

namespace E107SixHexagons
open Finset E107AdjacentHull E107RepairClique E107OppositeViews
open scoped Classical

/-- The sign at the three candidate secants decides whether the two
individual triple tests are opposite. -/
theorem opposite_tests {a b u v w : Point} (nz : area u v w≠0) :
    four a u v w*four b u v w<0 ↔ relative a b u v*relative a b u w*relative a b v w<0 := by
  have eq : four a u v w*four b u v w =
      (relative a b u v*relative a b u w*relative a b v w)*(area u v w)^2 := by
    unfold relative four
    ring
  rw [eq]
  constructor
  · intro h
    exact ((mul_neg_iff.mp h).resolve_left (fun s=>(sq_nonneg _).not_gt s.2)).1
  · intro h
    exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero nz)

/-- All six hexagon tests involve at most two of u,v,w. The odd separation
then proves that one of the two specified seven-point sets is convex. -/
theorem six_hexagons {M A B : Finset Point} {a b u v w : Point}
    (gp : GP M) (am : A⊆M) (bm : B⊆M) (tm : ({u,v,w}:Finset Point)⊆M)
    (ac : A.card=4) (bc : B.card=4) (ha : a∈A) (hb : b∈B)
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (disA : Disjoint A {u,v,w}) (disB : Disjoint B {u,v,w})
    (pairsA : PairExtends A {u,v,w}) (pairsB : PairExtends B {u,v,w})
    (odd : relative a b u v*relative a b u w*relative a b v w<0) :
    (E107AdjacentHull.Poly (insert u (insert v (insert w A))) ↔
      ¬E107AdjacentHull.Poly (insert u (insert v (insert w B)))) ∧
    ∃H⊆M, H.card=7 ∧ E107AdjacentHull.Poly H ∧
      (H=insert u (insert v (insert w A)) ∨ H=insert u (insert v (insert w B))) := by
  classical
  let T : Finset Point := {u,v,w}
  have hu : u∈T := by simp [T]
  have hv : v∈T := by simp [T]
  have hw : w∈T := by simp [T]
  have separated := (opposite_tests (gp u (tm hu) v (tm hv) w (tm hw) uv uw vw)).mpr odd
  have single {C : Finset Point} {r : Point} (cm : C⊆M) (hc : r∈C)
      (dis : Disjoint C T) (pairs : PairExtends C T) :
      E107AdjacentHull.Poly (insert u (insert v (insert w C))) ↔ 0≤four r u v w := by
    have sub := union_subset cm tm
    exact triple_iff_at (fun i hi j hj k hk=>gp i (sub hi) j (sub hj) k (sub hk))
      dis hc pairs hu hv hw uv uw vw
  have eqv : E107AdjacentHull.Poly (insert u (insert v (insert w A))) ↔
      ¬E107AdjacentHull.Poly (insert u (insert v (insert w B))) := by
    rw [single am ha disA pairsA,single bm hb disB pairsB]
    rcases mul_neg_iff.mp separated with h|h <;> grind
  have card {C : Finset Point} (dis : Disjoint C T) (cs : C.card=4) :
      (insert u (insert v (insert w C))).card=7 := by
    have fresh {x} (hx:x∈T) : x∉C := fun h=>disjoint_left.mp dis h hx
    simp [uv,uw,vw,fresh hu,fresh hv,fresh hw,cs]
  refine ⟨eqv,?_⟩
  by_cases yes : E107AdjacentHull.Poly (insert u (insert v (insert w B)))
  · exact ⟨_,insert_subset (tm hu) (insert_subset (tm hv) (insert_subset (tm hw) bm)),card disB bc,yes,Or.inr rfl⟩
  · exact ⟨_,insert_subset (tm hu) (insert_subset (tm hv) (insert_subset (tm hw) am)),card disA ac,eqv.mpr yes,Or.inl rfl⟩

/-- Fix a quartet that admits all three pairs but cannot take the whole triple.
The opposite-view test finds *every* heptagon containing the triple: its other
four vertices form a second quartet witnessing the odd separation. -/
theorem blocked_quartet_criterion {M A : Finset Point} {a u v w : Point}
    (gp : GP M) (am : A⊆M) (ac : A.card=4) (ha : a∈A)
    (uv : u≠v) (uw : u≠w) (vw : v≠w) (tm : ({u,v,w}:Finset Point)⊆M)
    (disA : Disjoint A {u,v,w}) (pairsA : PairExtends A {u,v,w})
    (blocked : ¬E107AdjacentHull.Poly (insert u (insert v (insert w A)))) :
    (∃H⊆M, ({u,v,w}:Finset Point)⊆H ∧ H.card=7 ∧ E107AdjacentHull.Poly H) ↔
    ∃B⊆M, B.card=4 ∧ Disjoint B {u,v,w} ∧ PairExtends B {u,v,w} ∧
      ∃b∈B, relative a b u v*relative a b u w*relative a b v w<0 := by
  classical
  let T : Finset Point := {u,v,w}
  have hu : u∈T := by simp [T]
  have hv : v∈T := by simp [T]
  have hw : w∈T := by simp [T]
  have nz := gp u (tm hu) v (tm hv) w (tm hw) uv uw vw
  constructor
  · rintro ⟨H,hm,th,seven,poly⟩
    let B := H \ T
    have ts : T.card=3 := card_triple_eq_three_iff.mpr ⟨uv,uw,vw⟩
    have bh : B⊆H := sdiff_subset
    have bc : B.card=4 := by
      change (H \ T).card=4
      rw [card_sdiff_of_subset th,seven,ts]
    have dj : Disjoint B T := sdiff_disjoint
    obtain ⟨b,hb⟩:=card_pos.mp (show 0<B.card by omega)
    have other : PairExtends B T := by
      intro i hi j hj _
      have sub : insert i (insert j B)⊆H := insert_subset (th hi) (insert_subset (th hj) bh)
      exact fun i hi j hj k hk l hl=>poly i (sub hi) j (sub hj) k (sub hk) l (sub hl)
    have sub := union_subset am tm
    have general : GP (A∪T) := fun i hi j hj k hk=>gp i (sub hi) j (sub hj) k (sub hk)
    have neg : four a u v w<0 :=
      lt_of_not_ge (fun h=>blocked ((triple_iff_at general disA ha pairsA hu hv hw uv uw vw).mpr h))
    have apart {x : Point} (hx:x∈T) : b≠x := fun eq=>disjoint_left.mp dj hb (eq ▸ hx)
    have positive := quad_pos_of_gp gp (hm (bh hb)) (tm hu) (tm hv) (tm hw)
      (apart hu) (apart hv) (apart hw) uv uw vw (poly b (bh hb) u (th hu) v (th hv) w (th hw))
    exact ⟨B,bh.trans hm,bc,dj,other,b,hb,(opposite_tests nz).mp (mul_neg_of_neg_of_pos neg positive)⟩
  · rintro ⟨B,bm,bc,dj,other,b,hb,odd⟩
    obtain ⟨iffConvex,_⟩:=six_hexagons gp am bm tm ac bc ha hb uv uw vw disA dj pairsA other odd
    have good : E107AdjacentHull.Poly (insert u (insert v (insert w B))) := by
      by_contra h
      exact blocked (iffConvex.mpr h)
    have fresh {x} (hx:x∈T) : x∉B := fun h=>disjoint_left.mp dj h hx
    refine ⟨_,insert_subset (tm hu) (insert_subset (tm hv) (insert_subset (tm hw) bm)),?_,?_,good⟩
    · exact insert_subset (mem_insert_self ..) (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
    · simp [uv,uw,vw,fresh hu,fresh hv,fresh hw,bc]

#print axioms blocked_quartet_criterion
#print axioms opposite_tests
#print axioms six_hexagons
end E107SixHexagons
