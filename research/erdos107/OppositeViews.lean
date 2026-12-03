import PairExtensions

/-! # Convex extensions from two viewpoints

Two cores can share a set of pairwise extenders. The relative positions of
their reference points with respect to the extender lines determine which
core can take each triple. Under the switching condition below, the three
relative signs have negative product on every triangle. -/

namespace E107OppositeViews
open Finset E107AdjacentHull E107RepairClique

/-- A positive value places the two viewpoints on the same side of the line. -/
def relative (a b u v : Point) : ℚ := area a u v * area b u v

/-- Points of the same color separate the viewpoints. Pairs of different
colors put them on the same side. Only pairs of distinct extenders are tested. -/
def OppositeViews (a b : Point) (X : Finset Point) : Prop :=
  ∃ color : Point → Bool, ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
    if color u = color v then relative a b u v < 0 else 0 < relative a b u v

def PairExtends (K X : Finset Point) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → E107AdjacentHull.Poly (insert u (insert v K))

private theorem triangle_switch {p q r : ℚ} {i j k : Bool}
    (h₁ : if i=j then p<0 else 0<p) (h₂ : if i=k then q<0 else 0<q)
    (h₃ : if j=k then r<0 else 0<r) : p*q*r<0 := by
  cases i <;> cases j <;> cases k <;> simp_all only [ite_true,ite_false,
    Bool.false_eq_true,Bool.true_eq_false]
  all_goals first
    | exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₁ h₂) h₃
    | exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h₁ h₂) h₃
    | exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₁ h₂) h₃
    | exact mul_neg_of_pos_of_neg (mul_pos h₁ h₂) h₃

/-- The old triangle determinant occurs twice in the product of the rooted
four-point tests. Its sign is immaterial under general position. -/
theorem opposite_four {a b u v t : Point} {X : Finset Point} (views : OppositeViews a b X)
    (hu : u∈X) (hv : v∈X) (ht : t∈X) (uv : u≠v) (ut : u≠t) (vt : v≠t)
    (gpTriple : area u v t≠0) : four a u v t * four b u v t < 0 := by
  obtain ⟨color, rows⟩ := views
  have neg := triangle_switch (rows u hu v hv uv) (rows u hu t ht ut) (rows v hv t ht vt)
  have eq : four a u v t * four b u v t =
      (relative a b u v * relative a b u t * relative a b v t) * (area u v t)^2 := by
    unfold four relative
    ring
  rw [eq]
  exact mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero gpTriple)

private theorem gp_subset {S M : Finset Point} (gp : GP M) (sub : S⊆M) : GP S :=
  fun p hp q hq r hr => gp p (sub hp) q (sub hq) r (sub hr)

/-- Under pair extensions and opposite views, exactly one core admits any
given triple. The two cores may share points. -/
theorem triple_iff_not_other {A B X : Finset Point} {a b u v t : Point}
    (gp : GP ((A∪B)∪X)) (disA : Disjoint A X) (disB : Disjoint B X)
    (ha : a∈A) (hb : b∈B) (pairsA : PairExtends A X) (pairsB : PairExtends B X)
    (views : OppositeViews a b X) (hu : u∈X) (hv : v∈X) (ht : t∈X)
    (uv : u≠v) (ut : u≠t) (vt : v≠t) :
    E107AdjacentHull.Poly (insert u (insert v (insert t A))) ↔
      ¬E107AdjacentHull.Poly (insert u (insert v (insert t B))) := by
  have gA : GP (A∪X) := gp_subset gp (union_subset_union_left subset_union_left)
  have gB : GP (B∪X) := gp_subset gp (union_subset_union_left subset_union_right)
  rw [triple_iff_at gA disA ha pairsA hu hv ht uv ut vt,
      triple_iff_at gB disB hb pairsB hu hv ht uv ut vt]
  have nz := gp u (mem_union_right _ hu) v (mem_union_right _ hv) t (mem_union_right _ ht) uv ut vt
  rcases mul_neg_iff.mp (opposite_four views hu hv ht uv ut vt nz) with h|h <;> grind

/-- If all distinct triples extend the core, and every pair extends it, then
the entire union is convex. Two outside points suffice for the pair premise
to certify convexity of the root together with up to two outside vertices. -/
theorem complete_core {A X : Finset Point} {a : Point} (gp : GP (A∪X))
    (ha : a∈A) (enough : 2≤X.card) (pairs : PairExtends A X)
    (triples : ∀u∈X,∀v∈X,∀t∈X,u≠v → u≠t → v≠t →
      E107AdjacentHull.Poly (insert u (insert v (insert t A)))) :
    E107AdjacentHull.Poly (A∪X) := by
  classical
  let M := A∪X
  have am : a∈M := mem_union_left _ ha
  have small {Y : Finset Point} (sub : Y⊆X) (size : Y.card≤2) :
      E107AdjacentHull.Poly (A∪Y) := by
    obtain ⟨Z,yz,zx,zcard⟩ := exists_subsuperset_card_eq sub size enough
    obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp zcard
    have both := pairs u (zx (by simp)) v (zx (by simp)) uv
    have included : A∪Y ⊆ insert u (insert v A) := by
      apply union_subset
      · exact fun x hx=>mem_insert_of_mem (mem_insert_of_mem hx)
      · intro x hx
        have hit := yz hx
        simp only [mem_insert,mem_singleton] at hit
        rcases hit with rfl | rfl <;> simp
    exact fun i hi j hj k hk l hl=>both i (included hi) j (included hj) k (included hk) l (included hl)
  have root : Faces a M := by
    intro u hu v hv t ht
    by_contra! neg
    obtain ⟨_,_,_,uv,ut,vt⟩ := distinct_of_four_neg neg
    let Y : Finset Point := {u,v,t}
    let outside := Y\A
    have allIn : Y⊆M := insert_subset hu (insert_subset hv (singleton_subset_iff.mpr ht))
    have outsideX : outside⊆X := by
      intro z hz
      obtain ⟨zy,za⟩ := mem_sdiff.mp hz
      exact (mem_union.mp (allIn zy)).resolve_left za
    by_cases allX : Y⊆X
    · have good := triples u (allX (by simp [Y])) v (allX (by simp [Y])) t (allX (by simp [Y])) uv ut vt
      exact neg.not_ge (good a (by simp [ha]) u (by simp) v (by simp) t (by simp))
    · have ys : Y.card=3 := card_triple_eq_three_iff.mpr ⟨uv,ut,vt⟩
      have proper : outside ⊂ Y := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun eq=>allX (eq ▸ outsideX)⟩
      have lt := card_lt_card proper
      have good := small outsideX (by omega)
      have covered : Y⊆A∪outside := by
        intro x hx
        by_cases ax : x∈A
        · exact mem_union_left _ ax
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ax⟩)
      exact neg.not_ge (good a (mem_union_left _ ha) u (covered (by simp [Y]))
        v (covered (by simp [Y])) t (covered (by simp [Y])))
  let old := M.erase a
  have oldM : old⊆M := erase_subset a M
  have face : Faces a old := fun u hu v hv t ht=>root u (oldM hu) v (oldM hv) t (oldM ht)
  have convex := poly_of_root_faces (M:=M) gp am oldM (notMem_erase a M) face
  simpa only [old,insert_erase am] using (poly_insert a old).mpr ⟨convex,face⟩

/-- Either the whole first core and all outside points are convex together, or
three different outside points join the entire second core. -/
theorem whole_or_triple {A B X : Finset Point} {a b : Point}
    (gp : GP ((A∪B)∪X)) (disA : Disjoint A X) (disB : Disjoint B X)
    (ha : a∈A) (hb : b∈B) (pairsA : PairExtends A X) (pairsB : PairExtends B X)
    (views : OppositeViews a b X) (enough : 2≤X.card) :
    E107AdjacentHull.Poly (A∪X) ∨ ∃u∈X,∃v∈X,∃t∈X,u≠v ∧ u≠t ∧ v≠t ∧
      E107AdjacentHull.Poly (insert u (insert v (insert t B))) := by
  classical
  by_cases good : E107AdjacentHull.Poly (A∪X)
  · exact Or.inl good
  apply Or.inr
  by_contra! none
  apply good
  apply complete_core (gp_subset gp (union_subset_union_left subset_union_left)) ha enough pairsA
  intro u hu v hv t ht uv ut vt
  exact (triple_iff_not_other gp disA disB ha hb pairsA pairsB views hu hv ht uv ut vt).mpr
    (none u hu v hv t ht uv ut vt)

/-- A two-point core, a four-point core and five common pair extenders force
a heptagon whenever the relative viewpoints satisfy the switching condition. -/
theorem seven_of_opposite_views {A B X : Finset Point} {a b : Point}
    (gp : GP ((A∪B)∪X)) (disA : Disjoint A X) (disB : Disjoint B X)
    (ha : a∈A) (hb : b∈B) (pairsA : PairExtends A X) (pairsB : PairExtends B X)
    (views : OppositeViews a b X) (ac : A.card=2) (bc : B.card=4) (xc : X.card=5) :
    ∃H⊆(A∪B)∪X, H.card=7 ∧ E107AdjacentHull.Poly H := by
  classical
  rcases whole_or_triple gp disA disB ha hb pairsA pairsB views (by omega) with all|⟨u,hu,v,hv,t,ht,uv,ut,vt,ok⟩
  · exact ⟨A∪X,union_subset_union_left subset_union_left,by rw [card_union_of_disjoint disA,ac,xc],all⟩
  · have fresh {z} (hz:z∈X) : z∉B := fun m=>disjoint_left.mp disB m hz
    have inc : B⊆(A∪B)∪X := subset_union_right.trans subset_union_left
    refine ⟨insert u (insert v (insert t B)),insert_subset (mem_union_right _ hu)
      (insert_subset (mem_union_right _ hv) (insert_subset (mem_union_right _ ht) inc)),?_,ok⟩
    rw [card_insert_of_notMem (by simp [uv,ut,fresh hu]),
      card_insert_of_notMem (by simp [vt,fresh hv]),card_insert_of_notMem (fresh ht),bc]

end E107OppositeViews
#print axioms E107OppositeViews.opposite_four
#print axioms E107OppositeViews.triple_iff_not_other
#print axioms E107OppositeViews.complete_core
#print axioms E107OppositeViews.whole_or_triple
#print axioms E107OppositeViews.seven_of_opposite_views
