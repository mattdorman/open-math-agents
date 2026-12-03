import CommonBase

/-! # Identifying an exterior supporting edge of a common-base frame

The signed area over a supporting line is affine. An exterior vertex lying
strictly inside a triangle from the core therefore cannot be on that line.
This identifies both endpoints of an exterior supporting edge and its direction.
-/

namespace E107EdgeBase

open Finset E107AdjacentHull E107CommonBase
open scoped Classical

variable {K X : Finset Point} {a c u b : Point}

/-- Any oriented supporting edge with exterior endpoints coincides, in order,
with any pair satisfying the strict common-base inequalities. -/
theorem identify_strict_base
    (dis : Disjoint K X) (core : K.Nonempty) (ha : a∈X) (hc : c∈X)
    (edge : Edge (K∪X) a c) (hu : u∈X) (hb : b∈X)
    (base : ∀k∈K, 0<area k u b)
    (strict : ∀k∈K, ∀x∈X, x≠u → x≠b →
      0<area k u x ∧ 0<area k x b ∧ 0<area u b x) :
    a=u ∧ c=b := by
  classical
  obtain ⟨k,hk⟩ := core
  have outside {x : Point} (hx : x∈X) : k≠x :=
    fun eq => disjoint_left.mp dis hk (eq ▸ hx)
  have height := edge.2.2.2 k (mem_union_left _ hk) (outside ha) (outside hc)
  have nonneg (x : Point) (hx : x∈X) : 0≤area a c x := by
    by_cases xa : x=a
    · simp [xa,area]
    by_cases xc : x=c
    · simp [xc,area,mul_comm]
    exact (edge.2.2.2 x (mem_union_right _ hx) xa xc).le
  have endpoint (x : Point) (hx : x∈X) (zero : area a c x=0) : x=u ∨ x=b := by
    by_contra! neither
    obtain ⟨left,right,above⟩ := strict k hk x hx neither.1 neither.2
    have identity :
        area k u b * area a c x =
          area u b x * area a c k + area k x b * area a c u + area k u x * area a c b := by
      unfold area
      ring
    rw [zero,mul_zero] at identity
    exact (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos above height) (mul_nonneg right.le (nonneg u hu)))
      (mul_nonneg left.le (nonneg b hb))).ne identity
  rcases endpoint a ha (by simp [area]) with au|ab <;>
    rcases endpoint c hc (by simp [area,mul_comm]) with cu|cb
  · exact (edge.2.2.1 (au.trans cu.symm)).elim
  · exact ⟨au,cb⟩
  · have reverse : area a c k = -area k u b := by rw [ab,cu]; unfold area; ring
    linarith [base k hk]
  · exact (edge.2.2.1 (ab.trans cb.symm)).elim

/-- Each remaining exterior vertex is strictly inside every triangle with
base `a,c` and apex in `K`. The final inequality orders its height below the apex. -/
theorem supporting_edge_strict_base
    (F : Frame K X) (core : 2≤K.card) (large : 3≤X.card)
    (ha : a∈X) (hc : c∈X) (edge : Edge (K∪X) a c) :
    (∀k∈K, 0<area k a c) ∧
      ∀k∈K, ∀v∈X, v≠a → v≠c →
        0<area k a v ∧ 0<area k v c ∧ 0<area a c v ∧ area a c v<area a c k := by
  obtain ⟨u,hu,b,hb,_,base,strict⟩ := common_strict_base F core large
  obtain ⟨rfl,rfl⟩ := identify_strict_base F.disjoint (card_pos.mp (by omega))
    ha hc edge hu hb base strict
  refine ⟨base,?_⟩
  intro k hk v hv va vc
  obtain ⟨left,right,above⟩ := strict k hk v hv va vc
  refine ⟨left,right,above,?_⟩
  have sum : area a c k = area k a v+area k v c+area a c v := by unfold area; ring
  linarith

/-- The three-extender height bound with the supporting edge specified in advance. -/
theorem three_extenders_height {v : Point}
    (F : Frame K {a,c,v}) (core : 2≤K.card)
    (va : v≠a) (vc : v≠c) (edge : Edge (K∪{a,c,v}) a c) :
    ∀k∈K, 0<area a c v ∧ area a c v<area a c k := by
  have large : 3≤({a,c,v} : Finset Point).card := by
    simp [edge.2.2.1,va.symm,vc.symm]
  intro k hk
  exact ((supporting_edge_strict_base F core large (by simp) (by simp) edge).2
    k hk v (by simp) va vc).2.2

#print axioms identify_strict_base
#print axioms supporting_edge_strict_base
#print axioms three_extenders_height

end E107EdgeBase
