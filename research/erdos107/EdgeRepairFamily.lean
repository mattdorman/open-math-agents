import EdgeChainSplice

/-! # Enumerating convex repairs on an oriented supporting edge -/

namespace E107EdgeChainSplice

open Finset E107AdjacentHull E107EdgeChainChart
open scoped Classical

/-- Every finite unordered polygon containing an oriented supporting edge
admits an enumeration in the common angular order at its endpoints. The
result includes the exact equality of the enumerated interior set. -/
theorem enumerate_polygon {M P : Finset Point} {a c : Point} {n : ℕ}
    (gp : GP M) (base : Edge M a c) (ps : P⊆M) (ap : a∉P) (cp : c∉P)
    (count : P.card=n) (polygon : E107AdjacentHull.Poly (insert a (insert c P))) :
    ∃f : Fin n→Point, points f=P ∧ OrderedPolygon a c f := by
  classical
  have awayA {x} (hx : x∈P) : x≠a := fun eq => ap (eq ▸ hx)
  have awayC {x} (hx : x∈P) : x≠c := fun eq => cp (eq ▸ hx)
  have height {x} (hx : x∈P) : 0<area a c x := base.2.2.2 _ (ps hx) (awayA hx) (awayC hx)
  have allIn : insert a (insert c P) ⊆ M := insert_subset base.1 (insert_subset base.2.1 ps)
  have general : GP (insert a (insert c P)) :=
    fun x hx y hy z hz => gp x (allIn hx) y (allIn hy) z (allIn hz)
  by_cases empty : P=∅
  · subst P
    simp only [Finset.card_empty] at count
    subst n
    let f : Fin 0→Point := Fin.elim0
    have eq : points f=∅ := by simp [points]
    refine ⟨f,eq,?_⟩
    apply of_polygon (by simpa only [vertices,eq] using general) (fun i=>i.elim0) (fun i=>i.elim0)
    simpa only [vertices,eq] using polygon
  obtain ⟨o,ho⟩ := nonempty_iff_ne_empty.mpr empty
  let key (x : Point) := (chart a c o x).1
  have cmp {x y} (hx : x∈P) (hy : y∈P) : key x < key y ↔ 0 < area a x y :=
    (ray_orders (height ho) (height hx) (height hy)).1
  have inj : Set.InjOn key (P : Set Point) := by
    intro x hx y hy same
    by_contra diff
    have nz := gp a base.1 x (ps hx) y (ps hy) (awayA hx).symm (awayA hy).symm diff
    rcases lt_or_gt_of_ne nz with neg|pos
    · have swap : area a y x= -area a x y := by unfold area; ring
      have lt := (cmp hy hx).mpr (swap ▸ neg_pos.mpr neg)
      exact lt.ne same.symm
    · exact ((cmp hx hy).mpr pos).ne same
  let T := P.image key
  have card : T.card=n := (card_image_of_injOn inj).trans count
  let keys := T.orderEmbOfFin card
  have choose (i : Fin n) : ∃x∈P, key x=keys i := mem_image.mp (T.orderEmbOfFin_mem card i)
  choose f member key_eq using choose
  have covers : points f=P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact member i
    · intro hx
      have hk : key x∈T := mem_image_of_mem key hx
      have rng : key x∈Set.range keys := by rwa [show Set.range keys=T from T.range_orderEmbOfFin card]
      obtain ⟨i,hi⟩ := rng
      have fx : f i=x := inj (member i) hx ((key_eq i).trans hi)
      exact mem_image.mpr ⟨i,mem_univ _,fx⟩
  refine ⟨f,covers,?_⟩
  apply of_polygon (by simpa only [vertices,covers] using general) (fun i=>height (member i))
  · intro i j ij
    apply (cmp (member i) (member j)).mp
    rw [key_eq,key_eq]
    exact keys.strictMono ij
  · simpa only [vertices,covers] using polygon

#print axioms enumerate_polygon

end E107EdgeChainSplice
