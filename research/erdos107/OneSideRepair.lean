import EdgeBase
import RepairIntersections

/-! # Repairing two one-sided polygon extensions

If two points separately extend a polygon and their line supports the old
vertices on one side, deleting a vertex of least height over the line allows
both extensions simultaneously. For three or more old vertices, a failed
simultaneous extension has a unique such deletion.
-/

namespace E107OneSideRepair

open Finset E107AdjacentHull E107CommonBase E107RepairClique E107EdgeBase
open scoped Classical

private theorem quad_ne {S : Finset Point} (gp : GP S) {a b c d : Point}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    four a b c d≠0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (gp _ ha _ hb _ hc ab ac bc)
    (gp _ ha _ hb _ hd ab ad bd)) (gp _ ha _ hc _ hd ac ad cd)) (gp _ hb _ hc _ hd bc bd cd)

private theorem opposite {r s t A C : ℚ} (rn : r≠0) (sn : s≠0) (bad : t<0)
    (pa : 0<A) (pc : 0<C) (pent : 0≤r*s*t*A*C) :
    (0<r ∧ s<0) ∨ (0<s ∧ r<0) := by
  have nonpos : r*s≤0 := by
    by_contra! both
    exact (not_lt_of_ge pent) (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg both bad) pa) pc)
  rcases mul_neg_iff.mp (lt_of_le_of_ne nonpos (mul_ne_zero rn sn)) with h|h
  · exact Or.inl h
  · exact Or.inr h.symm

/-- In a pentad with the supporting edge ac, the two bad quadruples with
common old vertex y place y strictly below both other old vertices. -/
private theorem bad_vertex_below {S : Finset Point} {a c p x y : Point}
    (gp : GP S) (edge : Edge S a c) (hp : p∈S) (hx : x∈S) (hy : y∈S)
    (pa : p≠a) (pc : p≠c) (xa : x≠a) (xc : x≠c) (ya : y≠a) (yc : y≠c)
    (px : p≠x) (py : p≠y) (xy : x≠y)
    (good : 0<four a c p x) (goodA : 0<four a p x y) (goodC : 0<four c p x y)
    (badP : four a c p y<0) (badX : four a c x y<0) :
    area a c y<area a c p := by
  classical
  let K : Finset Point := {p,x}
  let X : Finset Point := {a,c,y}
  have contained : K∪X⊆S :=
    union_subset (insert_subset hp (singleton_subset_iff.mpr hx))
      (insert_subset edge.1 (insert_subset edge.2.1 (singleton_subset_iff.mpr hy)))
  have lp : GP (K∪X) := fun i hi j hj k hk => gp i (contained hi) j (contained hj) k (contained hk)
  have left {k : Point} (hk : k∈K) : k=p ∨ k=x := by simpa [K] using hk
  have right {z : Point} (hz : z∈X) : z=a ∨ z=c ∨ z=y := by simpa [X] using hz
  have dj : Disjoint K X := by
    apply disjoint_left.mpr
    intro k hk hz
    rcases left hk with rfl|rfl <;> rcases right hz with e|e|e <;> contradiction
  have F : Frame K X := by
    refine ⟨lp,dj,?_,?_⟩
    · intro i hi j hj ij r hr s hs rs
      rcases left hi with rfl|rfl <;> rcases left hj with rfl|rfl <;> first | contradiction | skip
      all_goals rcases right hr with rfl|rfl|rfl <;> rcases right hs with rfl|rfl|rfl <;>
        first | contradiction | (simp only [quad_swap12,quad_swap23,quad_swap34] at good goodA goodC ⊢; assumption)
    · intro k hk r hr s hs t ht rs rt st
      rcases left hk with rfl|rfl <;> rcases right hr with rfl|rfl|rfl <;>
        rcases right hs with rfl|rfl|rfl <;> first | contradiction | skip
      all_goals rcases right ht with rfl|rfl|rfl <;>
        first | contradiction | (simp only [quad_swap12,quad_swap23,quad_swap34] at badP badX ⊢; assumption)
  have e : Edge (K∪X) a c :=
    ⟨mem_union_right _ (by simp [X]),mem_union_right _ (by simp [X]),edge.2.2.1,
      fun z hz => edge.2.2.2 z (contained hz)⟩
  exact (three_extenders_height F (by simp [K,px]) ya yc e p (by simp [K])).2

variable {P : Finset Point} {a c : Point}

/-- Every minimizer of signed height repairs the simultaneous extension.
This assertion has no lower bound on the cardinality of the old polygon. -/
theorem erase_minimizer {p : Point}
    (gp : GP (insert a (insert c P))) (ac : a≠c)
    (ap : a∉P) (cp : c∉P) (side : ∀z∈P, 0<area a c z)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (hp : p∈P) (minimum : ∀z∈P, area a c p≤area a c z) :
    E107AdjacentHull.Poly (insert a (insert c (P.erase p))) := by
  classical
  let S := insert a (insert c P)
  have aS : a∈S := mem_insert_self ..
  have cS : c∈S := mem_insert_of_mem (mem_insert_self ..)
  have old {z : Point} (hz : z∈P) : z∈S := mem_insert_of_mem (mem_insert_of_mem hz)
  have awayA {z : Point} (hz : z∈P) : z≠a := fun eq => ap (eq ▸ hz)
  have awayC {z : Point} (hz : z∈P) : z≠c := fun eq => cp (eq ▸ hz)
  have edge : Edge S a c := by
    refine ⟨aS,cS,ac,?_⟩
    intro z hz za zc
    exact side z ((mem_insert.mp ((mem_insert.mp hz).resolve_left za)).resolve_left zc)
  have goodPairs : Pairs a c (P.erase p) := by
    intro x hx y hy
    obtain ⟨xp,ox⟩ := mem_erase.mp hx
    obtain ⟨yp,oy⟩ := mem_erase.mp hy
    by_cases xy : x=y
    · subst y
      simp [four,area,mul_comm]
    by_contra! bad
    have nz {i j : Point} (hi : i∈P) (hj : j∈P) (ij : i≠j) :
        four a c i j≠0 := quad_ne gp aS cS (old hi) (old hj) ac
      (awayA hi).symm (awayA hj).symm (awayC hi).symm (awayC hj).symm ij
    have single {t : Point} (ts : t∈S) (fresh : t∉P) (one : E107AdjacentHull.Poly (insert t P)) :
        0<four t p x y := by
      have sep {z : Point} (hz : z∈P) : t≠z := fun eq => fresh (eq.symm ▸ hz)
      exact lt_of_le_of_ne
        (one t (mem_insert_self ..) p (mem_insert_of_mem hp) x (mem_insert_of_mem ox) y (mem_insert_of_mem oy))
        (quad_ne gp ts (old hp) (old ox) (old oy) (sep hp) (sep ox) (sep oy) xp.symm yp.symm xy).symm
    have posA := single aS ap oneA
    have posC := single cS cp oneC
    rcases opposite (nz hp ox xp.symm) (nz hp oy yp.symm) bad posA posC (pentad a c p x y)
      with ⟨px,py⟩|⟨py,px⟩
    · exact (minimum y oy).not_gt (bad_vertex_below gp edge (old hp) (old ox) (old oy)
        (awayA hp) (awayC hp) (awayA ox) (awayC ox) (awayA oy) (awayC oy)
        xp.symm yp.symm xy px posA posC py bad)
    · rw [←quad_swap34 a p x y] at posA
      rw [←quad_swap34 c p x y] at posC
      rw [←quad_swap34 a c x y] at bad
      exact (minimum x ox).not_gt (bad_vertex_below gp edge (old hp) (old oy) (old ox)
        (awayA hp) (awayC hp) (awayA oy) (awayC oy) (awayA ox) (awayC ox)
        yp.symm xp.symm (Ne.symm xy) py posA posC px bad)
  have inherit (t : Point) (one : E107AdjacentHull.Poly (insert t P)) :
      E107AdjacentHull.Poly (insert t (P.erase p)) := by
    have sub := insert_subset_insert t (erase_subset p P)
    exact fun i hi j hj k hk l hl => one i (sub hi) j (sub hj) k (sub hk) l (sub hl)
  exact (poly_insert a _).mpr ⟨inherit c oneC,
    (faces_insert a c _).mpr ⟨((poly_insert a _).mp (inherit a oneA)).2,goodPairs⟩⟩

/-- In general position, two separate extensions over a common supporting line
either work together or admit exactly one successful deletion from the old polygon. -/
theorem full_or_unique_repair
    (gp : GP (insert a (insert c P))) (ac : a≠c) (ap : a∉P) (cp : c∉P)
    (side : ∀z∈P, 0<area a c z)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (size : 3≤P.card) :
    E107AdjacentHull.Poly (insert a (insert c P)) ∨
    ∃! p, p∈P ∧ E107AdjacentHull.Poly (insert a (insert c (P.erase p))) := by
  classical
  by_cases full : E107AdjacentHull.Poly (insert a (insert c P))
  · exact Or.inl full
  obtain ⟨p,hp,low⟩ := P.exists_min_image (area a c) (card_pos.mp (by omega))
  have repaired := erase_minimizer gp ac ap cp side oneA oneC hp low
  refine Or.inr ⟨p,⟨hp,repaired⟩,?_⟩
  rintro q ⟨hq,other⟩
  by_contra diff
  exact full (E107RepairIntersections.two_erasures size hq hp diff ap cp ac gp oneA oneC other repaired)

#print axioms erase_minimizer
#print axioms full_or_unique_repair

end E107OneSideRepair
