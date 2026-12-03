import RepairDegrees

/-! # Intersections of repair graphs with a common pentagon

Let P be a common set of at least three points and let every point of X extend
P individually. For two possible extensions u,v, erase one point of P at a
time. Two different successful erasures suffice to add u and v together.
This gives an exact incidence identity among all the one-erasure graphs.
-/

namespace E107RepairIntersections
open Finset E107AdjacentHull E107RepairClique E107RepairDegrees
open scoped Classical BigOperators

private theorem poly_subset {A B : Finset Point} (sub : A⊆B) (whole : E107AdjacentHull.Poly B) :
    E107AdjacentHull.Poly A :=
  fun _ ha _ hb _ hc _ hd => whole _ (sub ha) _ (sub hb) _ (sub hc) _ (sub hd)

/-- Two distinct erasures plus the two original single insertions determine
the polygon on the entire union. The third point of P supplies the anchor. -/
theorem two_erasures {P : Finset Point} {p q u v : Point}
    (pop : 3 ≤ P.card) (hp : p∈P) (hq : q∈P) (pq : p≠q)
    (freshU : u∉P) (freshV : v∉P) (uv : u≠v)
    (gp : GP (insert u (insert v P)))
    (oneU : E107AdjacentHull.Poly (insert u P)) (oneV : E107AdjacentHull.Poly (insert v P))
    (atP : E107AdjacentHull.Poly (insert u (insert v (P.erase p))))
    (atQ : E107AdjacentHull.Poly (insert u (insert v (P.erase q)))) :
    E107AdjacentHull.Poly (insert u (insert v P)) := by
  classical
  let K := P.erase p
  let Y : Finset Point := {u,v,p}
  have restored : insert p K=P := insert_erase hp
  have full : K∪Y=insert u (insert v P) := by
    rw [union_comm]
    simp only [Y,insert_union,singleton_union,restored]
  have uk : u∉K := fun h=>freshU (mem_erase.mp h).2
  have vk : v∉K := fun h=>freshV (mem_erase.mp h).2
  have dis : Disjoint K Y := by
    rw [disjoint_left]
    intro x hk hy
    rcases (show x=u ∨ x=v ∨ x=p by simpa [Y] using hy) with rfl|rfl|rfl
    · exact uk hk
    · exact vk hk
    · exact (mem_erase.mp hk).1 rfl
  have pqmem : p∈P.erase q := mem_erase.mpr ⟨pq,hp⟩
  have remaining : ((P.erase q).erase p).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem pqmem,card_erase_of_mem hq]
    omega
  obtain ⟨e,em⟩:=remaining
  obtain ⟨ep,eqmem⟩:=mem_erase.mp em
  obtain ⟨eq,he⟩:=mem_erase.mp eqmem
  have baseU : E107AdjacentHull.Poly (insert u (insert p K)) := restored.symm ▸ oneU
  have baseV : E107AdjacentHull.Poly (insert v (insert p K)) := restored.symm ▸ oneV
  have pairs : ∀a∈Y,∀b∈Y,a≠b → E107AdjacentHull.Poly (insert a (insert b K)) := by
    have vu : E107AdjacentHull.Poly (insert v (insert u K)) := insert_comm u v K ▸ atP
    have pu : E107AdjacentHull.Poly (insert p (insert u K)) := insert_comm u p K ▸ baseU
    have pv : E107AdjacentHull.Poly (insert p (insert v K)) := insert_comm v p K ▸ baseV
    intro a ha b hb diff
    simp only [Y,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | contradiction | assumption
  have witness : 0≤four e u v p := atQ e (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eq,he⟩)))
    u (mem_insert_self ..) v (mem_insert_of_mem (mem_insert_self ..))
    p (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨pq,hp⟩)))
  have poly := (triple_iff_at (K:=K) (X:=Y) (full.symm ▸ gp) dis
    (mem_erase.mpr ⟨ep,he⟩) pairs (show u∈Y by simp [Y]) (show v∈Y by simp [Y])
    (show p∈Y by simp [Y]) uv (fun same=>freshU (same.symm ▸ hp)) (fun same=>freshV (same.symm ▸ hp))).mpr witness
  simpa only [restored] using poly

private theorem survives_erasure {P : Finset Point} {p u v : Point}
    (poly : E107AdjacentHull.Poly (insert u (insert v P))) :
    E107AdjacentHull.Poly (insert u (insert v (P.erase p))) :=
  poly_subset (insert_subset_insert _ (insert_subset_insert _ (erase_subset _ _))) poly

/-- At a fixed vertex u, every two different erasure graphs intersect in the
same neighborhood. This neighborhood consists exactly of the full completions. -/
theorem intersection_eq_completions {P X : Finset Point} {u p q : Point}
    (gp : GP (P∪X)) (dis : Disjoint P X) (pop : 3 ≤ P.card) (hu : u∈X)
    (one : ∀v∈X,E107AdjacentHull.Poly (insert v P))
    (hp : p∈P) (hq : q∈P) (pq : p≠q) :
    neighbors (P.erase p) X u ∩ neighbors (P.erase q) X u = neighbors P X u := by
  classical
  ext v
  constructor
  · intro both
    obtain ⟨hv,vu,atP⟩:=mem_filter.mp (mem_inter.mp both).1
    obtain ⟨_,_,atQ⟩:=mem_filter.mp (mem_inter.mp both).2
    have sub : insert u (insert v P) ⊆ P∪X :=
      insert_subset (mem_union_right _ hu) (insert_subset (mem_union_right _ hv) subset_union_left)
    have localGP : GP (insert u (insert v P)) := fun a ha b hb c hc=>gp a (sub ha) b (sub hb) c (sub hc)
    have fresh {x} (hx:x∈X) : x∉P := fun h=>disjoint_left.mp dis h hx
    exact mem_filter.mpr ⟨hv,vu,two_erasures pop hp hq pq (fresh hu) (fresh hv) (Ne.symm vu)
      localGP (one u hu) (one v hv) atP atQ⟩
  · intro good
    obtain ⟨hv,vu,poly⟩:=mem_filter.mp good
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv,vu,survives_erasure poly⟩,
      mem_filter.mpr ⟨hv,vu,survives_erasure poly⟩⟩

private theorem shared_part_count {ι α : Type*} [DecidableEq α] {I : Finset ι} (hi : I.Nonempty)
    (N : ι → Finset α) (C : Finset α) (included : ∀ i∈I,C⊆N i)
    (common : ∀ i∈I,∀ j∈I,i≠j → N i ∩ N j=C) :
    (∑ i∈I,(N i).card)+C.card = (I.biUnion N).card + I.card*C.card := by
  classical
  let D := fun i => N i \ C
  have dj : (I:Set ι).PairwiseDisjoint D := by
    intro i iss j jss ij
    apply disjoint_left.mpr
    intro x xi xj
    have xc : x∈C := common i iss j jss ij ▸ mem_inter.mpr ⟨(mem_sdiff.mp xi).1,(mem_sdiff.mp xj).1⟩
    exact (mem_sdiff.mp xi).2 xc
  obtain ⟨i,ii⟩:=hi
  have cu : C⊆I.biUnion N := fun _ hx=>mem_biUnion.mpr ⟨i,ii,included i ii hx⟩
  have all : I.biUnion D = (I.biUnion N) \ C := by
    ext x
    simp only [D,mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨j,hj,xj,xc⟩;exact ⟨⟨j,hj,xj⟩,xc⟩
    · rintro ⟨⟨j,hj,xj⟩,xc⟩;exact ⟨j,hj,xj,xc⟩
  have parts : (∑ i∈I,(N i).card) = (∑ i∈I,(D i).card) + I.card*C.card := by
    calc
      _ = ∑ i∈I,((D i).card+C.card) := sum_congr rfl fun j hj=>(card_sdiff_add_card_eq_card (included j hj)).symm
      _ = _ := by simp [sum_add_distrib]
  have unionCard := card_sdiff_add_card_eq_card cu
  rw [←all,card_biUnion dj] at unionCard
  omega

/-- For a pentagon, the sum of the five erasure degrees exceeds their union
size by exactly four times the number of heptagon completions at u. -/
theorem pentagon_degree_identity {P X : Finset Point} {u : Point}
    (gp : GP (P∪X)) (dis : Disjoint P X) (five : P.card=5) (hu : u∈X)
    (one : ∀v∈X,E107AdjacentHull.Poly (insert v P)) :
    (∑ p∈P,(neighbors (P.erase p) X u).card) =
      (P.biUnion (fun p=>neighbors (P.erase p) X u)).card + 4*(neighbors P X u).card := by
  classical
  have included (p : Point) (_ : p∈P) : neighbors P X u ⊆ neighbors (P.erase p) X u := by
    intro v hv
    obtain ⟨vx,vu,poly⟩:=mem_filter.mp hv
    exact mem_filter.mpr ⟨vx,vu,survives_erasure poly⟩
  have exactCount := shared_part_count (card_pos.mp (by omega : 0<P.card))
    (fun p=>neighbors (P.erase p) X u) (neighbors P X u) included
    (fun _ hp _ hq pq=>intersection_eq_completions gp dis (by omega) hu one hp hq pq)
  rw [five] at exactCount
  omega

#print axioms two_erasures
#print axioms intersection_eq_completions
#print axioms pentagon_degree_identity
end E107RepairIntersections
