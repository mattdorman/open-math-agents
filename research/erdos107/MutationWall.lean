import PairExtensions

/-! # Crossing a single orientation wall

Two general-position placements of the same labels differ in the sign of
one unordered triple. A polygon missing a label of that triple persists.
On a set containing the triple and at least one additional point, convexity
switches precisely when its three sets obtained by omitting one triangle
vertex are all convex. -/

namespace E107MutationWall
open Finset E107AdjacentHull E107RepairClique

section Sets
variable {α : Type*} [DecidableEq α]

def ConvexSet (p : α ↪ Point) (S : Finset α) := E107AdjacentHull.Poly (S.map p)

def General (p : α ↪ Point) (M : Finset α) := GP (M.map p)

/-- A negative product means that the determinant of the ordered triple
has opposite signs. The same test applies in every ordering of its three
labels, so the exceptional label set is unordered. -/
def SingleFlip (p q : α ↪ Point) (M T : Finset α) : Prop :=
  ∀a∈M,∀b∈M,∀c∈M, a≠b → a≠c → b≠c →
    if ({a,b,c} : Finset α)=T
    then area (p a) (p b) (p c) * area (q a) (q b) (q c) < 0
    else 0 < area (p a) (p b) (p c) * area (q a) (q b) (q c)

omit [DecidableEq α] in
private theorem convex_iff {p : α ↪ Point} {S : Finset α} :
    ConvexSet p S ↔ ∀a∈S,∀b∈S,∀c∈S,∀d∈S, 0≤four (p a) (p b) (p c) (p d) := by
  constructor
  · intro poly a ha b hb c hc d hd
    exact poly _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) _ (mem_map_of_mem _ hc) _ (mem_map_of_mem _ hd)
  · intro test a ha b hb c hc d hd
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hd
    exact test _ hi _ hj _ hk _ hl

omit [DecidableEq α] in
private theorem convex_subset {p : α ↪ Point} {S U : Finset α} (h : ConvexSet p S)
    (sub : U⊆S) : ConvexSet p U :=
  convex_iff.mpr fun a ha b hb c hc d hd=>
    convex_iff.mp h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

/-- Through three points there are no four-point defects. -/
theorem small_convex (p : α ↪ Point) (S : Finset α) (size : S.card≤3) : ConvexSet p S := by
  apply convex_iff.mpr
  intro a ha b hb c hc d hd
  by_contra! bad
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct_of_four_neg bad
  have ab' : a≠b := fun eq=>ab (congrArg p eq)
  have ac' : a≠c := fun eq=>ac (congrArg p eq)
  have ad' : a≠d := fun eq=>ad (congrArg p eq)
  have bc' : b≠c := fun eq=>bc (congrArg p eq)
  have bd' : b≠d := fun eq=>bd (congrArg p eq)
  have cd' : c≠d := fun eq=>cd (congrArg p eq)
  have sub : ({a,b,c,d}:Finset α)⊆S := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have card : ({a,b,c,d}:Finset α).card=4 := by simp [ab',ac',ad',bc',bd',cd']
  have := card_le_card sub
  omega

private def cross (p q : α ↪ Point) (a b c : α) := area (p a) (p b) (p c) * area (q a) (q b) (q c)

omit [DecidableEq α] in
private theorem four_product (p q : α ↪ Point) (a b c d : α) :
    four (p a) (p b) (p c) (p d) * four (q a) (q b) (q c) (q d) =
      cross p q a b c * cross p q a b d * cross p q a c d * cross p q b c d := by
  unfold four cross
  ring

/-- No four-point test among S can change sign when S omits a label of T. -/
theorem convex_unchanged {p q : α ↪ Point} {M T S : Finset α} (flip : SingleFlip p q M T)
    (sub : S⊆M) (away : ¬T⊆S) : ConvexSet p S ↔ ConvexSet q S := by
  have agree {a b c : α} (ha : a∈S) (hb : b∈S) (hc : c∈S)
      (ab:a≠b) (ac:a≠c) (bc:b≠c) : 0<cross p q a b c := by
    have notT : ({a,b,c}:Finset α)≠T := fun eq=>away (eq ▸
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    simpa only [notT,ite_false,cross] using flip a (sub ha) b (sub hb) c (sub hc) ab ac bc
  have positive {a b c d : α} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
      (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d) :
      0<four (p a) (p b) (p c) (p d)*four (q a) (q b) (q c) (q d) := by
    rw [four_product]
    exact mul_pos (mul_pos (mul_pos (agree ha hb hc ab ac bc) (agree ha hb hd ab ad bd))
      (agree ha hc hd ac ad cd)) (agree hb hc hd bc bd cd)
  rw [convex_iff,convex_iff]
  constructor
  · intro old a ha b hb c hc d hd
    by_contra! neg
    obtain ⟨ab,ac,ad,bc,bd,cd⟩:=distinct_of_four_neg neg
    have sign:=positive ha hb hc hd (fun e=>ab (congrArg q e)) (fun e=>ac (congrArg q e))
      (fun e=>ad (congrArg q e)) (fun e=>bc (congrArg q e)) (fun e=>bd (congrArg q e)) (fun e=>cd (congrArg q e))
    exact sign.not_ge (mul_nonpos_of_nonneg_of_nonpos (old a ha b hb c hc d hd) neg.le)
  · intro old a ha b hb c hc d hd
    by_contra! neg
    obtain ⟨ab,ac,ad,bc,bd,cd⟩:=distinct_of_four_neg neg
    have sign:=positive ha hb hc hd (fun e=>ab (congrArg p e)) (fun e=>ac (congrArg p e))
      (fun e=>ad (congrArg p e)) (fun e=>bc (congrArg p e)) (fun e=>bd (congrArg p e)) (fun e=>cd (congrArg p e))
    exact sign.not_ge (mul_nonpos_of_nonpos_of_nonneg neg.le (old a ha b hb c hc d hd))

/-- The three deletion faces for the prospective polygon K∪T. -/
def Eligible (p : α ↪ Point) (K T : Finset α) : Prop :=
  ∀a∈T,∀b∈T,a≠b → ConvexSet p (insert a (insert b K))

private theorem core_faces {p : α ↪ Point} {K T : Finset α} (poly : ConvexSet p (K∪T)) :
    Eligible p K T :=
  fun _ ha _ hb _=>convex_subset poly (insert_subset (mem_union_right _ ha)
    (insert_subset (mem_union_right _ hb) subset_union_left))

theorem eligible_unchanged {p q : α ↪ Point} {M T K : Finset α} (flip : SingleFlip p q M T)
    (three : T.card=3) (separate : Disjoint K T) (inside : K∪T⊆M) :
    Eligible p K T ↔ Eligible q K T := by
  have same {a b : α} (ha:a∈T) (hb:b∈T) : ConvexSet p (insert a (insert b K)) ↔ ConvexSet q (insert a (insert b K)) := by
    apply convex_unchanged flip
    · exact (insert_subset (mem_union_right _ ha) (insert_subset (mem_union_right _ hb) subset_union_left)).trans inside
    · intro contained
      have incl : T⊆{a,b} := by
        intro t ht
        rcases mem_insert.mp (contained ht) with eq|rest
        · simp [eq]
        rcases mem_insert.mp rest with eq|tk
        · simp [eq]
        · exact (disjoint_left.mp separate tk ht).elim
      have le := card_le_card incl
      have pair := card_insert_le a ({b}:Finset α)
      simp only [card_singleton] at pair
      omega
  exact ⟨fun h a ha b hb ab=>(same ha hb).mp (h a ha b hb ab),
    fun h a ha b hb ab=>(same ha hb).mpr (h a ha b hb ab)⟩

private theorem at_reference {p : α ↪ Point} {M K : Finset α} {e u v w : α}
    (gp : General p M) (km : K∪{u,v,w}⊆M) (dis : Disjoint K {u,v,w}) (ek : e∈K)
    (faces : Eligible p K {u,v,w}) (uv:u≠v) (uw:u≠w) (vw:v≠w) :
    ConvexSet p (K∪{u,v,w}) ↔ 0≤four (p e) (p u) (p v) (p w) := by
  let T : Finset α := {u,v,w}
  have inner : K.map p∪T.map p ⊆ M.map p := by rw [←map_union];exact map_subset_map.mpr km
  have gen : GP (K.map p∪T.map p) := fun a ha b hb c hc=>gp a (inner ha) b (inner hb) c (inner hc)
  have sep : Disjoint (K.map p) (T.map p) := by
    rw [disjoint_left]
    rintro _ h1 h2
    obtain ⟨i,hi,rfl⟩:=mem_map.mp h1
    have hit : i∈T := by simpa using h2
    exact disjoint_left.mp dis hi hit
  have mapped {i : α} (h:i∈T) : p i∈T.map p := mem_map_of_mem _ h
  have pairs (a : Point) (ha:a∈T.map p) (b : Point) (hb:b∈T.map p) (ab:a≠b) :
      E107AdjacentHull.Poly (insert a (insert b (K.map p))) := by
    obtain ⟨i,hi,rfl⟩:=mem_map.mp ha
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hb
    simpa only [ConvexSet,map_insert] using faces i hi j hj (fun eq=>ab (congrArg p eq))
  have test := triple_iff_at gen sep (mem_map_of_mem _ ek) pairs
    (mapped (show u∈T by simp [T])) (mapped (show v∈T by simp [T])) (mapped (show w∈T by simp [T]))
    (p.injective.ne uv) (p.injective.ne uw) (p.injective.ne vw)
  simpa only [ConvexSet, union_comm K,insert_union,singleton_union,map_insert] using test

private theorem at_reference_flips {p q : α ↪ Point} {M K : Finset α} {e u v w : α}
    (flip : SingleFlip p q M {u,v,w}) (km : K∪{u,v,w}⊆M) (dis : Disjoint K {u,v,w}) (ek : e∈K)
    (uv:u≠v) (uw:u≠w) (vw:v≠w) :
    four (p e) (p u) (p v) (p w) * four (q e) (q u) (q v) (q w)<0 := by
  let T : Finset α := {u,v,w}
  have em:=km (mem_union_left _ ek)
  have away : e∉T := disjoint_left.mp dis ek
  have um : u∈T := by simp [T]
  have vm : v∈T := by simp [T]
  have wm : w∈T := by simp [T]
  have incl {x:α} (hx:x∈T) : x∈M := km (mem_union_right _ hx)
  have other {x y : α} (hx:x∈T) (hy:y∈T) (xy:x≠y) : 0<cross p q e x y := by
    have notT : ({e,x,y}:Finset α)≠T := fun eq=>away (eq ▸ mem_insert_self ..)
    simpa only [T,cross,ite_false,notT] using flip e em x (incl hx) y (incl hy)
      (fun eq=>away (eq ▸ hx)) (fun eq=>away (eq ▸ hy)) xy
  have last : cross p q u v w<0 := by
    simpa only [cross,if_true] using flip u (incl um) v (incl vm) w (incl wm) uv uw vw
  rw [four_product]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (other um vm uv) (other um wm uw)) (other vm wm vw)) last

/-- For every nonempty core, the new polygon exists exactly when its three
faces are convex and the old polygon was absent. -/
theorem switch_core {p q : α ↪ Point} {M K T : Finset α}
    (gp : General p M) (gq : General q M) (flip : SingleFlip p q M T)
    (three : T.card=3) (separate : Disjoint K T) (inside : K∪T⊆M) (nonempty : K.Nonempty) :
    ConvexSet q (K∪T) ↔ Eligible p K T ∧ ¬ConvexSet p (K∪T) := by
  obtain ⟨e,ek⟩:=nonempty
  have transfer:=eligible_unchanged flip three separate inside
  obtain ⟨u,v,w,uv,uw,vw,rfl⟩:=card_eq_three.mp three
  have alternate (h:Eligible p K {u,v,w}) : ConvexSet q (K∪{u,v,w}) ↔ ¬ConvexSet p (K∪{u,v,w}) := by
    rw [at_reference gq inside separate ek (transfer.mp h) uv uw vw,
      at_reference gp inside separate ek h uv uw vw]
    rcases mul_neg_iff.mp (at_reference_flips flip inside separate ek uv uw vw) with pair|pair <;> grind
  constructor
  · intro good
    have faces:=transfer.mpr (core_faces good)
    exact ⟨faces,(alternate faces).mp good⟩
  · rintro ⟨faces,absent⟩
    exact (alternate faces).mpr absent

/-- The complementary core of a fixed-size set containing the flipped
triangle is uniquely determined by that set. -/
theorem switch_set {p q : α ↪ Point} {M T S : Finset α}
    (gp : General p M) (gq : General q M) (flip : SingleFlip p q M T)
    (three : T.card=3) (sub : S⊆M) (contains : T⊆S) (four : 4≤S.card) :
    ConvexSet q S ↔ Eligible p (S\T) T ∧ ¬ConvexSet p S := by
  have join : S\T ∪ T = S := sdiff_union_of_subset contains
  have incl : S\T ∪ T ⊆ M := by rw [join];exact sub
  have dis : Disjoint (S\T) T := disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp h).2 ht)
  have leftover : (S\T).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset contains,three]
    omega
  simpa only [join] using switch_core gp gq flip three dis incl leftover

/-- The mutated placement has no convex n-subset exactly when every old
convex n-subset contains the triangle and every eligible n-subset containing
the triangle was already convex. To express loss of the last polygon, one
also assumes that the old placement has a convex n-subset. -/
theorem no_new_polygons_iff {p q : α ↪ Point} {M T : Finset α} {n : ℕ}
    (gp : General p M) (gq : General q M) (flip : SingleFlip p q M T) (three : T.card=3) (large : 4≤n) :
    (∀ S ∈ M.powersetCard n, ¬ConvexSet q S) ↔
      (∀ S ∈ M.powersetCard n, ConvexSet p S → T⊆S) ∧
      (∀ S ∈ M.powersetCard n, T⊆S → Eligible p (S\T) T → ConvexSet p S) := by
  constructor
  · intro empty
    constructor
    · intro S hs good
      by_contra missing
      exact empty S hs ((convex_unchanged flip (mem_powersetCard.mp hs).1 missing).mp good)
    · intro S hs contains faces
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
      by_contra absent
      exact empty S hs ((switch_set gp gq flip three sub contains (sz ▸ large)).mpr ⟨faces,absent⟩)
  · rintro ⟨needed,allOld⟩ S hs good
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp hs
    by_cases contains : T⊆S
    · have change := (switch_set gp gq flip three sub contains (sz ▸ large)).mp good
      exact change.2 (allOld S hs contains change.1)
    · exact contains (needed S hs ((convex_unchanged flip sub contains).mpr good))

noncomputable def polygonCount (p : α ↪ Point) (M : Finset α) (n : ℕ) : ℕ := by
  classical exact ((M.powersetCard n).filter (ConvexSet p)).card

/-- Count size-n unions instead of (n−3)-cores. The inverse is S ↦ S\T. -/
noncomputable def eligibleCount (p : α ↪ Point) (M T : Finset α) (n : ℕ) : ℕ := by
  classical exact ((M.powersetCard n).filter (fun S=>T⊆S ∧ Eligible p (S\T) T)).card

noncomputable def containingCount (p : α ↪ Point) (M T : Finset α) (n : ℕ) : ℕ := by
  classical exact ((M.powersetCard n).filter (fun S=>T⊆S ∧ ConvexSet p S)).card

noncomputable def coreCount (p : α ↪ Point) (M T : Finset α) (n : ℕ) : ℕ := by
  classical exact (((M\T).powersetCard (n-3)).filter (fun K=>Eligible p K T)).card

/-- The count by size-n unions agrees with the count of eligible (n−3)-cores
outside the flipped triple. The two maps are S ↦ S\T and K ↦ K∪T. -/
theorem eligible_count_by_cores (p : α ↪ Point) {M T : Finset α} {n : ℕ}
    (inside : T⊆M) (three : T.card=3) (size : 3≤n) :
    eligibleCount p M T n = coreCount p M T n := by
  classical
  unfold eligibleCount coreCount
  apply card_bij' (fun S _=>S\T) (fun K _=>K∪T)
  · intro S hS
    obtain ⟨inS,contains,faces⟩:=mem_filter.mp hS
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp inS
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,faces⟩
    · intro x hx
      obtain ⟨xs,xt⟩:=mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨sub xs,xt⟩
    · rw [card_sdiff_of_subset contains,sz,three]
  · intro K hK
    obtain ⟨inK,faces⟩:=mem_filter.mp hK
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp inK
    have dis : Disjoint K T := disjoint_left.mpr (fun _ x y=>(mem_sdiff.mp (sub x)).2 y)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (sub.trans sdiff_subset) inside,?_⟩,
      subset_union_right,?_⟩
    · rw [card_union_of_disjoint dis,sz,three];omega
    · simpa only [union_sdiff_cancel_right dis] using faces
  · exact fun _ hs=>sdiff_union_of_subset (mem_filter.mp hs).2.1
  · intro K hs
    have sub:= (mem_powersetCard.mp (mem_filter.mp hs).1).1
    exact union_sdiff_cancel_right (disjoint_left.mpr (fun _ x y=>(mem_sdiff.mp (sub x)).2 y))

/-- In subtraction-free form, the new count plus twice the old polygons
through T equals the old count plus the number of eligible cores. -/
theorem count_change {p q : α ↪ Point} {M T : Finset α} {n : ℕ}
    (gp : General p M) (gq : General q M) (flip : SingleFlip p q M T) (three : T.card=3) (large : 4≤n) :
    polygonCount q M n + 2*containingCount p M T n = polygonCount p M n + eligibleCount p M T n := by
  classical
  let U := M.powersetCard n
  have cardAsSum (f : Finset α→Prop) [DecidablePred f] :
      (U.filter f).card = ∑S∈U,if f S then 1 else 0 := by rw [←sum_filter];simp
  suffices pointwise : ∀ S∈U,
      (if ConvexSet q S then 1 else 0) + 2*(if T⊆S ∧ ConvexSet p S then 1 else 0) =
        (if ConvexSet p S then 1 else 0) + (if T⊆S ∧ Eligible p (S\T) T then 1 else 0) by
    unfold polygonCount containingCount eligibleCount
    change (U.filter _).card + 2*(U.filter _).card = (U.filter _).card+(U.filter _).card
    rw [cardAsSum,cardAsSum,cardAsSum,cardAsSum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl pointwise
  intro S hS
  obtain ⟨sub,sz⟩:=mem_powersetCard.mp hS
  by_cases contains : T⊆S
  · have test := switch_set gp gq flip three sub contains (sz ▸ large)
    have yes : ConvexSet p S → Eligible p (S\T) T := fun h=>core_faces (by
      simpa only [sdiff_union_of_subset contains] using h)
    by_cases old : ConvexSet p S <;> by_cases faces : Eligible p (S\T) T <;> simp_all
  · have same := convex_unchanged flip sub contains
    by_cases old : ConvexSet p S <;> simp_all

/-- The count identity with the eligible (n−3)-cores enumerated directly. -/
theorem mutation_count {p q : α ↪ Point} {M T : Finset α} {n : ℕ}
    (gp : General p M) (gq : General q M) (flip : SingleFlip p q M T)
    (inside : T⊆M) (three : T.card=3) (large : 4≤n) :
    polygonCount q M n + 2*containingCount p M T n = polygonCount p M n + coreCount p M T n := by
  rw [←eligible_count_by_cores p inside three (by omega : 3≤n)]
  exact count_change gp gq flip three large

/-- In particular, if every previous n-gon was destroyed then the flip
triangle belonged to them all, and the eligible cores account for all of them. -/
theorem counts_at_loss {p q : α ↪ Point} {M T : Finset α} {n : ℕ}
    (gp : General p M) (gq : General q M) (flip : SingleFlip p q M T) (three : T.card=3) (large : 4≤n)
    (none : ∀S∈M.powersetCard n, ¬ConvexSet q S) :
    containingCount p M T n = polygonCount p M n ∧ eligibleCount p M T n = polygonCount p M n := by
  classical
  have conditions := (no_new_polygons_iff gp gq flip three large).mp none
  have contained : ((M.powersetCard n).filter (fun S=>T⊆S ∧ ConvexSet p S)) =
      (M.powersetCard n).filter (ConvexSet p) := by
    ext S
    simp only [mem_filter]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,conditions.1 S h.1 h.2,h.2⟩⟩
  have zero : polygonCount q M n=0 := by
    unfold polygonCount
    rw [card_eq_zero,filter_eq_empty_iff]
    exact none
  have eq : containingCount p M T n = polygonCount p M n := congrArg Finset.card contained
  have total:=count_change gp gq flip three large
  exact ⟨eq,by omega⟩

end Sets
end E107MutationWall
#print axioms E107MutationWall.small_convex
#print axioms E107MutationWall.convex_unchanged
#print axioms E107MutationWall.eligible_unchanged
#print axioms E107MutationWall.switch_core
#print axioms E107MutationWall.switch_set
#print axioms E107MutationWall.no_new_polygons_iff
#print axioms E107MutationWall.count_change
#print axioms E107MutationWall.eligible_count_by_cores
#print axioms E107MutationWall.mutation_count
#print axioms E107MutationWall.counts_at_loss
