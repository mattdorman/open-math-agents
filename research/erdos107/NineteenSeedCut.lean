import PentagonCut
import OppositePairLines

/-! # Eleven observers suffice for a seed with two opposite views

The nineteen seed vertices can be partitioned into two classes. Every old
observer sees the same order within each class. The two classes see the
old observers in forward and reverse order, respectively. No relative
angular comparisons between the two seed classes are used.
-/
namespace E107NineteenSeedCut

open Finset E107AdjacentHull E107EdgeChainChart E107SkewWallBlocks
open E107ChainForcing (Angular StrictCap)
open E107OppositePairLines (Seven)
open scoped Classical

def reverse {n} (p : Fin n → Point) := p ∘ Fin.rev

private theorem reverse_reverse {n} (p : Fin n → Point) : reverse (reverse p) = p := by
  funext i
  simp [reverse]

private theorem reverse_points {n} (p : Fin n → Point) : points (reverse p) = points p := by
  ext z
  simp only [points,reverse,mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨i.rev,h⟩,fun ⟨i,h⟩ => ⟨i.rev,by simpa using h⟩⟩

structure Views {n m} (p : Fin n → Point) (y : Fin m → Point) : Prop where
  rays : ∀ k, Angular (y k) p
  eyes : ∀ i, Angular (p i) y

private theorem Views.select {n m k l} {p : Fin n → Point} {y : Fin m → Point}
    (h : Views p y) (e : Fin k → Fin n) (f : Fin l → Fin m) (se : StrictMono e) (sf : StrictMono f) :
    Views (p ∘ e) (y ∘ f) :=
  ⟨fun j _ _ lt => h.rays (f j) _ _ (se lt),fun i _ _ lt => h.eyes (e i) _ _ (sf lt)⟩

private theorem Views.select_cap {n m k} {p : Fin n → Point} {y : Fin m → Point}
    (h : Views p (reverse y)) (f : Fin k ↪o Fin m) : Views p (reverse (y ∘ f)) := by
  constructor
  · intro i j l jl
    simpa [reverse] using h.rays (f i.rev).rev j l jl
  · intro i j l jl
    have lt := Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr jl))
    simpa [reverse] using h.eyes i _ _ lt

private theorem cap_turns {n} {p : Fin n → Point} (h : StrictCap p) : Turns (reverse p) := by
  intro i j k ij jk
  have n := h _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
  change 0 ≤ area (p i.rev) (p j.rev) (p k.rev)
  rw [show area (p i.rev) (p j.rev) (p k.rev) = -area (p k.rev) (p j.rev) (p i.rev) by unfold area; ring]
  exact neg_nonneg.mpr n.le

private theorem joined {m n : ℕ} {p : Fin m → Point} {y : Fin n → Point} {M : Finset Point}
    (two : 2 ≤ m) (one : 0<n) (sum : m+n=7) (v : Views p y)
    (seed : ∀ i j k, i<j → j<k → 0 < area (p i) (p j) (p k)) (old : Turns y)
    (ps : points p ⊆ M) (ys : points y ⊆ M) : Seven M := by
  let zero : Fin m := ⟨0,by omega⟩
  let last : Fin m := ⟨m-1,by omega⟩
  have dis : Disjoint (points p) (points y) := by
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨k,_,eq⟩ := mem_image.mp b
    by_cases lt : i < last
    · have pos := v.rays k _ _ lt
      rw [eq] at pos
      simp [area] at pos
    · have iz : zero < i := by change 0 < i.val; change ¬i.val < m-1 at lt; omega
      have pos := v.rays k _ _ iz
      rw [eq] at pos
      simp [area] at pos
  refine ⟨_,union_subset ps ys,?_,E107PentagonCut.cup_join seed ?_ v.eyes old⟩
  · rw [card_union_of_disjoint dis,E107ChainForcing.size_of_angular (v.rays ⟨0,one⟩),
      E107ChainForcing.size_of_angular (v.eyes zero),sum]
  · intro i j k ij
    rw [show area (p i) (p j) (y k) = area (y k) (p i) (p j) by unfold area;ring]
    exact v.rays _ _ _ ij

private theorem no_positive_triple {p : Fin 7 → Point} {M : Finset Point} {a : Point}
    (rays : Angular a p) (sub : points p ⊆ M)
    (no : ¬∃i j k : Fin 7, i<j ∧ j<k ∧ 0 < area (p i) (p j) (p k)) : Seven M := by
  have turns : Turns (reverse p) := by
    intro i j k ij jk
    have non : area (p k.rev) (p j.rev) (p i.rev) ≤ 0 := le_of_not_gt (fun pos =>
      no ⟨_,_,_,Fin.rev_lt_rev.mpr jk,Fin.rev_lt_rev.mpr ij,pos⟩)
    change 0 ≤ area (p i.rev) (p j.rev) (p k.rev)
    rw [show area (p i.rev) (p j.rev) (p k.rev) = -area (p k.rev) (p j.rev) (p i.rev) by unfold area;ring]
    exact neg_nonneg.mpr non
  exact ⟨points p,sub,E107ChainForcing.size_of_angular rays,reverse_points p ▸ convex_of_turns _ turns⟩

private def triple {n} (i j k : Fin n) (ij : i<j) (jk : j<k) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i,j,k] (Fin.strictMono_iff_lt_succ.mpr (by
    intro a; fin_cases a <;> first | exact ij | exact jk))

private theorem triple_turn {n} {p : Fin n → Point} {a b c : Fin n} (ab : a<b) (bc : b<c)
    (up : 0 < area (p a) (p b) (p c)) :
    let e := triple a b c ab bc
    ∀ i j k, i<j → j<k → 0 < area (p (e i)) (p (e j)) (p (e k)) := by
  intro e i j k ij jk
  have hi : i=0 := by omega
  have hj : j=1 := by omega
  have hk : k=2 := by omega
  subst i;subst j;subst k
  exact up

/-- Seven vertices in one class supply a rising triple or already contain
seven in convex position. A pair in the opposite class handles a five-cap. -/
theorem seven_pair_eleven {p : Fin 7 → Point} {q : Fin 2 → Point} {y : Fin 11 → Point} {M : Finset Point}
    (fwd : Views p y) (back : Views q (reverse y))
    (ps : points p ⊆ M) (qs : points q ⊆ M) (ys : points y ⊆ M) : Seven M := by
  by_cases up : ∃ i j k : Fin 7, i<j ∧ j<k ∧ 0 < area (p i) (p j) (p k)
  · obtain ⟨a,b,c,ab,bc,turn⟩ := up
    let e := triple a b c ab bc
    rcases E107SkewWallFan.four_or_cap 1 (fwd.eyes 0) with ⟨f,cup⟩ | ⟨f,cap⟩
    · have h := fwd.select e f e.strictMono f.strictMono
      exact joined (by decide) (by decide) (by decide) h (triple_turn ab bc turn)
        ((turns_iff_consecutive (h.eyes 0)).mpr cup) ((subpoints _ e).trans ps) ((subpoints _ f).trans ys)
    · apply joined (by decide) (by decide) (by decide) (back.select_cap f)
      · intro i j k ij jk; omega
      · exact cap_turns cap
      · exact qs
      · rw [reverse_points]; exact (subpoints _ f).trans ys
  · exact no_positive_triple (fwd.rays 0) ps up

/-- Seventeen in one viewing class suffice even when the other class is empty. -/
theorem seventeen_seven {p : Fin 17 → Point} {y : Fin 7 → Point} {M : Finset Point}
    (gp : GP M) (v : Views p y) (ps : points p ⊆ M) (ys : points y ⊆ M) : Seven M := by
  have geom : GP (points p) := fun _ ha _ hb _ hc => gp _ (ps ha) _ (ps hb) _ (ps hc)
  obtain ⟨f,h⟩ | ⟨f,h⟩ := E107SeventeenWallBridge.angular_alternative (v.rays 0) geom
  · have w := v.select f id f.strictMono strictMono_id
    obtain ⟨H,sub,size,poly⟩ := E107OppositePairLines.four_and_seven h w.rays w.eyes
    exact ⟨H,sub.trans (union_subset ((subpoints _ f).trans ps) ys),size,poly⟩
  · exact ⟨_,(subpoints _ f).trans ps,E107ChainForcing.size_of_angular (fun _ _ h => v.rays 0 _ _ (f.strictMono h)),h⟩

/-- Seventeen vertices in one class and two in the opposite class need only
five observers. A four-cup in the seventeen joins an old rising triple.
With no rising triple all five are a cap, which joins the opposite pair. -/
theorem seventeen_pair_five {p : Fin 17 → Point} {q : Fin 2 → Point} {y : Fin 5 → Point} {M : Finset Point}
    (gp : GP M) (fwd : Views p y) (back : Views q (reverse y))
    (ps : points p ⊆ M) (qs : points q ⊆ M) (ys : points y ⊆ M) : Seven M := by
  have geom : GP (points p) := fun _ ha _ hb _ hc => gp _ (ps ha) _ (ps hb) _ (ps hc)
  obtain ⟨f,cup⟩ | ⟨f,h⟩ := E107SeventeenWallBridge.angular_alternative (fwd.rays 0) geom
  · by_cases up : ∃ i j k : Fin 5, i<j ∧ j<k ∧ 0 < area (y i) (y j) (y k)
    · obtain ⟨a,b,c,ab,bc,turn⟩ := up
      let e := triple a b c ab bc
      have w := fwd.select f e f.strictMono e.strictMono
      exact joined (by decide) (by decide) (by decide) (Views.mk w.eyes w.rays)
        (triple_turn ab bc turn) cup ((subpoints _ e).trans ys) ((subpoints _ f).trans ps)
    · have old : Turns (reverse y) := by
        intro i j k ij jk
        have nonpos : area (y k.rev) (y j.rev) (y i.rev) ≤ 0 := le_of_not_gt
          (fun h => up ⟨_,_,_,Fin.rev_lt_rev.mpr jk,Fin.rev_lt_rev.mpr ij,h⟩)
        change 0 ≤ area (y i.rev) (y j.rev) (y k.rev)
        rw [show area (y i.rev) (y j.rev) (y k.rev) = -area (y k.rev) (y j.rev) (y i.rev) by unfold area; ring]
        exact neg_nonneg.mpr nonpos
      exact joined (by decide) (by decide) (by decide) back (fun i j k ij jk => by omega)
        old qs ((reverse_points y).symm ▸ ys)
  · exact ⟨_,(subpoints _ f).trans ps,E107ChainForcing.size_of_angular (fun _ _ lt => fwd.rays 0 _ _ (f.strictMono lt)),h⟩

/-- When both classes contain seven, each class can supply a positive
triple unless it already contains a convex seven. The old side supplies
either a four-cup or a four-cap. -/
theorem seven_each {p q y : Fin 7 → Point} {M : Finset Point}
    (fwd : Views p y) (back : Views q (reverse y))
    (ps : points p ⊆ M) (qs : points q ⊆ M) (ys : points y ⊆ M) : Seven M := by
  by_cases up : ∃ i j k : Fin 7, i<j ∧ j<k ∧ 0 < area (p i) (p j) (p k)
  · by_cases other : ∃ i j k : Fin 7, i<j ∧ j<k ∧ 0 < area (q i) (q j) (q k)
    · rcases E107SkewWallFan.four_four (fwd.eyes 0) with ⟨f,cup⟩ | ⟨f,cap⟩
      · obtain ⟨a,b,c,ab,bc,turn⟩ := up
        let e := triple a b c ab bc
        have h := fwd.select e f e.strictMono f.strictMono
        exact joined (by decide) (by decide) (by decide) h (triple_turn ab bc turn)
          ((turns_iff_consecutive (h.eyes 0)).mpr cup) ((subpoints _ e).trans ps) ((subpoints _ f).trans ys)
      · obtain ⟨a,b,c,ab,bc,turn⟩ := other
        let e := triple a b c ab bc
        have h := (back.select_cap f).select e id e.strictMono strictMono_id
        exact joined (by decide) (by decide) (by decide) h (triple_turn ab bc turn) (cap_turns cap)
          ((subpoints _ e).trans qs) ((reverse_points _).symm ▸ (subpoints _ f).trans ys)
    · exact no_positive_triple (back.rays 0) qs other
  · exact no_positive_triple (fwd.rays 0) ps up

/-- Each observer orders the rays within each seed class in the stated
seed order. The seed vertices see either the forward or the reversed
observer sequence according to their class. -/
structure RayClasses {F I : Type*} [Zero F] [LT F] {n m : ℕ}
    (D : I → I → I → F) (p : Fin n → I) (y : Fin m → I) (T : Finset (Fin n)) : Prop where
  rays : ∀ j i k, i<k → (i∈T ↔ k∈T) → 0 < D (y j) (p i) (p k)
  front : ∀i∈T, ∀ j k, j<k → 0 < D (p i) (y j) (y k)
  back : ∀i∈Tᶜ, ∀ j k, j<k → 0 < D (p i) (y k) (y j)

private theorem RayClasses.forward_view {n m l} {p : Fin n → Point} {y : Fin m → Point}
    {T : Finset (Fin n)} (h : RayClasses area p y T) (size : l ≤ T.card) :
    Views (p ∘ T.orderEmbOfCardLe size) y := by
  let e := T.orderEmbOfCardLe size
  have mem := T.orderEmbOfCardLe_mem size
  exact ⟨fun j a b lt => h.rays j _ _ (e.strictMono lt) (iff_of_true (mem a) (mem b)),
    fun i => h.front _ (mem i)⟩

private theorem RayClasses.backward_view {n m l} {p : Fin n → Point} {y : Fin m → Point}
    {T : Finset (Fin n)} (h : RayClasses area p y T) (size : l ≤ Tᶜ.card) :
    Views (p ∘ Tᶜ.orderEmbOfCardLe size) (reverse y) := by
  let e := Tᶜ.orderEmbOfCardLe size
  have mem := Tᶜ.orderEmbOfCardLe_mem size
  exact ⟨fun j a b lt => h.rays j.rev _ _ (e.strictMono lt)
    (iff_of_false (mem_compl.mp (mem a)) (mem_compl.mp (mem b))),
    fun i j k lt => h.back _ (mem i) _ _ (Fin.rev_lt_rev.mpr lt)⟩

/-- Eighteen or more seed labels fall into two forward/reverse classes. Every
observer need only agree on the order within each class. All class sizes
are allowed. -/
theorem eighteen_eleven {n : ℕ} (enough : 18 ≤ n) {p : Fin n → Point} {y : Fin 11 → Point} {M : Finset Point}
    (gp : GP M) (ps : points p ⊆ M) (ys : points y ⊆ M) {T : Finset (Fin n)}
    (h : RayClasses area p y T) : Seven M := by
  classical
  have sizes : T.card+Tᶜ.card=n := by rw [card_compl,Fintype.card_fin]; have := T.card_le_univ; simp at this; omega
  have edge {q : Fin 17 → Point} {z : Fin 11 → Point} (v : Views q z) (qin : points q ⊆ M) (zin : points z ⊆ M) :
      Seven M := by
    let take : Fin 7 → Fin 11 := Fin.castLE (by decide)
    have selected := v.select id take strictMono_id (fun _ _ lt => lt)
    exact seventeen_seven gp selected qin ((subpoints _ _).trans zin)
  by_cases large : 17≤T.card
  · exact edge (h.forward_view large) ((subpoints _ _).trans ps) ys
  by_cases other : 17≤Tᶜ.card
  · exact edge (h.backward_view other) ((subpoints _ _).trans ps) ((reverse_points y).symm ▸ ys)
  by_cases first : 7≤T.card
  · have two : 2≤Tᶜ.card := by omega
    exact seven_pair_eleven (h.forward_view first) (h.backward_view two)
      ((subpoints _ _).trans ps) ((subpoints _ _).trans ps) ys
  · have seven : 7≤Tᶜ.card := by omega
    have two : 2≤T.card := by omega
    have second : Views (p ∘ T.orderEmbOfCardLe two) (reverse (reverse y)) := by
      rw [reverse_reverse]
      exact h.forward_view two
    exact seven_pair_eleven (h.backward_view seven) second
      ((subpoints _ _).trans ps) ((subpoints _ _).trans ps) ((reverse_points y).symm ▸ ys)

/-- In particular a full two-anchor, seventeen-side seed admits any cut. -/
theorem nineteen_eleven {p : Fin 19 → Point} {y : Fin 11 → Point} {M : Finset Point}
    (gp : GP M) (ps : points p ⊆ M) (ys : points y ⊆ M) {T : Finset (Fin 19)}
    (h : RayClasses area p y T) : Seven M :=
  eighteen_eleven (by decide : 18≤19) gp ps ys h

/-- It suffices to find seven forward seeds and two backward seeds. Other
seed labels can be omitted altogether. -/
theorem class_eleven {n} {p : Fin n → Point} {y : Fin 11 → Point} {M : Finset Point}
    (ps : points p ⊆ M) (ys : points y ⊆ M) {T : Finset (Fin n)}
    (h : RayClasses area p y T) (big : 7 ≤ T.card) (other : 2 ≤ Tᶜ.card) : Seven M :=
  seven_pair_eleven (h.forward_view big) (h.backward_view other)
    ((subpoints _ _).trans ps) ((subpoints _ _).trans ps) ys

/-- With at least seventeen forward vertices and two backward vertices,
the uniform count of eleven improves to five. -/
theorem class_five {n} {p : Fin n → Point} {y : Fin 5 → Point} {M : Finset Point}
    (gp : GP M) (ps : points p ⊆ M) (ys : points y ⊆ M) {T : Finset (Fin n)}
    (h : RayClasses area p y T) (large : 17≤T.card) (small : 2≤Tᶜ.card) : Seven M :=
  seventeen_pair_five gp (h.forward_view large) (h.backward_view small)
    ((subpoints _ _).trans ps) ((subpoints _ _).trans ps) ys

/-- Seven observers suffice when both viewing classes have size at least seven. -/
theorem class_seven {n} {p : Fin n → Point} {y : Fin 7 → Point} {M : Finset Point}
    (ps : points p ⊆ M) (ys : points y ⊆ M) {T : Finset (Fin n)}
    (h : RayClasses area p y T) (big : 7≤T.card) (other : 7≤Tᶜ.card) : Seven M :=
  seven_each (h.forward_view big) (h.backward_view other)
    ((subpoints _ _).trans ps) ((subpoints _ _).trans ps) ys

#print axioms seven_pair_eleven
#print axioms seventeen_seven
#print axioms seventeen_pair_five
#print axioms eighteen_eleven
#print axioms nineteen_eleven
#print axioms class_eleven
#print axioms class_five
#print axioms class_seven
end E107NineteenSeedCut
