import SkewWallFan

/-! # Three sharp lower examples for two reversed angular blocks

The coordinates are integral. A binary tree records each separation into
two groups. At each cut two vertices from the left and one from the right
turn negatively, while one from the left and two from the right turn
positively. This bounds cups, caps and convex subsets simultaneously.
-/

namespace E107SkewWallObstructions
open Finset E107AdjacentHull E107EdgeChainChart E107SkewWallFan

private def CupOn (p : ℕ → Point) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → 0 ≤ area (p i) (p j) (p k)

private def CapOn (p : ℕ → Point) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → area (p i) (p j) (p k) ≤ 0

private def PolyOn (p : ℕ → Point) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, 0 ≤ four (p i) (p j) (p k) (p l)

private structure Limits where
  cup : ℕ
  cap : ℕ
  poly : ℕ

private def joined (l r : Limits) : Limits :=
  ⟨max l.cup (r.cup+1), max (l.cap+1) r.cap, max (max l.poly r.poly) (l.cap+r.cup)⟩

private def Bounds (p : ℕ → Point) (T : Finset ℕ) (b : Limits) : Prop :=
  ∀ S ⊆ T, (CupOn p S → S.card ≤ b.cup) ∧ (CapOn p S → S.card ≤ b.cap) ∧
    (PolyOn p S → S.card ≤ b.poly)

private abbrev Mixed (p : ℕ → Point) (L R : Finset ℕ) :=
  (∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ R, i < j → area (p i) (p j) (p k) < 0) ∧
  (∀ i ∈ L, ∀ j ∈ R, ∀ k ∈ R, j < k → 0 < area (p i) (p j) (p k))

private theorem join_bounds {p : ℕ → Point} {L R : Finset ℕ} {l r : Limits}
    (left : Bounds p L l) (right : Bounds p R r) (ord : ∀ i ∈ L, ∀ j ∈ R, i < j)
    (mixed : Mixed p L R) : Bounds p (L ∪ R) (joined l r) := by
  intro S sub
  let A := S ∩ L
  let B := S ∩ R
  have am {i} (h : i ∈ A) := mem_inter.mp h
  have bm {i} (h : i ∈ B) := mem_inter.mp h
  have eq : A ∪ B = S := by
    ext i
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · exact (am h).1
      · exact (bm h).1
    · intro h
      rcases mem_union.mp (sub h) with hi|hi
      · exact mem_union_left _ (mem_inter.mpr ⟨h,hi⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h,hi⟩)
  have dis : Disjoint A B := disjoint_left.mpr fun i h g => (ord i (am h).2 i (bm g).2).false
  have size : S.card = A.card + B.card := eq ▸ card_union_of_disjoint dis
  have LA := left A inter_subset_right
  have RB := right B inter_subset_right
  dsimp only [joined]
  by_cases neA : A.Nonempty
  · by_cases neB : B.Nonempty
    · obtain ⟨u,hu⟩ := neA
      obtain ⟨v,hv⟩ := neB
      have cu (h : CupOn p S) : S.card ≤ max l.cup (r.cup+1) := by
        have small : A.card ≤ 1 := by
          apply card_le_one.mpr
          intro i hi j hj
          have bad {x y} (hx : x ∈ A) (hy : y ∈ A) (xy : x < y) : False :=
            (mixed.1 x (am hx).2 y (am hy).2 v (bm hv).2 xy).not_ge
              (h x (am hx).1 y (am hy).1 v (bm hv).1 xy (ord _ (am hy).2 _ (bm hv).2))
          rcases lt_trichotomy i j with ij|ij|ji
          · exact (bad hi hj ij).elim
          · exact ij
          · exact (bad hj hi ji).elim
        have cr := RB.1 (fun i hi j hj k hk => h i (bm hi).1 j (bm hj).1 k (bm hk).1)
        omega
      have ca (h : CapOn p S) : S.card ≤ max (l.cap+1) r.cap := by
        have small : B.card ≤ 1 := by
          apply card_le_one.mpr
          intro i hi j hj
          have bad {x y} (hx : x ∈ B) (hy : y ∈ B) (xy : x < y) : False :=
            (mixed.2 u (am hu).2 x (bm hx).2 y (bm hy).2 xy).not_ge
              (h u (am hu).1 x (bm hx).1 y (bm hy).1 (ord _ (am hu).2 _ (bm hx).2) xy)
          rcases lt_trichotomy i j with ij|ij|ji
          · exact (bad hi hj ij).elim
          · exact ij
          · exact (bad hj hi ji).elim
        have cl := LA.2.1 (fun i hi j hj k hk => h i (am hi).1 j (am hj).1 k (am hk).1)
        omega
      refine ⟨cu,ca,fun h => ?_⟩
      have cap : CapOn p A := by
        intro i hi j hj k hk ij jk
        have g := h i (am hi).1 j (am hj).1 k (am hk).1 v (bm hv).1
        have neg := mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (mixed.1 _ (am hi).2 _ (am hj).2 _ (bm hv).2 ij)
            (mixed.1 _ (am hi).2 _ (am hk).2 _ (bm hv).2 (ij.trans jk)))
          (mixed.1 _ (am hj).2 _ (am hk).2 _ (bm hv).2 jk)
        unfold four at g
        simp only [mul_assoc] at neg g
        exact le_of_not_gt fun pos => g.not_gt (mul_neg_of_pos_of_neg pos neg)
      have cup : CupOn p B := by
        intro i hi j hj k hk ij jk
        have g := h u (am hu).1 i (bm hi).1 j (bm hj).1 k (bm hk).1
        exact (mul_nonneg_iff_of_pos_left (mul_pos (mul_pos
          (mixed.2 _ (am hu).2 _ (bm hi).2 _ (bm hj).2 ij)
          (mixed.2 _ (am hu).2 _ (bm hi).2 _ (bm hk).2 (ij.trans jk)))
          (mixed.2 _ (am hu).2 _ (bm hj).2 _ (bm hk).2 jk))).mp g
      have cl := LA.2.1 cap
      have cr := RB.1 cup
      omega
    · have same : A = S := by simpa [not_nonempty_iff_eq_empty.mp neB] using eq
      rw [same] at LA
      exact ⟨fun h => (LA.1 h).trans (by omega),fun h => (LA.2.1 h).trans (by omega),
        fun h => (LA.2.2 h).trans (by omega)⟩
  · have same : B = S := by simpa [not_nonempty_iff_eq_empty.mp neA] using eq
    rw [same] at RB
    exact ⟨fun h => (RB.1 h).trans (by omega),fun h => (RB.2.1 h).trans (by omega),
      fun h => (RB.2.2 h).trans (by omega)⟩

private inductive Tree where
  | leaf
  | cut (l r : Tree)

private def size : Tree → ℕ
  | .leaf => 1
  | .cut l r => size l + size r

private def bounds : Tree → Limits
  | .leaf => ⟨1,1,1⟩
  | .cut l r => joined (bounds l) (bounds r)

private def span (z : ℕ) (t : Tree) := Ico z (z+size t)

private def verified (p : ℕ → Point) : Tree → ℕ → Bool
  | .leaf, _ => true
  | .cut l r, z => decide (Mixed p (span z l) (span (z+size l) r)) &&
      verified p l z && verified p r (z+size l)

private theorem sound (p : ℕ → Point) (t : Tree) (z : ℕ) (ok : verified p t z = true) :
    Bounds p (span z t) (bounds t) := by
  induction t generalizing z with
  | leaf =>
    intro S sub
    have h := card_le_card sub
    simp [span,size] at h
    exact ⟨fun _ => h,fun _ => h,fun _ => h⟩
  | cut l r ihl ihr =>
    simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : span z (.cut l r) = span z l ∪ span (z+size l) r := by
      ext i
      simp only [span,size,mem_union,mem_Ico]
      omega
    rw [eq]
    apply join_bounds (ihl z ok.1.2) (ihr _ ok.2) _ ok.1.1
    intro i hi j hj
    exact (mem_Ico.mp hi).2.trans_le (mem_Ico.mp hj).1

private abbrev Setup {m r} (a c : Point) (p : Fin m → Point) (q : Fin r → Point) :=
  a ≠ c ∧ (∀ i, 0 < area a c (p i)) ∧ (∀ j, 0 < area a c (q j)) ∧
  E107ChainForcing.Angular a p ∧ E107ChainForcing.Angular c p ∧
  E107ChainForcing.Angular a q ∧ E107ChainForcing.Angular c q ∧
  (∀ i j, 0 < area a (p i) (q j)) ∧ (∀ i j, 0 < area c (q j) (p i))

private theorem counterexample (l r : Tree) (d : ℕ → Point) (a c : Point)
    (ok : verified d (.cut l r) 0 = true)
    (short : (bounds l).cup < 4) (small : (bounds (.cut l r)).poly < 7)
    (position : Setup a c (fun i : Fin (size l) => d i.val) (fun j : Fin (size r) => d (size l+j.val))) :
    ¬ BlockForces (size l) (size r) 7 := by
  intro force
  let p := fun i : Fin (size l) => d i.val
  let q := fun j : Fin (size r) => d (size l+j.val)
  obtain ⟨ac,hp,hq,ap,cp,aq,cq,left,right⟩ := position
  obtain ⟨f,_,poly,_⟩ | ⟨H,sub,sz,poly⟩ := force (p := p) (q := q) ac hp hq ap cp aq cq left right
  · have turn := (polygon_iff_turns (fun i => hp (f i)) (fun i j lt => ap _ _ (f.strictMono lt))
      (fun i j lt => cp _ _ (f.strictMono lt))).mp poly
    let g := fun i : Fin 4 => (f i).val
    let S := univ.image g
    have inj : Function.Injective g := fun _ _ eq => f.injective (Fin.ext eq)
    have card : S.card = 4 := by simp [S,card_image_of_injective _ inj]
    have inside : S ⊆ span 0 l := by
      intro i hi
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      exact mem_Ico.mpr ⟨Nat.zero_le _,by simp [g]⟩
    have cup : CupOn d S := by
      intro i hi j hj k hk ij jk
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      obtain ⟨w,_,rfl⟩ := mem_image.mp hk
      exact turn u v w (f.strictMono.lt_iff_lt.mp (show f u < f v from ij))
        (f.strictMono.lt_iff_lt.mp (show f v < f w from jk))
    have parts := ok
    simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at parts
    have bound := (sound d l 0 parts.1.2 S inside).1 cup
    omega
  · let T := span 0 (.cut l r)
    have leftMem (i : Fin (size l)) : i.val ∈ T := by
      apply mem_Ico.mpr
      exact ⟨Nat.zero_le _,by simp only [size,Nat.zero_add]; omega⟩
    have rightMem (j : Fin (size r)) : size l+j.val ∈ T := by
      apply mem_Ico.mpr
      exact ⟨Nat.zero_le _,by simp only [size,Nat.zero_add]; omega⟩
    have allMem : points p ∪ points q ⊆ T.image d := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨i.val,leftMem i,rfl⟩
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨size l+j.val,rightMem j,rfl⟩
    let S := T.filter (fun i => d i ∈ H)
    have cover : H ⊆ S.image d := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (allMem (sub hx))
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    have enough := (card_le_card cover).trans card_image_le
    have mem {i} (h : i ∈ S) : d i ∈ H := (mem_filter.mp h).2
    have bound := (sound d (.cut l r) 0 ok S (filter_subset _ _)).2.2
      (fun i hi j hj k hk t ht => poly _ (mem hi) _ (mem hj) _ (mem hk) _ (mem ht))
    omega

-- A positive chain splits off its first point, a negative chain its last.
private def cupTree : ℕ → Tree
  | 0 => .leaf
  | n+1 => .cut .leaf (cupTree n)

private def capTree : ℕ → Tree
  | 0 => .leaf
  | n+1 => .cut (capTree n) .leaf

private def six : Tree := .cut (cupTree 2) (capTree 2)
private def ten : Tree := .cut six (capTree 3)
private def fifteen : Tree := .cut ten (capTree 4)
private def sixteen : Tree := .cut ten (capTree 5)

-- Each table lists the ordinates at abscissae 0,1,... . The last group is
-- lower than the first, and both groups are internally increasing.
private def drawing (heights : Array ℤ) (i : ℕ) : Point := (i, (heights[i]?.getD 0 : ℤ))

private def sixSixteen := drawing #[0,22,46,47,67,85,-26608,-24695,-22780,-20888,-18977,-17068,
  -15264,-13353,-11444,-9537,-9536,-7625,-5716,-3809,-1904,-1]
private def tenSix := drawing #[0,110,222,311,419,525,526,634,740,844,-26,-17,-10,-5,-2,-1]
private def fifteenOne := drawing #[0,889,1780,2648,3535,4420,5200,6087,6972,7855,7856,8743,
  9628,10511,11392,-1]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- A northwest six and a southeast sixteen can both avoid the wall alternative. -/
theorem six_by_sixteen : ¬ BlockForces 6 16 7 :=
  counterexample six sixteen sixSixteen (0,5664311048) (-5664311048,0)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- Ten northwest points and a southeast six still admit an avoiding configuration. -/
theorem ten_by_six : ¬ BlockForces 10 6 7 :=
  counterexample ten (capTree 5) tenSix (0,5712200) (-5712200,0)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- Fifteen northwest points and a southeast singleton can avoid both conclusions. -/
theorem fifteen_by_one : ¬ BlockForces 15 1 7 :=
  counterexample fifteen .leaf fifteenOne (0,1038403592) (-1038403592,0)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- A polygon containing one anchor must use a cup or a cap of inner
vertices. Opposite endpoint orders allow at most one inner vertex when
the polygon contains both anchors. -/
private theorem reversed_bounds (d : ℕ → Point) (T : Finset ℕ) (a c : Point)
    (limits : Bounds d T ⟨5,5,6⟩) (height : ∀ i ∈ T, 0 < area a c (d i))
    (orders : ∀ i ∈ T, ∀ j ∈ T, i < j → 0 < area a (d i) (d j) ∧ area c (d i) (d j) < 0)
    (S : Finset Point) (sub : S ⊆ insert a (insert c (T.image d))) (poly : E107AdjacentHull.Poly S) :
    S.card ≤ 6 ∧ (a ∈ S → c ∈ S → S.card ≤ 3) := by
  let U := T.filter (fun i => d i ∈ S)
  have um {i} (h : i ∈ U) := mem_filter.mp h
  have bound := limits U (filter_subset _ _)
  have cover {z} (h : z ∈ S) : z = a ∨ z = c ∨ z ∈ U.image d := by
    rcases mem_insert.mp (sub h) with eq|rest
    · exact Or.inl eq
    rcases mem_insert.mp rest with eq|rest
    · exact Or.inr (Or.inl eq)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp rest
    exact Or.inr (Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩))
  have anchorA (ha : a ∈ S) : U.card ≤ 5 := by
    apply bound.1
    intro i hi j hj k hk ij jk
    have g := poly a ha (d i) (um hi).2 (d j) (um hj).2 (d k) (um hk).2
    exact (mul_nonneg_iff_of_pos_left (mul_pos (mul_pos (orders _ (um hi).1 _ (um hj).1 ij).1
      (orders _ (um hi).1 _ (um hk).1 (ij.trans jk)).1) (orders _ (um hj).1 _ (um hk).1 jk).1)).mp g
  have anchorC (hc : c ∈ S) : U.card ≤ 5 := by
    apply bound.2.1
    intro i hi j hj k hk ij jk
    have g := poly c hc (d i) (um hi).2 (d j) (um hj).2 (d k) (um hk).2
    have neg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (orders _ (um hi).1 _ (um hj).1 ij).2
      (orders _ (um hi).1 _ (um hk).1 (ij.trans jk)).2) (orders _ (um hj).1 _ (um hk).1 jk).2
    exact le_of_not_gt fun pos => g.not_gt (mul_neg_of_neg_of_pos neg pos)
  have both (ha : a ∈ S) (hc : c ∈ S) : S.card ≤ 3 := by
    have bad {i j} (hi : i ∈ U) (hj : j ∈ U) (ij : i < j) : False := by
      have g := poly a ha c hc (d i) (um hi).2 (d j) (um hj).2
      have ⟨ordA,ordC⟩ := orders _ (um hi).1 _ (um hj).1 ij
      exact g.not_gt (mul_neg_of_pos_of_neg (mul_pos (mul_pos (height _ (um hi).1) (height _ (um hj).1)) ordA) ordC)
    have one : U.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      (lt_trichotomy i j).elim (fun h => (bad hi hj h).elim)
        (fun h => h.elim id (fun h => (bad hj hi h).elim))
    have whole : S ⊆ insert a (insert c (U.image d)) := by
      intro z hz
      simpa only [mem_insert] using cover hz
    have count := (card_le_card whole).trans (card_insert_le ..)
    have oneMore := card_insert_le c (U.image d)
    have vertices : (U.image d).card ≤ U.card := card_image_le
    omega
  refine ⟨?_,both⟩
  have vertices : (U.image d).card ≤ U.card := card_image_le
  by_cases ha : a ∈ S
  · by_cases hc : c ∈ S
    · exact (both ha hc).trans (by decide)
    · have h : S ⊆ insert a (U.image d) := by
        intro z hz
        rcases cover hz with rfl|rfl|m
        · exact mem_insert_self ..
        · exact (hc hz).elim
        · exact mem_insert_of_mem m
      have := (card_le_card h).trans (card_insert_le ..)
      have := anchorA ha
      omega
  · by_cases hc : c ∈ S
    · have h : S ⊆ insert c (U.image d) := by
        intro z hz
        rcases cover hz with rfl|rfl|m
        · exact (ha hz).elim
        · exact mem_insert_self ..
        · exact mem_insert_of_mem m
      have := (card_le_card h).trans (card_insert_le ..)
      have := anchorC hc
      omega
    · have h : S ⊆ U.image d := by
        intro z hz
        rcases cover hz with rfl|rfl|m
        · exact (ha hz).elim
        · exact (hc hz).elim
        · exact m
      have sixInner := bound.2.2 (fun i hi j hj k hk l hl =>
        poly _ (um hi).2 _ (um hj).2 _ (um hk).2 _ (um hl).2)
      exact (card_le_card h).trans (vertices.trans sixInner)

private def thirty : Tree := .cut (cupTree 4) (.cut (.cut (cupTree 3) six) fifteen)

private def reversedDrawing := drawing #[0,-8,-12,-14,-15,-524288,-524292,-524294,-524295,
  -524416,-524418,-524419,-524432,-524433,-524436,-557056,-557058,-557059,-557072,-557073,
  -557076,-557184,-557185,-557188,-557192,-558080,-558081,-558084,-558088,-558096]

/-- The thirty non-anchor vertices of the reversed-side example. -/
def thirtyPoint (i : Fin 30) : Point := reversedDrawing i.val

/-- A 32-point general-position example has thirty points on one side of
the anchor line in mutually reversed angular orders. No convex subset has
seven vertices, and none with both anchors has four. -/
theorem thirty_reversed : ∃ a c : Point, ∃ p : Fin 30 → Point, a ≠ c ∧
    (∀ i, 0 < area a c (p i)) ∧
    (∀ i j, i < j → 0 < area a (p i) (p j) ∧ area c (p i) (p j) < 0) ∧
    let M := insert a (insert c (points p))
    M.card = 32 ∧ GP M ∧ ∀ S ⊆ M, E107AdjacentHull.Poly S →
      S.card ≤ 6 ∧ (a ∈ S → c ∈ S → S.card ≤ 3) := by
  let a : Point := (0,2491778091272)
  let c : Point := (-2491778091272,0)
  let p := thirtyPoint
  let T := span 0 thirty
  have limits : Bounds reversedDrawing T ⟨5,5,6⟩ :=
    sound reversedDrawing thirty 0 (by decide +kernel)
  have height : ∀ i ∈ T, 0 < area a c (reversedDrawing i) := by decide +kernel
  have orders : ∀ i ∈ T, ∀ j ∈ T, i < j →
      0 < area a (reversedDrawing i) (reversedDrawing j) ∧ area c (reversedDrawing i) (reversedDrawing j) < 0 := by
    decide +kernel
  have hm (i : Fin 30) : i.val ∈ T := mem_Ico.mpr ⟨Nat.zero_le _,i.isLt⟩
  have image_eq : T.image reversedDrawing = points p := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨⟨i,(mem_Ico.mp hi).2⟩,mem_univ _,rfl⟩
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨i.val,hm i,rfl⟩
  refine ⟨a,c,p,by decide,fun i => height i.val (hm i),
    fun i j ij => orders i.val (hm i) j.val (hm j) ij,?_,?_,?_⟩
  · exact card_with_edge (by decide : a ≠ c) (fun i => height i.val (hm i))
      (fun i j ij => (orders i.val (hm i) j.val (hm j) ij).1)
  · unfold GP
    decide +kernel
  · intro S sub poly
    rw [← image_eq] at sub
    exact reversed_bounds reversedDrawing T a c limits height orders S sub poly

#print axioms six_by_sixteen
#print axioms ten_by_six
#print axioms fifteen_by_one
#print axioms thirty_reversed
end E107SkewWallObstructions
