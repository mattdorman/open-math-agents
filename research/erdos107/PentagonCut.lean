import ObliqueWall
import SkewWallFan

/-! # A stationary pentagon and a common cut of its boundary

An ordered four-cup and its observer form a convex pentagon. Other vertices
extending the same boundary edge see the five pentagon vertices in the same
cyclic order. When their pair lines all separate the middle two observers,
eleven such vertices force a stationary heptagon. -/

namespace E107PentagonCut
open Finset E107AdjacentHull E107EdgeChainChart
open E107ChainForcing (Angular StrictCap)

private theorem cycle (a b c : Point) : area a b c = area b c a := by unfold area; ring
private theorem swap (a b c : Point) : area a b c = -area b a c := by unfold area; ring
private theorem reverse (a b c : Point) : area c b a = -area a b c := by unfold area; ring

/-- All five-point diagrams here use this determinant identity. Along three
rays in increasing angular order from y, the middle comparison with z
is a positive weighted combination of the two extreme comparisons. -/
private theorem bracket (y z u v w : Point) :
    area y u w * area v y z = area y v w * area u y z + area y u v * area w y z := by
  unfold area
  ring

private theorem extend_cut {m n} {w : Fin m → Point} {y : Fin n → Point}
    (beyond : ∀ i j k, i < j → 0 < area (w i) (w j) (y k))
    {s t : Fin m} (st : s < t) (pos : Angular (w s) y)
    (neg : ∀ i j, i < j → area (w t) (y i) (y j) < 0) :
    (∀ k, k ≤ s → Angular (w k) y) ∧
      ∀ k, t ≤ k → ∀ i j, i < j → area (w k) (y i) (y j) < 0 := by
  have ray (i j : Fin m) (k : Fin n) (lt : i < j) : 0 < area (y k) (w i) (w j) := by
    rw [cycle]
    exact beyond i j k lt
  constructor
  · intro k ks i j ij
    rcases ks.eq_or_lt with rfl|h
    · exact pos i j ij
    have eq := bracket (y i) (y j) (w k) (w s) (w t)
    have one := mul_pos (ray k t i (h.trans st)) (pos i j ij)
    have two := mul_neg_of_pos_of_neg (ray k s i h) (neg i j ij)
    exact (mul_pos_iff_of_pos_left (ray s t i st)).mp (by linarith only [one,two,eq])
  · intro k tk i j ij
    rcases tk.eq_or_lt with rfl|h
    · exact neg i j ij
    have eq := bracket (y i) (y j) (w s) (w t) (w k)
    have one := mul_neg_of_pos_of_neg (ray s k i (st.trans h)) (neg i j ij)
    have two := mul_pos (ray t k i h) (pos i j ij)
    have negative : area (y i) (w s) (w t) * area (w k) (y i) (y j) < 0 := by linarith only [one,two,eq]
    by_contra! bad
    exact (mul_nonneg (ray s t i st).le bad).not_gt negative

private theorem all_rev {n} (p : Fin n → Point) : points (p ∘ Fin.rev) = points p := by
  ext v
  simp only [points,mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨i.rev,h⟩,fun ⟨i,h⟩ => ⟨i.rev,by simpa using h⟩⟩

private theorem cup_join {m n} {w : Fin m → Point} {y : Fin n → Point}
    (frame : ∀ i j k, i<j → j<k → 0 < area (w i) (w j) (w k))
    (pair : ∀ i j k, i<j → 0 < area (w i) (w j) (y k))
    (views : ∀ i, Angular (w i) y) (cup : Turns y) : E107AdjacentHull.Poly (points w ∪ points y) := by
  rw [← all_rev w]
  refine E107SkewWallBlocks.cap_cup_union (p := w ∘ Fin.rev) (q := y) ?_ cup ?_ ?_
  · intro i j k ij jk
    change area (w i.rev) (w j.rev) (w k.rev) < 0
    rw [reverse (w k.rev) (w j.rev) (w i.rev)]
    exact neg_lt_zero.mpr (frame _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij))
  · intro i j k ij
    change area (w i.rev) (w j.rev) (y k) < 0
    rw [swap]
    exact neg_lt_zero.mpr (pair _ _ _ (Fin.rev_lt_rev.mpr ij))
  · intro i j k jk
    exact views i.rev j k jk

private theorem cap_join {m n} {w : Fin m → Point} {y : Fin n → Point}
    (frame : Turns w) (pair : ∀ i j k, i<j → 0 < area (w i) (w j) (y k))
    (views : ∀ k i j, i<j → area (w k) (y i) (y j) < 0) (cap : StrictCap y) :
    E107AdjacentHull.Poly (points w ∪ points y) := by
  rw [union_comm]
  exact E107SkewWallBlocks.cap_cup_union cap frame
    (fun i j k ij => (cycle _ _ _).symm ▸ ((cycle _ _ _).symm ▸ views k i j ij))
    (fun i j k jk => (cycle _ _ _).symm ▸ pair j k i jk)

private theorem card_merge {m n} {w : Fin m → Point} {y : Fin n → Point} {a b : Point}
    (dis : Disjoint (points w) (points y)) (ww : Angular a w) (yy : Angular b y) :
    (points w ∪ points y).card = m+n := by
  rw [card_union_of_disjoint dis,E107ChainForcing.size_of_angular ww,E107ChainForcing.size_of_angular yy]

/-- The balanced cut with three forward observers and two backward
observers. All five see each selected candidate beyond the same boundary
edge. Only the two angular orders at the cut need be checked. -/
theorem eleven_at_middle_edge {w : Fin 5 → Point} {y : Fin 11 → Point}
    (frame : ∀ i j k, i < j → j < k → 0 < area (w i) (w j) (w k))
    (beyond : ∀ i j k, i < j → 0 < area (w i) (w j) (y k))
    (pos : Angular (w 2) y) (neg : ∀ i j, i < j → area (w 3) (y i) (y j) < 0) :
    ∃ H ⊆ points w ∪ points y, H.card=7 ∧ E107AdjacentHull.Poly H := by
  obtain ⟨left,right⟩ := extend_cut beyond (show (2 : Fin 5) < 3 by decide) pos neg
  have obs : Angular (y 0) w := fun i j ij => (cycle _ _ _).symm ▸ beyond i j 0 ij
  have dis : Disjoint (points w) (points y) := by
    apply disjoint_left.mpr
    intro v hw hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    obtain ⟨k,_,eq⟩ := mem_image.mp hy
    by_cases h : i < 4
    · have bad := beyond i 4 k h; rw [eq] at bad; simp [area] at bad
    · have bad := beyond 0 i k (by omega); rw [eq] at bad; simp [area,mul_comm] at bad
  rcases E107SkewWallFan.four_or_cap 1 pos with ⟨f,cup⟩|⟨f,cap⟩
  · let g : Fin 3 → Fin 5 := Fin.castLE (by decide)
    have inc : StrictMono g := fun _ _ h => h
    have sel := E107SkewWallBlocks.subpoints w g
    have sub := E107SkewWallBlocks.subpoints y f
    let v := y ∘ f
    let u := w ∘ g
    have au : Angular (y 0) u := fun i j ij => obs _ _ (inc ij)
    have av : Angular (w 2) v := fun i j ij => pos _ _ (f.strictMono ij)
    refine ⟨points u ∪ points v,union_subset_union sel sub,
      card_merge ((dis.mono_left sel).mono_right sub) au av,?_⟩
    exact cup_join (fun i j k ij jk => frame _ _ _ (inc ij) (inc jk))
      (fun i j k ij => beyond _ _ (f k) (inc ij))
      (fun k i j ij => left (g k) (show k.val ≤ 2 by omega) _ _ (f.strictMono ij))
      ((turns_iff_consecutive av).mpr cup)
  · let g : Fin 2 → Fin 5 := Fin.natAdd 3
    have inc : StrictMono g := fun _ _ h => by change 3+_ < 3+_; omega
    have sel := E107SkewWallBlocks.subpoints w g
    have sub := E107SkewWallBlocks.subpoints y f
    let v := y ∘ f
    let u := w ∘ g
    have au : Angular (y 0) u := fun i j ij => obs _ _ (inc ij)
    have av : Angular (w 2) v := fun i j ij => pos _ _ (f.strictMono ij)
    refine ⟨points u ∪ points v,union_subset_union sel sub,
      card_merge ((dis.mono_left sel).mono_right sub) au av,?_⟩
    exact cap_join (fun i j k ij jk => (frame _ _ _ (inc ij) (inc jk)).le)
      (fun i j k ij => beyond _ _ (f k) (inc ij))
      (fun k i j ij => right (g k) (show 3 ≤ 3+k.val by omega) _ _ (f.strictMono ij)) cap

#print axioms eleven_at_middle_edge

/-- The four-cup and its observer form a strictly convex pentagon.
The two boundary tests put each old candidate beyond its closing edge. -/
private theorem sector_frame {n} {a c : Point} {p : Fin 4 → Point} {y : Fin n → Point}
    (height : ∀ i, 0 < area a c (p i)) (atA : Angular a p)
    (cup : ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k))
    (oldSide : ∀ k, area a c (y k) < 0)
    (first : ∀ k, 0 < area (y k) a (p 0)) (last : ∀ k, 0 < area (y k) (p 2) (p 3)) :
    let w : Fin 5 → Point := Fin.cons a p
    (∀ i j k, i < j → j < k → 0 < area (w i) (w j) (w k)) ∧
      ∀ i j k, i < j → 0 < area (w i) (w j) (y k) := by
  let w : Fin 5 → Point := Fin.cons a p
  have before (k i) : 0 < area (y k) a (p i) := by
    by_cases zero : i=0
    · exact zero ▸ first k
    have eq : area a c (p 0) * area (y k) a (p i) =
        area a c (p i) * area (y k) a (p 0) - area a c (y k) * area a (p 0) (p i) := by
      unfold area; ring
    apply (mul_pos_iff_of_pos_left (height 0)).mp
    exact eq ▸ sub_pos.mpr ((mul_neg_of_neg_of_pos (oldSide k)
      (atA 0 i (Fin.pos_iff_ne_zero.mpr zero))).trans (mul_pos (height i) (first k)))
  have views (k) : Angular (y k) p := by
    have eye : E107ObliqueWall.eye (y k) a (1:ℚ) = a := by simp [E107ObliqueWall.eye]
    have result := E107ObliqueWall.first_last (a := y k) (c := a) (t := (1:ℚ)) (p := p)
      (by decide) le_rfl (fun i => (before k i).le) (by rw [eye]; exact atA)
      (fun i j l ij jl => (cup _ _ _ ij jl).le) (atA 0 1 (by decide)) (last k)
    exact fun i j ij => (result i j ij).1
  have frame (i j k : Fin 5) (ij : i<j) (jk : j<k) : 0 < area (w i) (w j) (w k) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ ij).elim
      | succ j =>
        induction k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ jk).elim
        | succ k => exact atA _ _ (Fin.succ_lt_succ_iff.mp jk)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ ij).elim
      | succ j =>
        induction k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ jk).elim
        | succ k => exact cup _ _ _ (Fin.succ_lt_succ_iff.mp ij) (Fin.succ_lt_succ_iff.mp jk)
  have beyond (i j : Fin 5) (k) (ij : i<j) : 0 < area (w i) (w j) (y k) := by
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ij).elim
    | succ j =>
      induction i using Fin.cases with
      | zero => exact (cycle _ _ _) ▸ before k j
      | succ i => exact (cycle _ _ _) ▸ views k i j (Fin.succ_lt_succ_iff.mp ij)
  exact ⟨frame,beyond⟩

/-- A direct test for the right four-cup at a single swap. The cup begins
with the inverted pair and ends at the two right-flank vertices. An old
point in the sector passes two determinant tests, one with the observer
and the start of the cup and one on its final secant. If eleven sector
points see the two middle cup vertices in opposite orders, they force seven. -/
theorem rooted_four_cup_cut {a c : Point} {p : Fin 4 → Point} {y : Fin 11 → Point}
    (height : ∀ i, 0 < area a c (p i)) (atA : Angular a p)
    (cup : ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k))
    (oldSide : ∀ k, area a c (y k) < 0)
    (first : ∀ k, 0 < area (y k) a (p 0)) (last : ∀ k, 0 < area (y k) (p 2) (p 3))
    (pos : Angular (p 1) y) (neg : ∀ i j, i < j → area (p 2) (y i) (y j) < 0) :
    ∃ H ⊆ insert a (points p) ∪ points y, H.card=7 ∧ E107AdjacentHull.Poly H := by
  let w : Fin 5 → Point := Fin.cons a p
  obtain ⟨frame,beyond⟩ := sector_frame height atA cup oldSide first last
  obtain ⟨H,sub,size,poly⟩ := eleven_at_middle_edge frame beyond (show Angular (w 2) y from pos)
    (show ∀ i j, i < j → area (w 3) (y i) (y j) < 0 from neg)
  have all : points w ⊆ insert a (points p) := by
    intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    induction i using Fin.cases with
    | zero => exact mem_insert_self ..
    | succ i => exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
  exact ⟨H,sub.trans (union_subset_union all Subset.rfl),size,poly⟩

#print axioms rooted_four_cup_cut

/-- Four observers on one side of the common cut reduce the threshold to
six. A triple turning positively joins four observers, and a six-cap
joins the remaining observer. -/
theorem six_at_end_edge {w : Fin 5 → Point} {y : Fin 6 → Point}
    (frame : ∀ i j k, i < j → j < k → 0 < area (w i) (w j) (w k))
    (beyond : ∀ i j k, i < j → 0 < area (w i) (w j) (y k))
    (pos : Angular (w 3) y) (neg : ∀ i j, i < j → area (w 4) (y i) (y j) < 0) :
    ∃ H ⊆ points w ∪ points y, H.card=7 ∧ E107AdjacentHull.Poly H := by
  have obs : Angular (y 0) w := fun i j ij => (cycle _ _ _).symm ▸ beyond i j 0 ij
  have dis : Disjoint (points w) (points y) := by
    apply disjoint_left.mpr
    intro v hw hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    obtain ⟨k,_,eq⟩ := mem_image.mp hy
    by_cases h : i < 4
    · have bad := beyond i 4 k h; rw [eq] at bad; simp [area] at bad
    · have bad := beyond 0 i k (by omega); rw [eq] at bad; simp [area,mul_comm] at bad
  obtain ⟨left,_⟩ := extend_cut beyond (show (3 : Fin 5) < 4 by decide) pos neg
  by_cases rise : ∃ i j k, i < j ∧ j < k ∧ 0 ≤ area (y i) (y j) (y k)
  · obtain ⟨i,j,k,ij,jk,up⟩ := rise
    let f : Fin 3 → Fin 6 := ![i,j,k]
    have incF : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
      intro q; fin_cases q <;> first | exact ij | exact jk)
    let g : Fin 4 → Fin 5 := Fin.castLE (by decide)
    have incG : StrictMono g := fun _ _ h => h
    have sel := E107SkewWallBlocks.subpoints w g
    have sub := E107SkewWallBlocks.subpoints y f
    have cup : Turns (y ∘ f) := by
      intro x t z xt tz
      have hx : x=0 := by omega
      have ht : t=1 := by omega
      have hz : z=2 := by omega
      subst x; subst t; subst z; exact up
    have aw : Angular (y 0) (w ∘ g) := fun _ _ h => obs _ _ (incG h)
    have ay : Angular (w 3) (y ∘ f) := fun _ _ h => pos _ _ (incF h)
    exact ⟨points (w ∘ g) ∪ points (y ∘ f),union_subset_union sel sub,
      card_merge ((dis.mono_left sel).mono_right sub) aw ay,
      cup_join (fun _ _ _ xy yz => frame _ _ _ (incG xy) (incG yz))
        (fun _ _ k xy => beyond _ _ (f k) (incG xy))
        (fun j _ _ xy => left (g j) (show j.val ≤ 3 by omega) _ _ (incF xy)) cup⟩
  · have cap : StrictCap y := fun i j k ij jk => lt_of_not_ge (fun p => rise ⟨i,j,k,ij,jk,p⟩)
    let z : Fin 1 → Point := fun _ => w 4
    have subset : points z ⊆ points w := by
      intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem w (mem_univ 4)
    have eye : Angular (y 0) z := fun i j ij => by omega
    exact ⟨points z ∪ points y,union_subset_union subset Subset.rfl,
      card_merge (dis.mono_left subset) eye pos,
      cap_join (fun i j k ij jk => by omega) (fun i j k ij => by omega)
        (fun _ => neg) cap⟩

/-- Old candidates are listed in their angular order at the penultimate
cup vertex. Their rays at the final vertex occur in reverse. -/
structure EndSector {n : ℕ} (a c : Point) (p : Fin 4 → Point) (y : Fin n → Point) : Prop where
  height : ∀ i, 0 < area a c (p i)
  order : Angular a p
  cup : ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k)
  oldSide : ∀ k, area a c (y k) < 0
  first : ∀ k, 0 < area (y k) a (p 0)
  last : ∀ k, 0 < area (y k) (p 2) (p 3)
  pos : Angular (p 2) y
  neg : ∀ i j, i < j → area (p 3) (y i) (y j) < 0

theorem EndSector.six {n} {a c : Point} {p : Fin 4 → Point} {y : Fin n → Point}
    (sector : EndSector a c p y) (size : 6 ≤ n) :
    ∃ H ⊆ insert a (points p) ∪ points y, H.card=7 ∧ E107AdjacentHull.Poly H := by
  let f : Fin 6 → Fin n := Fin.castLE size
  have inc : StrictMono f := fun _ _ h => h
  obtain ⟨frame,beyond⟩ := sector_frame sector.height sector.order sector.cup
    (y := y ∘ f) (fun i => sector.oldSide (f i)) (fun i => sector.first (f i)) (fun i => sector.last (f i))
  let w : Fin 5 → Point := Fin.cons a p
  have positive : Angular (w 3) (y ∘ f) := fun _ _ h => sector.pos _ _ (inc h)
  have negative : ∀ i j, i < j → area (w 4) ((y ∘ f) i) ((y ∘ f) j) < 0 :=
    fun _ _ h => sector.neg _ _ (inc h)
  obtain ⟨H,sub,ct,poly⟩ := six_at_end_edge frame beyond positive negative
  have all : points w ⊆ insert a (points p) := by
    intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    induction i using Fin.cases with
    | zero => exact mem_insert_self ..
    | succ i => exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
  exact ⟨H,sub.trans (union_subset_union all (E107SkewWallBlocks.subpoints y f)),ct,poly⟩

/-- Continue the supporting line in the same direction past the second
observer. The signed height is identical in both endpoint frames. -/
def continuation (a c : Point) : Point := (2*c.1-a.1,2*c.2-a.2)

theorem continuation_height (a c x : Point) : area c (continuation a c) x = area a c x := by
  unfold area continuation
  ring

/-- If eleven old labels are accounted for by the two end sectors of the
opposing rooted four-cups, one sector supplies six and forces a stationary
heptagon. Thirteen old labels are available on a 33-point wall with exactly
seventeen replacement-side labels. -/
theorem two_end_sectors {m n} {a c : Point} {p q : Fin 4 → Point}
    {y : Fin m → Point} {z : Fin n → Point}
    (left : EndSector a c p y) (right : EndSector c (continuation a c) q z) (count : 11 ≤ m+n) :
    ∃ H ⊆ (insert a (points p) ∪ points y) ∪ (insert c (points q) ∪ points z),
      H.card=7 ∧ E107AdjacentHull.Poly H := by
  rcases (show 6 ≤ m ∨ 6 ≤ n by omega) with enough|enough
  · obtain ⟨H,sub,ct,poly⟩ := left.six enough
    exact ⟨H,sub.trans subset_union_left,ct,poly⟩
  · obtain ⟨H,sub,ct,poly⟩ := right.six enough
    exact ⟨H,sub.trans subset_union_right,ct,poly⟩

#print axioms six_at_end_edge
#print axioms EndSector.six
#print axioms two_end_sectors

/-- From each old point the six selected vertices occur in the indicated
angular order. The pair lines of the old points cross the cut between its
third and fourth vertices. -/
structure MiddleRayCut {m} (w : Fin 6 → Point) (y : Fin m → Point) : Prop where
  rays : ∀ k, Angular (y k) w
  first : Angular (w 2) y
  second : ∀ i j, i<j → area (w 3) (y i) (y j)<0

/-- A cut between two positive triples recruits three observers for each
alternative in the four-cup-or-four-cap theorem on seven old labels. -/
theorem MiddleRayCut.seven {m} {w : Fin 6 → Point} {y : Fin m → Point} (sector : MiddleRayCut w y)
    (positive : 0 < area (w 0) (w 1) (w 2)) (negativeGroup : 0 < area (w 3) (w 4) (w 5))
    (size : 7 ≤ m) : ∃ H ⊆ points w ∪ points y, H.card=7 ∧ E107AdjacentHull.Poly H := by
  let e : Fin 7 → Fin m := Fin.castLE size
  have inc : StrictMono e := fun _ _ h => h
  let v := y ∘ e
  have front : Angular (w 2) v := fun _ _ h => sector.first _ _ (inc h)
  have rays (i j : Fin 6) (k : Fin 7) (ij : i<j) : 0 < area (w i) (w j) (v k) :=
    (cycle _ _ _) ▸ sector.rays (e k) i j ij
  obtain ⟨left,right⟩ := extend_cut rays (show (2 : Fin 6)<3 by decide) front
    (fun i j h => sector.second _ _ (inc h))
  have dis : Disjoint (points w) (points v) := by
    apply disjoint_left.mpr
    intro z hw hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hw; obtain ⟨k,_,eq⟩ := mem_image.mp hv
    by_cases lt : i<5
    · have bad := rays i 5 k lt; rw [eq] at bad; simp [area] at bad
    · have bad := rays 0 i k (by omega); rw [eq] at bad; simp [area,mul_comm] at bad
  have triple {z : Fin 3 → Point} (h : 0<area (z 0) (z 1) (z 2)) :
      ∀ i j k, i<j → j<k → 0<area (z i) (z j) (z k) := by
    intro i j k ij jk
    have hi : i=0 := by omega
    have hj : j=1 := by omega
    have hk : k=2 := by omega
    subst i; subst j; subst k; exact h
  rcases E107SkewWallFan.four_four front with ⟨f,cup⟩|⟨f,cap⟩
  · let g : Fin 3 → Fin 6 := Fin.castLE (by decide)
    have ginc : StrictMono g := fun _ _ h => h
    have sel := E107SkewWallBlocks.subpoints w g
    have sub := E107SkewWallBlocks.subpoints v f
    have aw : Angular (v 0) (w ∘ g) := fun _ _ h => sector.rays _ _ _ (ginc h)
    have ay : Angular (w 2) (v ∘ f) := fun _ _ h => front _ _ (f.strictMono h)
    refine ⟨_,union_subset_union sel (sub.trans (E107SkewWallBlocks.subpoints y e)),
      card_merge ((dis.mono_left sel).mono_right sub) aw ay,?_⟩
    exact cup_join (triple (z := w ∘ g) positive) (fun _ _ k h => rays _ _ (f k) (ginc h))
      (fun k _ _ h => left (g k) (show k.val ≤ 2 by omega) _ _ (f.strictMono h))
      ((turns_iff_consecutive ay).mpr cup)
  · let g : Fin 3 → Fin 6 := Fin.natAdd 3
    have ginc : StrictMono g := fun _ _ h => by change 3+_ < 3+_; omega
    have sel := E107SkewWallBlocks.subpoints w g
    have sub := E107SkewWallBlocks.subpoints v f
    have aw : Angular (v 0) (w ∘ g) := fun _ _ h => sector.rays _ _ _ (ginc h)
    have ay : Angular (w 2) (v ∘ f) := fun _ _ h => front _ _ (f.strictMono h)
    refine ⟨_,union_subset_union sel (sub.trans (E107SkewWallBlocks.subpoints y e)),
      card_merge ((dis.mono_left sel).mono_right sub) aw ay,?_⟩
    exact cap_join (fun _ _ _ h k => (triple (z := w ∘ g) negativeGroup _ _ _ h k).le)
      (fun _ _ k h => rays _ _ (f k) (ginc h))
      (fun k _ _ h => right (g k) (show 3 ≤ 3+k.val by omega) _ _ (f.strictMono h)) cap

/-- The obstructed endpoint cups are (l,k,v,u) and (u,v,r,s).
Their outer triples provide both observer groups. Two possible ray orders
differ by moving u from first to last. If these two cuts together account
for thirteen old labels, seven stationary vertices exist. Their support
uses only the six listed replacement-side vertices and the old candidates. -/
theorem opposing_cups_thirteen {m n} {l k u v r s : Point} {y : Fin m → Point} {z : Fin n → Point}
    (leftCup : ∀ i j h : Fin 4, i < j → j < h → 0 < area (![l,k,v,u] i) (![l,k,v,u] j) (![l,k,v,u] h))
    (rightCup : ∀ i j h : Fin 4, i < j → j < h → 0 < area (![u,v,r,s] i) (![u,v,r,s] j) (![u,v,r,s] h))
    (one : MiddleRayCut ![u,l,k,v,r,s] y) (two : MiddleRayCut ![l,k,v,r,s,u] z) (count : 13 ≤ m+n) :
    ∃ H ⊆ ({l,k,u,v,r,s} : Finset Point) ∪ (points y ∪ points z), H.card=7 ∧ E107AdjacentHull.Poly H := by
  have cover {p : Fin 6 → Point} (ground : ∀ i, p i ∈ ({l,k,u,v,r,s} : Finset Point)) :
      points p ⊆ ({l,k,u,v,r,s} : Finset Point) := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact ground i
  rcases (show 7 ≤ m ∨ 7 ≤ n by omega) with enough|enough
  · have first : 0 < area u l k := (cycle u l k).symm ▸
      leftCup 0 1 3 (by decide) (by decide)
    have second : 0 < area v r s := rightCup 1 2 3 (by decide) (by decide)
    obtain ⟨H,sub,ct,poly⟩ := one.seven first second enough
    have inc := cover (p := ![u,l,k,v,r,s]) (by intro i; fin_cases i <;> simp)
    exact ⟨H,sub.trans (union_subset_union inc subset_union_left),ct,poly⟩
  · have first : 0 < area l k v := leftCup 0 1 2 (by decide) (by decide)
    have second : 0 < area r s u := (cycle u r s) ▸ rightCup 0 2 3 (by decide) (by decide)
    obtain ⟨H,sub,ct,poly⟩ := two.seven first second enough
    have inc := cover (p := ![l,k,v,r,s,u]) (by intro i; fin_cases i <;> simp)
    exact ⟨H,sub.trans (union_subset_union inc subset_union_right),ct,poly⟩

#print axioms MiddleRayCut.seven
#print axioms opposing_cups_thirteen
end E107PentagonCut
