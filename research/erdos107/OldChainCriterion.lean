import ThinObserverCut
import OpposedTriples

/-! # An exact old-subset criterion at a two-block observer cut

With the specified angular orders and seed capacities, adjoining a subset
of the opposite vertices to the seed gives a convex seven exactly when
that subset contains a four-cup or a four-cap in its prescribed order.
-/
namespace E107OldChainCriterion
open Finset
open E107MutationSaturation (Point orient)
open E107ThinObserverCut E107OpposedTriples
noncomputable section

def HasSeven (S : Finset Point) : Prop :=
  ∃ H ⊆ S, H.card = 7 ∧ ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point)

def HasFourChain {m} (y : Fin m → Point) (A : Finset (Fin m)) : Prop :=
  ∃ f : Fin 4 ↪o Fin m, (∀ i, f i ∈ A) ∧ (Positive (y ∘ f) ∨ Positive ((y ∘ f) ∘ Fin.rev))

/-- Any finite number of observers is allowed. Rays at the two seed
blocks give opposite orders on the same observer labels. -/
structure TwoBlocks {n m} (seed : Fin n → Point) (y : Fin m → Point) (cut : ℕ) : Prop where
  ordered : ∀ j, sees (y j) seed
  front : ∀ i, i.val < cut → sees (seed i) y
  back : ∀ i, cut ≤ i.val → sees (seed i) (y ∘ Fin.rev)
  leftTriple : ∃ e : Fin 3 ↪o Fin n, (∀ i, (e i).val < cut) ∧ Positive (seed ∘ e)
  rightTriple : ∃ e : Fin 3 ↪o Fin n, (∀ i, cut ≤ (e i).val) ∧ Positive (seed ∘ e)
  seedRegular : ∀ i j k, i < j → j < k → orient (seed i) (seed j) (seed k) ≠ 0
  oldRegular : ∀ i j k, i < j → j < k → orient (y i) (y j) (y k) ≠ 0
  seedAlone : ¬HasSeven (univ.image seed)
  noSix : ¬HasCup seed univ 6
  leftShort : ¬HasCup seed (leftBlock n cut) 4
  rightShort : ¬HasCup seed (rightBlock n cut) 4

private theorem swap (a b c : Point) : orient a b c = -orient a c b := by unfold orient;ring
private theorem reverse3 (a b c : Point) : orient c b a = -orient a b c := by unfold orient;ring
private theorem cycle (a b c : Point) : orient a b c = orient c a b := by unfold orient;ring

private theorem select_back {n m k} {seed : Fin n → Point} {y : Fin m → Point} {cut}
    (h : TwoBlocks seed y cut) {s} (right : cut ≤ s.val) (f : Fin k ↪o Fin m) :
    sees (seed s) ((y ∘ f) ∘ Fin.rev) := by
  intro i j ij
  have earlier := f.strictMono (Fin.rev_lt_rev.mpr ij)
  have res := h.back s right _ _ (Fin.rev_lt_rev.mpr earlier)
  simpa only [Function.comp_apply,Fin.rev_rev] using res

private theorem old_split {n m} {seed : Fin n → Point} {y : Fin m → Point} {cut}
    (h : TwoBlocks seed y cut) (A : Finset (Fin m)) : Separates (A.image y) seed cut := by
  intro z hz q hq ne l r hl hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  have diff : i ≠ j := fun eq => ne (congrArg y eq)
  have resolve {a b : Fin m} (ab : a<b) :
      0 < orient (y a) (y b) (seed l) ∧ orient (y a) (y b) (seed r) < 0 := by
    have first := h.front l hl a b ab
    have second := h.back r hr b.rev a.rev (Fin.rev_lt_rev.mpr ab)
    simp only [Function.comp_apply,Fin.rev_rev] at second
    rw [cycle (y a) (y b) (seed l),cycle (y a) (y b) (seed r),swap (seed r) (y a) (y b)]
    exact ⟨first,neg_neg_of_pos second⟩
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact mul_neg_of_pos_of_neg (resolve lt).1 (resolve lt).2
  · have sw (p : Point) : orient (y i) (y j) p = -orient (y j) (y i) p := by unfold orient;ring
    rw [sw,sw (seed r),neg_mul_neg]
    exact mul_neg_of_pos_of_neg (resolve gt).1 (resolve gt).2

private theorem joined_seven {S : Finset Point} {p : Fin 3 → Point} {s : Fin 4 → Point}
    (ps : ∀ i, p i ∈ S) (ss : ∀ i, s i ∈ S) (ind : ConvexIndependent ℝ (joined p s)) : HasSeven S := by
  classical
  let z := joined p s
  refine ⟨univ.image z,?_,?_,?_⟩
  · intro q hq; obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    induction i using Fin.addCases (m:=3) (n:=4)
    · simpa only [z,joined,Fin.addCases_left] using ps _
    · simpa only [z,joined,Fin.addCases_right] using ss _
  · rw [card_image_of_injective _ ind.injective]; rfl
  · have image : (↑(univ.image z) : Set Point) = Set.range z := by simp
    rw [image];exact ind.range

private theorem chain_gives_seven {n m} {seed : Fin n → Point} {y : Fin m → Point} {cut}
    (h : TwoBlocks seed y cut) {A : Finset (Fin m)} (chain : HasFourChain y A) :
    HasSeven (A.image y ∪ univ.image seed) := by
  obtain ⟨f,sub,up|down⟩ := chain
  · obtain ⟨e,left,triple⟩ := h.leftTriple
    apply joined_seven (S:=A.image y ∪ univ.image seed) (p:=seed ∘ e) (s:=y ∘ f)
      (fun i => mem_union_right _ (mem_image_of_mem seed (mem_univ (e i))))
      (fun i => mem_union_left _ (mem_image_of_mem y (sub i)))
    exact joined_convex _ _ triple up (fun k i j ij => h.ordered _ _ _ (e.strictMono ij))
      (fun i j k jk => h.front _ (left i) _ _ (f.strictMono jk))
  · obtain ⟨e,right,triple⟩ := h.rightTriple
    apply joined_seven (S:=A.image y ∪ univ.image seed) (p:=seed ∘ e) (s:=(y ∘ f) ∘ Fin.rev)
      (fun i => mem_union_right _ (mem_image_of_mem seed (mem_univ (e i))))
      (fun i => mem_union_left _ (mem_image_of_mem y (sub i.rev)))
    exact joined_convex _ _ triple down (fun k i j ij => h.ordered _ _ _ (e.strictMono ij))
      (fun i => select_back h (right i) f)

private theorem seven_gives_chain {n m} {seed : Fin n → Point} {y : Fin m → Point} {cut}
    (h : TwoBlocks seed y cut) {A : Finset (Fin m)} (size : 7 ≤ A.card) : HasFourChain y A := by
  classical
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq size
  let e := U.orderEmbOfFin sz
  obtain ⟨g,same⟩ := E107SkewWallBlocks.same_shift (fun i j k => 0 < orient (y (e i)) (y (e j)) (y (e k)))
  let f : Fin 4 ↪o Fin m := g.trans e
  let z := y ∘ f
  refine ⟨f,fun i => sub (U.orderEmbOfFin_mem sz (g i)),?_⟩
  change (0 < orient (z 0) (z 1) (z 2)) ↔ (0 < orient (z 1) (z 2) (z 3)) at same
  by_cases first : 0 < orient (z 0) (z 1) (z 2)
  · obtain ⟨w,left,_⟩ := h.leftTriple
    exact Or.inl (sequence_four (seed (w 0)) z
      (fun i j ij => h.front _ (left 0) _ _ (f.strictMono ij)) first (same.mp first))
  · obtain ⟨w,right,_⟩ := h.rightTriple
    have neg₁ := lt_of_le_of_ne (le_of_not_gt first) (h.oldRegular _ _ _
      (f.strictMono (by decide : (0:Fin 4)<1)) (f.strictMono (by decide : (1:Fin 4)<2)))
    have neg₂ := lt_of_le_of_ne (le_of_not_gt (mt same.mpr first)) (h.oldRegular _ _ _
      (f.strictMono (by decide : (1:Fin 4)<2)) (f.strictMono (by decide : (2:Fin 4)<3)))
    exact Or.inr (sequence_four _ _ (select_back h (right 0) f)
      ((reverse3 (z 1) (z 2) (z 3)).trans_gt (neg_pos.mpr neg₂))
      ((reverse3 (z 0) (z 1) (z 2)).trans_gt (neg_pos.mpr neg₁)))

private theorem from_eye {k} (z : Fin k → Point) (eye : Point) {H : Finset Point}
    (mem : ∀i, z i ∈ H) (inside : eye ∈ H) (angular : sees eye z)
    (reg : ∀ i j k, i<j → j<k → orient (z i) (z j) (z k) ≠ 0)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point)) : Positive z := by
  intro i j k ij jk
  have first := mul_pos (mul_pos (angular _ _ ij) (angular _ _ (ij.trans jk))) (angular _ _ jk)
  have prod := E107QuartetNecessity.nonnegative ind inside (mem i) (mem j) (mem k)
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left first).mp prod) (reg _ _ _ ij jk).symm

/-- A characterization for every subset of the old vertices, including
those containing fewer than seven labels. -/
theorem seven_iff_four {n m} {seed : Fin n → Point} {y : Fin m → Point} {cut}
    (h : TwoBlocks seed y cut) (A : Finset (Fin m)) :
    HasSeven (A.image y ∪ univ.image seed) ↔ HasFourChain y A := by
  classical
  refine ⟨?_, chain_gives_seven h⟩
  rintro ⟨H,cover,seven,ind⟩
  by_cases enough : 7 ≤ A.card
  · exact seven_gives_chain h enough
  have seen : (H ∩ A.image y).Nonempty := by
    by_contra none
    have inSeed : H ⊆ univ.image seed := by
      intro p hp
      rcases mem_union.mp (cover hp) with old|seed
      · exact (none ⟨p,mem_inter.mpr ⟨hp,old⟩⟩).elim
      · exact seed
    exact h.seedAlone ⟨H,inSeed,seven,ind⟩
  have ordered : OrderedFrom (A.image y) seed := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact h.ordered i
  have four := mixed_needs_four ordered (old_split h A) h.seedRegular ind cover seven seen h.noSix
    h.leftShort h.rightShort
  let T := A.filter fun i => y i ∈ H
  have image : H ∩ A.image y ⊆ T.image y := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hp).2
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,(mem_inter.mp hp).1⟩)
  have plenty : 4 ≤ T.card := four.trans ((card_le_card image).trans card_image_le)
  obtain ⟨U,us,sz⟩ := exists_subset_card_eq plenty
  let f := U.orderEmbOfFin sz
  have sel (i : Fin 4) := mem_filter.mp (us (U.orderEmbOfFin_mem sz i))
  refine ⟨f,fun i => (sel i).1,?_⟩
  have outside : ¬ H ⊆ A.image y := by
    intro sub
    have count := (card_le_card sub).trans card_image_le
    omega
  obtain ⟨z,zh,rest⟩ := not_subset.mp outside
  obtain ⟨s,_,rfl⟩ := mem_image.mp ((mem_union.mp (cover zh)).resolve_left rest)
  have reg (i j k : Fin 4) (ij : i<j) (jk : j<k) := h.oldRegular _ _ _ (f.strictMono ij) (f.strictMono jk)
  by_cases left : s.val < cut
  · exact Or.inl (from_eye _ _ (fun i => (sel i).2) zh
      (fun i j ij => h.front s left _ _ (f.strictMono ij)) reg ind)
  · apply Or.inr (from_eye _ _ (fun i => (sel i.rev).2) zh (select_back h (le_of_not_gt left) f) ?_ ind)
    intro i j k ij jk
    change orient (y (f i.rev)) (y (f j.rev)) (y (f k.rev)) ≠ 0
    rw [reverse3]
    exact neg_ne_zero.mpr (reg _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij))

#print axioms seven_iff_four
end
end E107OldChainCriterion
