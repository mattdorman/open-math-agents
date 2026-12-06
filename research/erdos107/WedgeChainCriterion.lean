import FiveWedgeFlanks

/-! # The exact three-cup or five-cap criterion for opposite blocks

The seed has a common ray order. Its first block can supply four consecutive
vertices of a convex seven and its last block can supply two. Observers are
seen in opposite orders at the two blocks. Under matching upper bounds on
the blocks and the whole seed, any observer subset supplies a seven exactly
when it contains a three-cup or a five-cap. In particular every five work.
-/
namespace E107WedgeChainCriterion
open Finset
open E107MutationSaturation (Point orient)
open E107OpposedTriples E107ThinObserverCut E107FiveWedgeFlanks
open E107OldChainCriterion (HasSeven)
noncomputable section

def HasThreeOrFive {m} (y : Fin m→Point) (A : Finset (Fin m)) : Prop :=
  (∃ f : Fin 3 ↪o Fin m, (∀ i, f i∈A) ∧ Positive (y ∘ f)) ∨
  ∃ f : Fin 5 ↪o Fin m, (∀ i, f i∈A) ∧ Positive ((y ∘ f) ∘ Fin.rev)

/-- The two block capacities are four and two. The size of either
population may vary. -/
structure FourTwo {n m} (seed : Fin n→Point) (y : Fin m→Point) (cut : ℕ) : Prop where
  ordered : ∀ j, sees (y j) seed
  front : ∀ i, i.val < cut → sees (seed i) y
  back : ∀ i, cut ≤ i.val → sees (seed i) (y ∘ Fin.rev)
  leftFour : ∃ e : Fin 4 ↪o Fin n, (∀ i, (e i).val < cut) ∧ Positive (seed ∘ e)
  rightPair : ∃ e : Fin 2 ↪o Fin n, ∀ i, cut ≤ (e i).val
  seedRegular : ∀ i j k, i<j → j<k → orient (seed i) (seed j) (seed k)≠0
  oldRegular : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0
  seedAlone : ¬HasSeven (univ.image seed)
  noSix : ¬HasCup seed univ 6
  leftShort : ¬HasCup seed (leftBlock n cut) 5
  rightShort : ¬HasCup seed (rightBlock n cut) 3

/-- Five observers always contain one of the two chains. -/
theorem chain_of_five {m} {y : Fin m→Point} {A : Finset (Fin m)} (size : 5≤A.card)
    (regular : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0) : HasThreeOrFive y A := by
  classical
  let f := A.orderEmbOfCardLe size
  rcases three_or_five (y ∘ f)
    (fun i j k ij jk => regular _ _ _ (f.strictMono ij) (f.strictMono jk)) with ⟨e,up⟩|down
  · exact Or.inl ⟨e.trans f,fun i=>A.orderEmbOfCardLe_mem size (e i),up⟩
  · exact Or.inr ⟨f,A.orderEmbOfCardLe_mem size,down⟩

private theorem chain_gives_seven {n m cut} {seed : Fin n→Point} {y : Fin m→Point}
    (h : FourTwo seed y cut) (A : Finset (Fin m)) (chain : HasThreeOrFive y A) :
    HasSeven (A.image y ∪ univ.image seed) := by
  obtain ⟨f,inside,up⟩|⟨f,inside,down⟩ := chain
  · obtain ⟨e,left,flank⟩:=h.leftFour
    apply seven_from_chains (S:=A.image y ∪ univ.image seed) (by decide : 4+3=7) (seed ∘ e) (y ∘ f)
      (fun i=>mem_union_right _ (mem_image_of_mem seed (mem_univ (e i))))
      (fun i=>mem_union_left _ (mem_image_of_mem y (inside i))) flank up
    · exact fun i j k jk=>h.ordered (f i) _ _ (e.strictMono jk)
    · exact fun i j k jk=>h.front (e i) (left i) _ _ (f.strictMono jk)
  · obtain ⟨e,right⟩:=h.rightPair
    apply seven_from_chains (S:=A.image y ∪ univ.image seed) (by decide : 2+5=7) (seed ∘ e) ((y ∘ f) ∘ Fin.rev)
      (fun i=>mem_union_right _ (mem_image_of_mem seed (mem_univ (e i))))
      (fun i=>mem_union_left _ (mem_image_of_mem y (inside i.rev))) (fun _ _ _ ab bc=>by omega) down
    · exact fun i j k jk=>h.ordered (f i.rev) _ _ (e.strictMono jk)
    · intro i j k jk
      have kj := f.strictMono (Fin.rev_lt_rev.mpr jk)
      have sign := h.back (e i) (right i) _ _ (Fin.rev_lt_rev.mpr kj)
      simpa only [Function.comp_apply,Fin.rev_rev] using sign

private theorem split {n m cut} {seed : Fin n→Point} {y : Fin m→Point}
    (h : FourTwo seed y cut) (A : Finset (Fin m)) : Separates (A.image y) seed cut := by
  intro p pa q qa ne i j lo hi
  obtain ⟨a,_,rfl⟩:=mem_image.mp pa
  obtain ⟨b,_,rfl⟩:=mem_image.mp qa
  have distinct : a≠b := fun eq=>ne (congrArg y eq)
  have neg {a b : Fin m} (lt : a<b) : orient (y a) (y b) (seed i)*orient (y a) (y b) (seed j)<0 := by
    have left:=h.front i lo _ _ lt
    have right:=h.back j hi _ _ (Fin.rev_lt_rev.mpr lt)
    simp only [Function.comp_apply,Fin.rev_rev] at right
    rw [show orient (y a) (y b) (seed i) = orient (seed i) (y a) (y b) by unfold orient;ring,
        show orient (y a) (y b) (seed j) = -orient (seed j) (y b) (y a) by unfold orient;ring]
    exact mul_neg_of_pos_of_neg left (neg_lt_zero.mpr right)
  rcases lt_or_gt_of_ne distinct with lt|lt
  · exact neg lt
  · have sw (p : Point) : orient (y a) (y b) p = -orient (y b) (y a) p := by unfold orient;ring
    rw [sw,sw (seed j),neg_mul_neg];exact neg lt

private theorem size_of_no_cup {n k} {w : Fin n → Point} {B T : Finset (Fin n)}
    (bound : ¬HasCup w B k) (Tsub : T⊆B) (ts : Cup w T) : T.card<k := by
  by_contra! large
  obtain ⟨U,sub,size⟩:=exists_subset_card_eq large
  exact bound ⟨U,sub.trans Tsub,size,fun i hi j hj l hl => ts i (sub hi) j (sub hj) l (sub hl)⟩

/-- Evaluate every old subset against the real convex-independent
seven predicate, with no restriction on how the subset was selected. -/
theorem seven_iff_three_or_five {n m cut} {seed : Fin n→Point} {y : Fin m→Point}
    (h : FourTwo seed y cut) (A : Finset (Fin m)) :
    HasSeven (A.image y ∪ univ.image seed) ↔ HasThreeOrFive y A := by
  classical
  refine ⟨?_,chain_gives_seven h A⟩
  rintro ⟨H,cover,seven,ind⟩
  by_cases enough : 5≤A.card
  · exact chain_of_five enough h.oldRegular
  let O:=A.image y
  have population : O.card≤A.card := card_image_le
  have seen : (H∩O).Nonempty := by
    by_contra none
    apply h.seedAlone
    refine ⟨H,fun p hp=>?_,seven,ind⟩
    exact (mem_union.mp (cover hp)).resolve_left (fun inside=>none ⟨p,mem_inter.mpr ⟨hp,inside⟩⟩)
  have order : OrderedFrom O seed := by
    intro p hp
    obtain ⟨j,_,rfl⟩:=mem_image.mp hp
    exact h.ordered j
  have pos := card_pos.mpr seen
  have ne := no_single_observer order h.seedRegular ind cover seven h.noSix
  have active : 2≤(H∩O).card := by omega
  have cup:=seed_cup order h.seedRegular ind seen
  let T:=seedLabels seed H
  have sub : H ⊆ (H∩O) ∪ T.image seed := by
    intro p hp
    rcases mem_union.mp (cover hp) with inside|inside
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,inside⟩)
    · obtain ⟨i,_,rfl⟩:=mem_image.mp inside
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩))
  have count : H.card≤(H∩O).card+T.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have atMost : (H∩O).card≤A.card := (card_le_card (inter_subset_right)).trans population
  rcases single_block order (split h A) ind active with left|right
  · have bound:=size_of_no_cup h.leftShort left cup
    change T.card<5 at bound
    have outside : ¬H⊆O := fun hs=>by have le:=(card_le_card hs).trans population;omega
    obtain ⟨z,zh,out⟩:=not_subset.mp outside
    obtain ⟨i,_,rfl⟩:=mem_image.mp ((mem_union.mp (cover zh)).resolve_left out)
    have inside : i∈T := mem_filter.mpr ⟨mem_univ _,zh⟩
    have low : i.val < cut := (mem_filter.mp (left inside)).2
    let B:=A.filter (fun j=>y j∈H)
    have img : H∩O ⊆ B.image y := by
      intro v hv
      obtain ⟨j,hj,rfl⟩:=mem_image.mp (mem_inter.mp hv).2
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,(mem_inter.mp hv).1⟩)
    have many : (H∩O).card≤ B.card := (card_le_card img).trans card_image_le
    have large : 3 ≤ B.card := by omega
    let e:=B.orderEmbOfCardLe large
    have sel j:=mem_filter.mp (B.orderEmbOfCardLe_mem large j)
    refine Or.inl ⟨e,fun j=>(sel j).1,?_⟩
    intro u v w uv vw
    have yes:=h.front i low
    have prod:=mul_pos (mul_pos (yes _ _ (e.strictMono uv)) (yes _ _ (e.strictMono (uv.trans vw)))) (yes _ _ (e.strictMono vw))
    have four:=E107QuartetNecessity.nonnegative ind zh (sel u).2 (sel v).2 (sel w).2
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left prod).mp four)
      (h.oldRegular _ _ _ (e.strictMono uv) (e.strictMono vw)).symm
  · have bound:=size_of_no_cup h.rightShort right cup
    change T.card<3 at bound
    omega

#print axioms chain_of_five
#print axioms seven_iff_three_or_five
end
end E107WedgeChainCriterion
