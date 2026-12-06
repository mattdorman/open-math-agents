import OldChainCriterion

/-! # Exact stationary capacities at one common angular cut

For two or more old vertices in a mixed polygon, all selected seed
vertices lie on one side of the cut. On that block the positive seed
chain and the appropriately directed old chain join independently.
A single old vertex can instead use a cup anywhere in the full seed.
-/
namespace E107SeedCutCapacity

open Finset E107ThinObserverCut E107OpposedTriples
open E107MutationSaturation (Point orient convex_of_order)
open E107OldChainCriterion (HasSeven)
open scoped Classical

noncomputable section

/-- Maximum size of a cup supported on the allowed indices. -/
def capacity {n} (p : Fin n → Point) (B : Finset (Fin n)) : ℕ := by
  classical exact (B.powerset.filter (Cup p)).sup Finset.card

private theorem le_capacity {n} {p : Fin n → Point} {E B : Finset (Fin n)}
    (eb : E ⊆ B) (cup : Cup p E) : E.card ≤ capacity p B :=
  Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr eb,cup⟩)

private theorem attainment {n} (p : Fin n → Point) (B : Finset (Fin n)) :
    ∃ E ⊆ B, Cup p E ∧ E.card=capacity p B := by
  classical
  let F := B.powerset.filter (Cup p)
  have empty : ∅∈F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Cup]⟩
  obtain ⟨E,mem,eq⟩ := exists_mem_eq_sup F ⟨∅,empty⟩ Finset.card
  exact ⟨E,mem_powerset.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,eq.symm⟩

private def concat {r t} (p : Fin r → Point) (y : Fin t → Point) (i : Fin (r+t)) : Point :=
  Fin.addCases (motive:=fun _ => Point) p y i

private theorem joined_turns {r t} (p : Fin r → Point) (y : Fin t → Point)
    (seed : Positive p) (old : Positive y) (rays : ∀ k, sees (y k) p) (eyes : ∀ i, sees (p i) y) :
    Positive (concat p y) := by
  intro i j k
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases
  all_goals simp only [concat,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left i j k => exact seed _ _ _ ij jk
  case left.left.right i j k =>
    rw [show orient (p i) (p j) (y k)=orient (y k) (p i) (p j) by unfold orient;ring]
    exact rays _ _ _ ij
  case left.right.right i j k =>
    exact eyes _ _ _ (Nat.lt_of_add_lt_add_left (show r+j.val<r+k.val from jk))
  case right.right.right i j k =>
    exact old _ _ _ (Nat.lt_of_add_lt_add_left (show r+i.val<r+j.val from ij))
      (Nat.lt_of_add_lt_add_left (show r+j.val<r+k.val from jk))
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk; omega

private theorem from_capacity_sum {n m} {p : Fin n → Point} {y : Fin m → Point}
    {B : Finset (Fin n)} {A : Finset (Fin m)} {M : Finset Point}
    (ps : B.image p ⊆ M) (ys : A.image y ⊆ M)
    (rays : ∀ j∈A, sees (y j) p)
    (views : ∀ i∈B, ∀ j∈A, ∀ k∈A, j<k → 0<orient (p i) (y j) (y k))
    (count : 7≤capacity p B + capacity y A) : HasSeven M := by
  classical
  obtain ⟨E,es,ec,eh⟩ := attainment p B
  obtain ⟨F,fs,fc,fh⟩ := attainment y A
  let e := E.orderEmbOfFin rfl
  let f := F.orderEmbOfFin rfl
  have em (i) := E.orderEmbOfFin_mem rfl i
  have fm (i) := F.orderEmbOfFin_mem rfl i
  let z := concat (p ∘ e) (y ∘ f)
  have turns : Positive z := joined_turns _ _
    (fun i j k ij jk => ec _ (em i) _ (em j) _ (em k) (e.strictMono ij) (e.strictMono jk))
    (fun i j k ij jk => fc _ (fm i) _ (fm j) _ (fm k) (f.strictMono ij) (f.strictMono jk))
    (fun i j k h => rays _ (fs (fm i)) _ _ (e.strictMono h))
    (fun i j k h => views _ (es (em i)) _ (fs (fm j)) _ (fs (fm k)) (f.strictMono h))
  have enough : 7≤E.card+F.card := by simpa only [eh,fh] using count
  let v : Fin 7 → Point := z ∘ Fin.castLE enough
  have ind := convex_of_order (v:=v) (fun i j k ij jk => turns _ _ _ ij jk)
  have mem (i) : z i ∈ M := by
    induction i using Fin.addCases with
    | left j => simpa only [z,concat,Fin.addCases_left,Function.comp_apply] using ps (mem_image_of_mem p (es (em j)))
    | right j => simpa only [z,concat,Fin.addCases_right,Function.comp_apply] using ys (mem_image_of_mem y (fs (fm j)))
  refine ⟨univ.image v,?_,?_,?_⟩
  · intro q hq; obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem _
  · rw [card_image_of_injective _ ind.injective];rfl
  · rw [show (↑(univ.image v) : Set Point)=Set.range v by simp]
    exact ind.range

/-- The order assumptions only. The four no-cup/no-seven hypotheses in
the older equal-capacity criterion are unnecessary when heights are kept. -/
structure Frame {n m} (p : Fin n → Point) (y : Fin m → Point) (cut : ℕ) : Prop where
  ordered : ∀j, sees (y j) p
  front : ∀i, i.val < cut → sees (p i) y
  back : ∀i, cut ≤ i.val → sees (p i) (y ∘ Fin.rev)
  seedRegular : ∀i j k,i<j → j<k → orient (p i) (p j) (p k) ≠ 0
  oldRegular : ∀i j k,i<j → j<k → orient (y i) (y j) (y k) ≠ 0

private theorem reverse_image {m} (y : Fin m → Point) (A : Finset (Fin m)) :
    (A.image Fin.rev).image (y ∘ Fin.rev) = A.image y := by
  ext q
  simp only [mem_image,Function.comp_apply]
  constructor
  · rintro ⟨i,⟨j,jm,rfl⟩,eq⟩
    exact ⟨j,jm,by simpa using eq⟩
  · rintro ⟨j,jm,eq⟩
    exact ⟨j.rev,⟨j,jm,rfl⟩,by simpa using eq⟩

private theorem old_split {n m cut} {p : Fin n → Point} {y : Fin m → Point}
    (h : Frame p y cut) (A : Finset (Fin m)) : Separates (A.image y) p cut := by
  intro u um v vm diff i j li rj
  obtain ⟨a,_,rfl⟩ := mem_image.mp um
  obtain ⟨b,_,rfl⟩ := mem_image.mp vm
  have sep {a b : Fin m} (ab : a < b) :
      0 < orient (y a) (y b) (p i) ∧ orient (y a) (y b) (p j) < 0 := by
    have left := h.front i li _ _ ab
    have right := h.back j rj _ _ (Fin.rev_lt_rev.mpr ab)
    simp only [Function.comp_apply,Fin.rev_rev] at right
    have e : orient (y a) (y b) (p i) = orient (p i) (y a) (y b) := by unfold orient;ring
    have f : orient (y a) (y b) (p j) = -orient (p j) (y b) (y a) := by unfold orient;ring
    exact ⟨e ▸ left,f ▸ neg_lt_zero.mpr right⟩
  rcases lt_or_gt_of_ne (show a≠b from fun eq => diff (congrArg y eq)) with ab|ba
  · exact mul_neg_of_pos_of_neg (sep ab).1 (sep ab).2
  · have e (w : Point) : orient (y a) (y b) w = -orient (y b) (y a) w := by unfold orient;ring
    rw [e,e,neg_mul_neg];exact mul_neg_of_pos_of_neg (sep ba).1 (sep ba).2

private theorem selected_old_bound {m} {y : Fin m → Point} {A : Finset (Fin m)} {H : Finset Point} {z : Point}
    (atZ : sees z y) (zm : z∈H) (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (regular : ∀i j k,i<j → j<k → orient (y i) (y j) (y k)≠0) :
    (H ∩ A.image y).card ≤ capacity y A := by
  classical
  let T := A.filter fun i => y i∈H
  have onto : H ∩ A.image y ⊆ T.image y := by
    intro q h
    obtain ⟨i,im,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    exact mem_image_of_mem _ (mem_filter.mpr ⟨im,(mem_inter.mp h).1⟩)
  have cup : Cup y T := by
    intro i hi j hj k hk ij jk
    have product := mul_pos (mul_pos (atZ _ _ ij) (atZ _ _ (ij.trans jk))) (atZ _ _ jk)
    have test := E107QuartetNecessity.nonnegative ind zm (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left product).mp test) (regular _ _ _ ij jk).symm
  exact (card_le_card onto).trans (card_image_le.trans (le_capacity (filter_subset _ _) cup))

/-- Exact test for every restriction of the old side at a common cut.
Pure sevens, one observer extending a full-seed six-cup, and the two
block-capacity sums exhaust the possibilities. -/
theorem seven_iff_capacities {n m cut} {p : Fin n → Point} {y : Fin m → Point}
    (h : Frame p y cut) (A : Finset (Fin m)) :
    HasSeven (A.image y ∪ univ.image p) ↔
      HasSeven (univ.image p) ∨ HasSeven (A.image y) ∨
      (A.Nonempty ∧ 6≤capacity p univ) ∨
      7≤capacity p (leftBlock n cut)+capacity y A ∨
      7≤capacity p (rightBlock n cut)+capacity (y ∘ Fin.rev) (A.image Fin.rev) := by
  classical
  constructor
  · rintro ⟨H,cover,size,ind⟩
    by_cases pure : H⊆univ.image p
    · exact Or.inl ⟨H,pure,size,ind⟩
    right
    by_cases oldOnly : H⊆A.image y
    · exact Or.inl ⟨H,oldOnly,size,ind⟩
    right
    have active : (H∩A.image y).Nonempty := by
      obtain ⟨z,zh,out⟩ := not_subset.mp pure
      exact ⟨z,mem_inter.mpr ⟨zh,(mem_union.mp (cover zh)).resolve_right out⟩⟩
    obtain ⟨z,zh,out⟩ := not_subset.mp oldOnly
    obtain ⟨idx,_,within⟩ := mem_image.mp ((mem_union.mp (cover zh)).resolve_left out)
    have hit : idx∈seedLabels p H := mem_filter.mpr ⟨mem_univ _,within ▸ zh⟩
    have rays : OrderedFrom (A.image y) p := by
      intro q mem
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact h.ordered j
    have cup := seed_cup rays h.seedRegular ind active
    have total := cover_count cover
    by_cases two : 2≤(H∩A.image y).card
    · right
      rcases single_block rays (old_split h A) ind two with left|right
      · apply Or.inl
        have up := le_capacity left cup
        have count := selected_old_bound (A:=A) (h.front idx (mem_filter.mp (left hit)).2)
          (within ▸ zh) ind h.oldRegular
        omega
      · apply Or.inr
        have up := le_capacity right cup
        have regular (i j k : Fin m) (ij : i<j) (jk : j<k) :
            orient (y k.rev) (y j.rev) (y i.rev) ≠ 0 :=
          h.oldRegular _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
        have reverse (i j k : Fin m) (ij : i<j) (jk : j<k) :
            orient (y i.rev) (y j.rev) (y k.rev) ≠ 0 := by
          rw [show orient (y i.rev) (y j.rev) (y k.rev) = -orient (y k.rev) (y j.rev) (y i.rev) by unfold orient;ring]
          exact neg_ne_zero.mpr (regular _ _ _ ij jk)
        have count := selected_old_bound (A:=A.image Fin.rev) (h.back idx (mem_filter.mp (right hit)).2)
          (within ▸ zh) ind reverse
        change (H ∩ (A.image Fin.rev).image (y ∘ Fin.rev)).card ≤ capacity (y ∘ Fin.rev) (A.image Fin.rev) at count
        rw [reverse_image] at count
        omega
    · apply Or.inl
      have c := le_capacity (subset_univ _) cup
      obtain ⟨t,mem⟩ := active
      obtain ⟨j,jm,_⟩ := mem_image.mp (mem_inter.mp mem).2
      exact ⟨⟨j,jm⟩,by omega⟩
  · rintro (⟨H,sub,size,ind⟩|⟨H,sub,size,ind⟩|⟨⟨j,mem⟩,large⟩|front|back)
    · exact ⟨H,sub.trans subset_union_right,size,ind⟩
    · exact ⟨H,sub.trans subset_union_left,size,ind⟩
    · have base : 1≤capacity y {j} := by
        simpa only [card_singleton] using le_capacity (p:=y) (subset_refl ({j} : Finset (Fin m))) (by simp [Cup])
      apply from_capacity_sum (p:=p) (y:=y) (B:=univ) (A:={j}) subset_union_right
        ((image_subset_image (singleton_subset_iff.mpr mem)).trans subset_union_left) (fun k _ => h.ordered k) _ (by omega)
      intro i _ u hu v hv lt
      exact (lt.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    · exact from_capacity_sum ((image_subset_image (subset_univ _)).trans subset_union_right) subset_union_left
        (fun j _ => h.ordered j) (fun i hi j _ k _ jk => h.front i (mem_filter.mp hi).2 j k jk) front
    · exact from_capacity_sum ((image_subset_image (subset_univ _)).trans subset_union_right)
        ((reverse_image y A).symm ▸ subset_union_left)
        (fun j _ => h.ordered j.rev) (fun i hi j _ k _ jk => h.back i (mem_filter.mp hi).2 j k jk) back

#print axioms seven_iff_capacities
end
end E107SeedCutCapacity
