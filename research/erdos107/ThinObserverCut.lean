import QuartetNecessity

/-! # How many observers a mixed heptagon must use across a cut

Suppose every observer sees the seed in the same angular order. One
observer forces the seed vertices of a convex set to form a cup. If every
observer-pair line separates the same prefix from the same suffix, two
observers force all selected seed vertices into a single block. The side
of the prefix can vary with the observer pair. -/

namespace E107ThinObserverCut
open Finset
open E107MutationSaturation (Point orient)
open scoped Classical

def OrderedFrom {n : ℕ} (O : Finset Point) (w : Fin n → Point) : Prop :=
  ∀ p ∈ O, ∀ i j, i < j → 0 < orient p (w i) (w j)

def Separates {n : ℕ} (O : Finset Point) (w : Fin n → Point) (cut : ℕ) : Prop :=
  ∀ p ∈ O, ∀ q ∈ O, p ≠ q → ∀ i j, i.val < cut → cut ≤ j.val →
    orient p q (w i) * orient p q (w j) < 0

def Cup {n : ℕ} (w : Fin n → Point) (T : Finset (Fin n)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → 0 < orient (w i) (w j) (w k)

def HasCup {n : ℕ} (w : Fin n → Point) (B : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ T ⊆ B, T.card = k ∧ Cup w T

def leftBlock (n cut : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < cut
def rightBlock (n cut : ℕ) : Finset (Fin n) := univ.filter fun i => cut ≤ i.val
noncomputable def seedLabels {n : ℕ} (w : Fin n → Point) (H : Finset Point) : Finset (Fin n) :=
  univ.filter fun i => w i ∈ H

/-- One selected observer forces all increasing triples among the selected
seed vertices to turn positively. -/
theorem seed_cup {n : ℕ} {w : Fin n → Point} {O H : Finset Point}
    (order : OrderedFrom O w)
    (regular : ∀ i j k, i < j → j < k → orient (w i) (w j) (w k) ≠ 0)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (observer : (H ∩ O).Nonempty) : Cup w (seedLabels w H) := by
  obtain ⟨p,hp⟩ := observer
  obtain ⟨ph,po⟩ := mem_inter.mp hp
  intro i hi j hj k hk ij jk
  have pos := mul_pos (mul_pos (order p po i j ij) (order p po i k (ij.trans jk))) (order p po j k jk)
  have test := E107QuartetNecessity.nonnegative ind ph (mem_filter.mp hi).2 (mem_filter.mp hj).2
    (mem_filter.mp hk).2
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left pos).mp test) (regular i j k ij jk).symm

/-- Two observers in a convex set preclude a selected seed on each side of the cut. -/
theorem single_block {n cut : ℕ} {w : Fin n → Point} {O H : Finset Point}
    (order : OrderedFrom O w) (split : Separates O w cut)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (two : 2 ≤ (H ∩ O).card) : seedLabels w H ⊆ leftBlock n cut ∨ seedLabels w H ⊆ rightBlock n cut := by
  classical
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp two
  obtain ⟨ph,po⟩ := mem_inter.mp hp
  obtain ⟨qh,qo⟩ := mem_inter.mp hq
  by_cases left : seedLabels w H ⊆ leftBlock n cut
  · exact Or.inl left
  right
  obtain ⟨j,hj,out⟩ := not_subset.mp left
  have upper : cut ≤ j.val := by simpa [leftBlock] using out
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,le_of_not_gt ?_⟩
  intro lower
  have ij : i < j := lower.trans_le upper
  have gap := split p po q qo ne i j lower upper
  have rad := mul_pos (order p po i j ij) (order q qo i j ij)
  have test := E107QuartetNecessity.nonnegative ind ph qh (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold E107QuartetNecessity.four at test
  rw [mul_assoc (orient p q (w i) * orient p q (w j))] at test
  exact test.not_gt (mul_neg_of_neg_of_pos gap rad)

private theorem capacity {n k : ℕ} {w : Fin n → Point} {T B : Finset (Fin n)}
    (sub : T ⊆ B) (cup : Cup w T) (bound : ¬HasCup w B k) : T.card < k := by
  apply lt_of_not_ge; intro size
  obtain ⟨U,ut,card⟩ := exists_subset_card_eq size
  exact bound ⟨U,ut.trans sub,card,fun i hi j hj l hl => cup _ (ut hi) _ (ut hj) _ (ut hl)⟩

/-- Count selected vertices by their observer intersection and the seed labels they use. -/
theorem cover_count {n : ℕ} {w : Fin n → Point} {O H : Finset Point}
    (cover : H ⊆ O ∪ univ.image w) : H.card ≤ (H ∩ O).card + (seedLabels w H).card := by
  classical
  have sub : H ⊆ (H ∩ O) ∪ (seedLabels w H).image w := by
    intro p hp
    rcases mem_union.mp (cover hp) with old|seed
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,old⟩)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp seed
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Avoiding a six-cup on the whole seed rules out a seven with exactly one observer. -/
theorem no_single_observer {n : ℕ} {w : Fin n → Point} {O H : Finset Point}
    (order : OrderedFrom O w)
    (regular : ∀ i j k, i < j → j < k → orient (w i) (w j) (w k) ≠ 0)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (cover : H ⊆ O ∪ univ.image w) (seven : H.card = 7)
    (noSix : ¬HasCup w univ 6) : (H ∩ O).card ≠ 1 := by
  intro one
  have active : (H ∩ O).Nonempty := card_pos.mp (by omega)
  have cap := capacity (subset_univ _) (seed_cup order regular ind active) noSix
  have total := cover_count cover
  omega

/-- Avoiding a four-cup on each block bounds a seven with at least two
observers by three seed vertices, so it needs at least four observers. -/
theorem four_observers {n cut : ℕ} {w : Fin n → Point} {O H : Finset Point}
    (order : OrderedFrom O w) (split : Separates O w cut)
    (regular : ∀ i j k, i < j → j < k → orient (w i) (w j) (w k) ≠ 0)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (cover : H ⊆ O ∪ univ.image w) (seven : H.card = 7) (two : 2 ≤ (H ∩ O).card)
    (left : ¬HasCup w (leftBlock n cut) 4) (right : ¬HasCup w (rightBlock n cut) 4) :
    (seedLabels w H).card ≤ 3 ∧ 4 ≤ (H ∩ O).card := by
  have cup := seed_cup order regular ind (card_pos.mp (by omega))
  have cap : (seedLabels w H).card < 4 :=
    (single_block order split ind two).elim (fun h => capacity h cup left) (fun h => capacity h cup right)
  have total := cover_count cover
  omega

/-- In particular, every heptagon using an observer needs at least four
when the two block bounds and the whole-seed six-cup exclusion hold. -/
theorem mixed_needs_four {n cut : ℕ} {w : Fin n → Point} {O H : Finset Point}
    (order : OrderedFrom O w) (split : Separates O w cut)
    (regular : ∀ i j k, i < j → j < k → orient (w i) (w j) (w k) ≠ 0)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (cover : H ⊆ O ∪ univ.image w) (seven : H.card = 7) (observer : (H ∩ O).Nonempty)
    (noSix : ¬HasCup w univ 6)
    (left : ¬HasCup w (leftBlock n cut) 4) (right : ¬HasCup w (rightBlock n cut) 4) :
    4 ≤ (H ∩ O).card := by
  have pos := card_pos.mpr observer
  have ne := no_single_observer order regular ind cover seven noSix
  exact (four_observers order split regular ind cover seven (by omega) left right).2

#print axioms mixed_needs_four
#print axioms seed_cup
#print axioms single_block
#print axioms no_single_observer
#print axioms four_observers
end E107ThinObserverCut
