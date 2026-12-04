import SkewWallObstructions

/-! # The population boundary for two reversed blocks

For positive block sizes s,t at most sixteen, the three sufficient
rectangles have just three maximal pairs outside them: (6,16), (10,6),
and (15,1). The companion exact examples realize all three without a
supported hexagon or any heptagon.
-/

namespace E107SkewWallThreshold
open Finset E107AdjacentHull E107EdgeChainChart E107SkewWallBlocks E107SkewWallFan

/-- Taking ordered subsequences preserves the two-block alternative. -/
theorem block_mono {s t S T n : ℕ} (force : BlockForces s t n) (hs : s≤S) (ht : t≤T) :
    BlockForces S T n := by
  intro a c p q ac hp hq ap cp aq cq left right
  let f : Fin s ↪o Fin S := OrderEmbedding.ofStrictMono (Fin.castLE hs) (fun _ _ h => h)
  let g : Fin t ↪o Fin T := OrderEmbedding.ofStrictMono (Fin.castLE ht) (fun _ _ h => h)
  have outcome := force (p := p ∘ f) (q := q ∘ g) ac (fun i => hp (f i)) (fun j => hq (g j))
    (fun i j h => ap _ _ (f.strictMono h)) (fun i j h => cp _ _ (f.strictMono h))
    (fun i j h => aq _ _ (g.strictMono h)) (fun i j h => cq _ _ (g.strictMono h))
    (fun i j => left (f i) (g j)) (fun i j => right (f i) (g j))
  rcases outcome with ⟨e,hex⟩ | ⟨H,sub,size,poly⟩
  · exact Or.inl ⟨e.trans f,hex⟩
  · exact Or.inr ⟨H,sub.trans (union_subset_union (subpoints p f) (subpoints q g)),size,poly⟩

def ForcingSizes (s t : ℕ) : Prop :=
  (7 ≤ s ∧ 7 ≤ t) ∨ (11 ≤ s ∧ 2 ≤ t) ∨ (16 ≤ s ∧ 1 ≤ t)

theorem force_of_sizes {s t : ℕ} (sizes : ForcingSizes s t) : BlockForces s t 7 := by
  rcases sizes with h | h | h
  · exact block_mono (s := 7) (t := 7) (@seven_by_seven) h.1 h.2
  · exact block_mono eleven_by_two h.1 h.2
  · exact block_mono sixteen_by_one h.1 h.2

/-- A 23-point side split into two reversed aligned blocks of size at most
sixteen always has a supported hexagon or a stationary heptagon. -/
theorem twenty_three {s t : ℕ} (smallS : s ≤ 16) (smallT : t ≤ 16) (count : 23 ≤ s + t) :
    BlockForces s t 7 := by
  apply force_of_sizes
  unfold ForcingSizes
  omega

theorem remaining_sizes {s t : ℕ} (smallS : s ≤ 16) (smallT : t ≤ 16) (hs : 0 < s) (ht : 0 < t) :
    ¬ ForcingSizes s t ↔ (s ≤ 6 ∧ t ≤ 16) ∨ (s ≤ 10 ∧ t ≤ 6) ∨ (s ≤ 15 ∧ t ≤ 1) := by
  unfold ForcingSizes
  omega

/-- Exact classification of the one-sided implication for positive blocks of
size at most sixteen. The negative direction uses the integral configurations
at the three maximal failing size pairs. -/
theorem exact_two_block_threshold {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (smallS : s ≤ 16) (smallT : t ≤ 16) : BlockForces s t 7 ↔ ForcingSizes s t := by
  refine ⟨?_,force_of_sizes⟩
  intro force
  by_contra h
  rcases (remaining_sizes smallS smallT hs ht).mp h with lo | lo | lo
  · exact E107SkewWallObstructions.six_by_sixteen (block_mono force lo.1 lo.2)
  · exact E107SkewWallObstructions.ten_by_six (block_mono force lo.1 lo.2)
  · exact E107SkewWallObstructions.fifteen_by_one (block_mono force lo.1 lo.2)

/-- On a mixed convex polygon the northwest vertices form a cap and the
southeast vertices form a cup. Thus a mixed polygon consists exactly of
one such cap and one such cup. -/
theorem mixed_polygon_iff {m n} {p : Fin (m+1) → Point} {q : Fin (n+1) → Point}
    (regular : ∀ i j k, i<j → j<k → area (p i) (p j) (p k) ≠ 0)
    (ppq : ∀ i j k, i<j → area (p i) (p j) (q k)<0)
    (pqq : ∀ i j k, j<k → 0<area (p i) (q j) (q k)) :
    E107AdjacentHull.Poly (points p ∪ points q) ↔ E107ChainForcing.StrictCap p ∧ Turns q := by
  have pm (i) : p i ∈ points p ∪ points q := mem_union_left _ (mem_image_of_mem p (mem_univ i))
  have qm (i) : q i ∈ points p ∪ points q := mem_union_right _ (mem_image_of_mem q (mem_univ i))
  constructor
  · intro poly
    constructor
    · intro i j k ij jk
      have h := poly _ (pm i) _ (pm j) _ (pm k) _ (qm 0)
      have neg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (ppq i j 0 ij) (ppq i k 0 (ij.trans jk))) (ppq j k 0 jk)
      unfold four at h
      simp only [mul_assoc] at h neg
      rcases lt_or_gt_of_ne (regular i j k ij jk) with hlt | hgt
      · exact hlt
      · exact (h.not_gt (mul_neg_of_pos_of_neg hgt neg)).elim
    · intro i j k ij jk
      have h := poly _ (pm 0) _ (qm i) _ (qm j) _ (qm k)
      exact (mul_nonneg_iff_of_pos_left (mul_pos (mul_pos (pqq 0 i j ij) (pqq 0 i k (ij.trans jk)))
        (pqq 0 j k jk))).mp h
  · rintro ⟨cap,cup⟩
    exact cap_cup_union cap cup ppq pqq

#print axioms block_mono
#print axioms force_of_sizes
#print axioms twenty_three
#print axioms remaining_sizes
#print axioms exact_two_block_threshold
#print axioms mixed_polygon_iff
end E107SkewWallThreshold
