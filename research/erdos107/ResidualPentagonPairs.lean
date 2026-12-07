import ConvexRayNeighbors
import ResidualPentagonFrontier

/-! # Four tests for an actual convex seven with two opposite points

The seven contain both anchors, three flanks and the two specified
opposite points. Convex independence does not prescribe a cyclic order.
Its angular order at the first anchor determines that order, including
which of the two opposite points comes first.
-/
namespace E107ResidualPentagons
open E107MutationSaturation (Point orient)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)
open E107SeedGuardCensus (encode)
open E107ChordCensus (noHexCodes)
open E107OpposedTriples (Positive)

def PairRegular (p : I → Point) (x y : Point) : Prop :=
  ∀ t, FlankTriple t → ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
    orient (polygon p x y t i) (polygon p x y t j) (polygon p x y t k) ≠ 0

def HasPentagonPair (p : I → Point) (x y : Point) : Prop :=
  ∃ t, FlankTriple t ∧ ConvexIndependent ℝ (polygon p x y t)

private theorem sorted_positive {p : I → Point} {s : Word} (fit : Fits p s)
    {x y : Point} (yAcross : 0 < orient (p 0) y (p 1)) (atA : 0 < orient (p 0) x y)
    (gp : PairRegular p x y) {t : Triple} (valid : FlankTriple t)
    (ind : ConvexIndependent ℝ (polygon p x y t)) : Positive (polygon p x y t) := by
  apply E107ConvexRayNeighbors.positive_of_convex (n := 6) _ (fun i j k ij jk =>
    gp t valid i j k ij.ne (ij.trans jk).ne jk.ne) ind
  have first : 2 ≤ t.1.val := valid.1
  have middle := first.trans (Nat.le_of_lt valid.2.1)
  have last := middle.trans (Nat.le_of_lt valid.2.2)
  intro i j next
  have neighbors : ∀ i j : Fin 6, j.val = i.val+1 →
      (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=5) := by decide
  rcases neighbors i j next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact atA
  · exact yAcross
  · exact above fit _ first
  · exact near_order fit _ _ first middle valid.2.1
  · exact near_order fit _ _ middle last valid.2.2

private theorem exchange (p : I → Point) (x y : Point) (t : Triple) :
    polygon p y x t = polygon p x y t ∘ Equiv.swap (1 : Fin 7) 2 := by
  funext i
  fin_cases i <;> rfl

private theorem exchange_regular {p : I → Point} {x y : Point} (gp : PairRegular p x y) :
    PairRegular p y x := by
  let e := Equiv.swap (1 : Fin 7) 2
  intro t valid i j k ij ik jk
  rw [exchange]
  exact gp t valid (e i) (e j) (e k) (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)

private theorem exchange_pair {p : I → Point} {x y : Point} (h : HasPentagonPair p x y) :
    HasPentagonPair p y x := by
  obtain ⟨t,valid,ind⟩ := h
  refine ⟨t, valid, ?_⟩
  rw [exchange]
  exact ind.comp_embedding (Equiv.swap (1 : Fin 7) 2).toEmbedding

private theorem pair_of_pass {p : I → Point} {s : Word} (fit : Fits p s) (res : encode s ∈ noHexCodes)
    {x y : Point} (hx : 0 < orient (p 0) x (p 1)) (hy : 0 < orient (p 0) y (p 1))
    (test : ∃ i, passes p x y (front i)) : HasPentagonPair p x y := by
  obtain ⟨t,valid,turns⟩ := (frontier_iff fit res hx hy).mpr test
  exact ⟨t,valid,E107MutationSaturation.convex_of_order turns⟩

/-- A seven using both anchors, any three flanks and exactly these two
opposite points exists if and only if one of four named windows works
in one of the two orders of those points. -/
theorem unordered_iff {p : I → Point} {s : Word} (fit : Fits p s) (res : encode s ∈ noHexCodes)
    {x y : Point} (gp : PairRegular p x y) (hx : 0 < orient (p 0) x (p 1))
    (hy : 0 < orient (p 0) y (p 1)) :
    HasPentagonPair p x y ↔ ∃ i : Fin 4, passes p x y (front i) ∨ passes p y x (front i) := by
  constructor
  · intro havePair
    have regular : orient (p 0) x y ≠ 0 :=
      gp (front 0) (front_triple 0) 0 1 2 (by decide) (by decide) (by decide)
    rcases lt_or_gt_of_ne regular with neg|pos
    · have rev : orient (p 0) y x = -orient (p 0) x y := by unfold orient; ring
      obtain ⟨t,valid,ind⟩ := exchange_pair havePair
      obtain ⟨i,hit⟩ := (frontier_iff fit res hy hx).mp
        ⟨t,valid,sorted_positive fit hx (rev.trans_gt (neg_pos.mpr neg)) (exchange_regular gp) valid ind⟩
      exact ⟨i,Or.inr hit⟩
    · obtain ⟨t,valid,ind⟩ := havePair
      obtain ⟨i,hit⟩ := (frontier_iff fit res hx hy).mp ⟨t,valid,sorted_positive fit hy pos gp valid ind⟩
      exact ⟨i,Or.inl hit⟩
  · rintro ⟨i,forward|backward⟩
    · exact pair_of_pass fit res hx hy ⟨i,forward⟩
    · exact exchange_pair (pair_of_pass fit res hy hx ⟨i,backward⟩)

#print axioms unordered_iff
end E107ResidualPentagons
