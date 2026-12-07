import ResidualPentagonChains
import OppositePentagonPair

/-! # Exact four-gate criterion for an anchored pentagon and two opposite points

On the 48 residual seed profiles, every positive anchored pentagon is
dominated by one of four positive chains. Moving to a dominating chain
preserves both endpoint gates. The tests involving just the two old
points and the anchors do not depend on the choice of chain.
-/
namespace E107ResidualPentagons
open E107SeedFamily (I)
open E107SeedRepair (Word Fits)
open E107SeedGuardCensus (encode)
open E107ChordCensus (noHexCodes)
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)

set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- No other chain improves either extreme without sacrificing the other. -/
def Extremal (p : I → Point) (t : Triple) : Prop :=
  FlankTriple t ∧ Positive (pentagon p t) ∧
    ∀ a : Triple, FlankTriple a → Positive (pentagon p a) → Dominates a t → a=t

private theorem antichain : ∀ i j : Fin 4, Dominates (front i) (front j) → i=j := by
  change ∀i j : Fin 4, (front i).2.2≤(front j).2.2 ∧ farRank (front j).1≤farRank (front i).1 → i=j
  decide +kernel

private theorem tied : ∀ i : Fin 4, ∀ a b c : I, 2≤a.val → a<b → b<c →
    a=(front i).1 → c=(front i).2.2 → (a,b,c)=front i ∨ (a=4 ∧ b=5 ∧ c=7) := by decide +kernel

theorem extremal_iff {p : I → Point} {s : Word} (fit : Fits p s) (res : encode s∈noHexCodes)
    (t : Triple) : Extremal p t ↔ ∃ i : Fin 4, t=front i := by
  constructor
  · rintro ⟨valid,turns,maximal⟩
    obtain ⟨i,best⟩:=dominated fit res t valid turns
    exact ⟨i,(maximal _ (front_triple i) (front_positive fit i) best).symm⟩
  · rintro ⟨i,rfl⟩
    refine ⟨front_triple i,front_positive fit i,?_⟩
    rintro ⟨a,b,c⟩ valid turns improves
    obtain ⟨j,best⟩:=dominated fit res _ valid turns
    have ji := antichain j i ⟨best.1.trans improves.1,improves.2.trans best.2⟩
    subst j
    have first : a=(front i).1 := farRank.injective (le_antisymm best.2 improves.2)
    have last : c=(front i).2.2 := le_antisymm improves.1 best.1
    rcases tied i a b c valid.1 valid.2.1 valid.2.2 first last with yes|⟨rfl,rfl,rfl⟩
    · exact yes
    · have backwards := far_order fit 5 4 (by decide) (by decide) (by decide)
      have forwards : 0<orient (p 1) (p 4) (p 5) := turns 1 2 3 (by decide) (by decide)
      have eq : orient (p 1) (p 5) (p 4) = -orient (p 1) (p 4) (p 5) := by unfold orient;ring
      exact False.elim ((neg_pos.mp (eq ▸ backwards)).not_gt forwards)

private def retained : Fin 5 → Fin 7 := ![0,3,4,5,6]

private theorem original {p : I → Point} {x y : Point} {t : Triple} (h : Positive (polygon p x y t)) :
    Positive (pentagon p t) := by
  have asc : ∀ i j : Fin 5, i<j → retained i < retained j := by decide +kernel
  have points (i : Fin 5) : pentagon p t i=polygon p x y t (retained i) := by fin_cases i <;> rfl
  intro i j k ij jk
  rw [points,points,points]
  exact h _ _ _ (asc _ _ ij) (asc _ _ jk)

theorem frontier_iff {p : I → Point} {s : Word} {x y : Point}
    (fit : Fits p s) (res : encode s∈noHexCodes)
    (xAcross : 0<orient (p 0) x (p 1)) (yAcross : 0<orient (p 0) y (p 1)) :
    (∃t : Triple, FlankTriple t ∧ Positive (polygon p x y t)) ↔ ∃ i : Fin 4, passes p x y (front i) := by
  constructor
  · rintro ⟨t,valid,hex⟩
    have turns:=original hex
    obtain ⟨i,best⟩:=dominated fit res t valid turns
    obtain ⟨atA,atB,near,far⟩ := (E107OppositePentagonPair.positive_iff turns xAcross yAcross).mp hex
    have fi := front_triple i
    have endT : 2≤t.2.2.val := valid.1.trans (show t.1.val≤t.2.2.val from (valid.2.1.trans valid.2.2).le)
    have endF : 2≤(front i).2.2.val := fi.1.trans (show (front i).1.val≤(front i).2.2.val from (fi.2.1.trans fi.2.2).le)
    have earlier : p (front i).2.2=p t.2.2 ∨ 0<orient (p 0) (p (front i).2.2) (p t.2.2) := by
      rcases eq_or_lt_of_le best.1 with same|lt
      · exact Or.inl (congrArg p same)
      · exact Or.inr (near_order fit _ _ endF endT lt)
    have later : p (front i).1=p t.1 ∨ 0<orient (p 1) (p t.1) (p (front i).1) := by
      rcases eq_or_lt_of_le best.2 with same|lt
      · exact Or.inl (congrArg p (farRank.injective same).symm)
      · exact Or.inr (far_order fit _ _ valid.1 fi.1 lt)
    exact ⟨i,atA,atB,E107OppositePentagonPair.earlier_near (above fit _ endT) (above fit _ endF) earlier xAcross near,
      E107OppositePentagonPair.later_far (above fit _ valid.1) (above fit _ fi.1) later yAcross far⟩
  · rintro ⟨i,tests⟩
    exact ⟨front i,front_triple i,(E107OppositePentagonPair.positive_iff (front_positive fit i) xAcross yAcross).mpr tests⟩

theorem near_iff {p : I → Point} {s : Word} (fit : Fits p s) (r q : I)
    (hr : 2 ≤ r.val) (hq : 2 ≤ q.val) : 0<orient (p 0) (p r) (p q) ↔ r<q := by
  refine ⟨fun pos => ?_,near_order fit r q hr hq⟩
  by_contra failed
  rcases eq_or_lt_of_le (le_of_not_gt failed) with same|backwards
  · subst q; simp [orient,mul_comm] at pos
  · have turn := near_order fit q r hq hr backwards
    have eq : orient (p 0) (p q) (p r) = -orient (p 0) (p r) (p q) := by unfold orient;ring
    exact (neg_pos.mp (eq ▸ turn)).not_gt pos

/-- The same four tests suffice when the three flank labels arrive in arbitrary order. -/
theorem frontier_any_iff {p : I → Point} {s : Word} {x y : Point} (fit : Fits p s)
    (res : encode s∈noHexCodes) (xAcross : 0<orient (p 0) x (p 1)) (yAcross : 0<orient (p 0) y (p 1)) :
    (∃ a b c : I, 2≤a.val ∧ 2≤b.val ∧ 2≤c.val ∧ Positive (polygon p x y (a,b,c))) ↔
      ∃ i : Fin 4, passes p x y (front i) := by
  rw [←frontier_iff fit res xAcross yAcross]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,turns⟩
    have ab := (near_iff fit a b ha hb).mp (turns 0 4 5 (by decide) (by decide))
    have bc := (near_iff fit b c hb hc).mp (turns 0 5 6 (by decide) (by decide))
    exact ⟨(a,b,c),⟨ha,ab,bc⟩,turns⟩
  · rintro ⟨⟨a,b,c⟩,⟨ha,ab,bc⟩,turns⟩
    exact ⟨a,b,c,ha,ha.trans (show a.val≤b.val from ab.le),
      ha.trans (show a.val≤c.val from (ab.trans bc).le),turns⟩

/-- A passing gate gives an actual convex heptagon on the named pentagon, including both opposite points. -/
theorem convex_front {p : I → Point} {s : Word} {x y : Point} (fit : Fits p s) (i : Fin 4)
    (xAcross : 0<orient (p 0) x (p 1)) (yAcross : 0<orient (p 0) y (p 1))
    (tests : passes p x y (front i)) : ConvexIndependent ℝ (polygon p x y (front i)) :=
  E107OppositePentagonPair.convex_of_tests (front_positive fit i) xAcross yAcross tests.1 tests.2.1 tests.2.2.1 tests.2.2.2

#print axioms extremal_iff
#print axioms frontier_any_iff
#print axioms frontier_iff
#print axioms convex_front
end E107ResidualPentagons
