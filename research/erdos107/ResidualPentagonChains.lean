import GuardedChordCensus
import OpposedTriples

/-! # Four extremal anchored pentagon chains in the 48-profile residual

For a triple of increasing flank labels, a smaller last rank at anchor
zero and a larger first rank at anchor one improve the two endpoint
gates. The only undominated triple with positive reference flank turn
is (4,5,6), and its far-anchor turn on flanks 4 and 5 is negative.
-/
open private E107SeedRepair.product_of_fits E107SeedRepair.changed_iff from SeedGuardRepair

namespace E107ResidualPentagons
open E107MutationSaturation (Point orient)
open E107SeedFamily (I ref)
open E107SeedRepair (Word Fits guard guards canonical changed)
open E107SeedGuardCensus (encode decode decode_encode triggerFree)
open E107ChordCensus (noHexCodes quiet)
open E107OpposedTriples (Positive)
open Finset

abbrev Triple := I × I × I
def FlankTriple (t : Triple) : Prop := 2 ≤ t.1.val ∧ t.1<t.2.1 ∧ t.2.1<t.2.2
private instance (t : Triple) : Decidable (FlankTriple t) := by unfold FlankTriple;infer_instance

def farRank : Equiv.Perm I := Equiv.swap 4 5
def front : Fin 4 → Triple := ![(2,3,4),(4,6,7),(8,9,10),(12,13,14)]
def Dominates (a t : Triple) : Prop := a.2.2 ≤ t.2.2 ∧ farRank t.1 ≤ farRank a.1
private instance (a t : Triple) : Decidable (Dominates a t) := by unfold Dominates;infer_instance

noncomputable def pentagon (p : I → Point) (t : Triple) : Fin 5 → Point :=
  ![p 0,p 1,p t.1,p t.2.1,p t.2.2]

noncomputable def polygon (p : I → Point) (x y : Point) (t : Triple) : Fin 7 → Point :=
  ![p 0,x,y,p 1,p t.1,p t.2.1,p t.2.2]

def passes (p : I → Point) (x y : Point) (t : Triple) : Prop :=
  0<orient (p 0) x y ∧ 0<orient x y (p 1) ∧ 0<orient (p 0) x (p t.2.2) ∧ 0<orient y (p 1) (p t.1)

private def stopped : List (Fin 14) := [6,8,9,10,11,12,13]
private def vertices (t : Triple) : Fin 5 → I := ![0,1,t.1,t.2.1,t.2.2]

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem anchor_fixed : ∀i j k : I, i.val<2 → canonical (i,j,k)∉guards := by decide +kernel

private theorem fixed_positive {p : I → Point} {s : Word} (fit : Fits p s) {i j k : I}
    (fixedTurn : canonical (i,j,k)∉guards) (pos : 0<ref i j k) : 0<orient (p i) (p j) (p k) := by
  have h := E107SeedRepair.outside_of_fits fit (i,j,k) fixedTurn pos.ne'
  exact (mul_pos_iff_of_pos_left (show (0:ℝ)<ref i j k by exact_mod_cast pos)).mp h

theorem above {p : I → Point} {s : Word} (fit : Fits p s) (r : I) (hr : 2 ≤ r.val) :
    0<orient (p 0) (p 1) (p r) := by
  have h : ∀ i : I, 2 ≤ i.val → 0<ref 0 1 i := by decide +kernel
  exact fixed_positive fit (anchor_fixed _ _ _ (by decide)) (h r hr)

theorem near_order {p : I → Point} {s : Word} (fit : Fits p s) (r q : I)
    (hr : 2 ≤ r.val) (hq : 2 ≤ q.val) (lt : r<q) : 0<orient (p 0) (p r) (p q) := by
  have h : ∀ i j : I, 2 ≤ i.val → 2 ≤ j.val → i<j → 0<ref 0 i j := by decide +kernel
  exact fixed_positive fit (anchor_fixed _ _ _ (by decide)) (h r q hr hq lt)

theorem far_order {p : I → Point} {s : Word} (fit : Fits p s) (r q : I)
    (hr : 2 ≤ r.val) (hq : 2 ≤ q.val) (lt : farRank r<farRank q) : 0<orient (p 1) (p r) (p q) := by
  have h : ∀ i j : I, 2 ≤ i.val → 2 ≤ j.val → farRank i<farRank j → 0<ref 1 i j := by decide +kernel
  exact fixed_positive fit (anchor_fixed _ _ _ (by decide)) (h r q hr hq lt)

theorem front_triple : ∀i : Fin 4, FlankTriple (front i) := by decide +kernel

private theorem fixed_fronts : ∀ n : Fin 4, let v:=vertices (front n)
    ∀i j k : Fin 5, i<j → j<k → canonical (v i,v j,v k)∉guards ∧ 0<ref (v i) (v j) (v k) := by
  decide +kernel

theorem front_positive {p : I → Point} {s : Word} (fit : Fits p s) (n : Fin 4) : Positive (pentagon p (front n)) := by
  have atVertex (t : Triple) (i : Fin 5) : pentagon p t i=p (vertices t i) := by fin_cases i <;> rfl
  intro i j k ij jk
  rw [atVertex,atVertex,atVertex]
  have h := fixed_fronts n i j k ij jk
  exact fixed_positive fit h.1 h.2

/-- Check the 680 choices of three distinct flanks, independently of any fourteen-bit word. -/
private theorem endpoint_table : ∀ a b c : I, FlankTriple (a,b,c) →
    (∃ n : Fin 4, Dominates (front n) (a,b,c)) ∨
    (ref a b c<0 ∧ ∀g : Fin 14, guard g=canonical (a,b,c) → g∈stopped) ∨
    (a=4 ∧ b=5 ∧ c=6) := by decide +kernel

private theorem off_bits {s : Word} (res : encode s∈noHexCodes) (i : Fin 14) (hi : i∈stopped) : s i=false := by
  obtain ⟨allowed,rest⟩ := mem_filter.mp res
  have low : quiet s=true := by simpa only [decode_encode] using rest
  have zero : s 6=false ∧ s 8=false ∧ s 9=false := by simpa [quiet,and_assoc] using low
  have triggers : triggerFree s=true := by simpa only [decode_encode] using (mem_filter.mp allowed).2
  have split : i=6 ∨ i=8 ∨ i=9 ∨ i∈([0,10,11,12,13] : List (Fin 14)) := by
    have table : ∀ j : Fin 14, j∈stopped → j=6 ∨ j=8 ∨ j=9 ∨ j∈([0,10,11,12,13] : List (Fin 14)) := by decide +kernel
    exact table i hi
  rcases split with rfl|rfl|rfl|other
  · exact zero.1
  · exact zero.2.1
  · exact zero.2.2
  · simpa only [Bool.not_eq_true'] using List.all_eq_true.mp triggers i other

theorem dominated {p : I → Point} {s : Word} (fit : Fits p s) (res : encode s∈noHexCodes)
    (t : Triple) (valid : FlankTriple t) (chain : Positive (pentagon p t)) :
    ∃ n : Fin 4, Dominates (front n) t := by
  obtain ⟨a,b,c⟩:=t
  rcases endpoint_table a b c valid with ready|⟨negative,closed⟩|⟨rfl,rfl,rfl⟩
  · exact ready
  · have untouched : changed s (a,b,c)=false := by
      apply Bool.eq_false_iff.mpr
      rintro yes
      obtain ⟨g,eq,on⟩ := (E107SeedRepair.changed_iff s _).mp yes
      exact Bool.noConfusion (on.symm.trans (off_bits res g (closed g eq)))
    have signedTurn := E107SeedRepair.product_of_fits fit (a,b,c) negative.ne
    rw [untouched] at signedTurn
    have pos : 0<orient (p a) (p b) (p c) := chain 2 3 4 (by decide) (by decide)
    have contra : (ref a b c : ℝ)*orient (p a) (p b) (p c) < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast negative) pos
    exact False.elim (contra.not_gt signedTurn)
  · have backwards := far_order fit 5 4 (by decide) (by decide) (by decide)
    have forwards : 0<orient (p 1) (p 4) (p 5) := chain 1 2 3 (by decide) (by decide)
    have eq : orient (p 1) (p 5) (p 4) = -orient (p 1) (p 4) (p 5) := by unfold orient;ring
    exact False.elim ((neg_pos.mp (eq ▸ backwards)).not_gt forwards)

#print axioms above
#print axioms near_order
#print axioms far_order
#print axioms front_positive
#print axioms dominated
end E107ResidualPentagons
