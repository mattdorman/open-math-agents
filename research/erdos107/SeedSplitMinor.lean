import SplitInheritance
import WindowCriterion
import StationaryLabels

/-! # Which retained parts of the fixed seed can lie in a signed split tree

Fix the two anchors and both swapped flanks. The other fifteen seed
labels fall into four blocks of sizes two, three, four and six. A
selection of the fixed seed including the marked four embeds in a
recursively homogeneous drawing exactly when all its remaining labels
come from a single block. No abscissa order is imposed on the host.
-/
namespace E107SeedSplitMinor
open Finset E107SignedSplit E107SixPointSplit E107WindowCriterion
open E107StationaryLabels (FixedLabel Matches full)
open E107MutationSaturation (Point orient)
open scoped Classical

abbrev I := Fin 19
def marked : Finset I := {0,1,4,5}
def block (i : I) : Fin 4 := if i.val < 4 then 0 else if i.val < 9 then 1 else if i.val < 13 then 2 else 3
def kept (b : Fin 4) : Finset I := marked ∪ univ.filter (fun i=>i∉marked ∧ block i=b)
def conflict (i j : I) : Prop := i∉marked ∧ j∉marked ∧ i < j ∧ block i≠block j
instance (i j : I) : Decidable (conflict i j) := by unfold conflict;infer_instance

def place (p : FixedLabel→Point) (i : I) := p (i.castAdd 13)
noncomputable def ref (i j k : I) : ℤ :=
  E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords
    (full (i.castAdd 13)) (full (j.castAdd 13)) (full (k.castAdd 13))

/-- A signed split host of any size, with the specified selected points
appearing at distinct leaf indices of its full ordered presentation. -/
def InSplit (p : I→Point) (B : Finset I) : Prop :=
  ∃ (T : Tree) (z : ℕ) (ambient : ℕ→Point) (h : I ↪ ℕ),
    T.Consistent (turnColor ambient) z ∧ ∀i∈B,h i∈T.span z ∧ ambient (h i)=p i

private def frameLabels (i j : I) : Role→I :=
  if i.val < 4 then ![0,1,i,4,5,j] else ![0,1,4,5,i,j]
private def frameSwap (i : I) : Fin 3 := if i.val < 4 then 1 else 0
private noncomputable def frameTurn (i j : I) (a b c : Role) : ℤ :=
  ref (frameLabels i j a) (frameLabels i j b) (frameLabels i j c)
private def lastTriple (s : Fin 3) : Fin 3→Role :=
  if s=0 then ![3,4,5] else ![2,3,5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem inputs : ∀ i j : I, conflict i j →
    Function.Injective (frameLabels i j) ∧
    (∀l, frameLabels i j l ∈ marked ∨ frameLabels i j l=i ∨ frameLabels i j l=j) ∧
    (∀ r, 0 < frameTurn i j 0 1 (ray r)) ∧
    (∀r t, r < t → 0 < frameTurn i j 0 (ray r) (ray t)) ∧
    (∀r t, r < t → 0 < frameTurn i j 1 (ray (exchange (frameSwap i) r))
      (ray (exchange (frameSwap i) t))) ∧
    frameTurn i j (lastTriple (frameSwap i) 0) (lastTriple (frameSwap i) 1)
      (lastTriple (frameSwap i) 2) < 0 := by decide +kernel

private theorem scale {p : FixedLabel→Point} (matchSeed : Matches p)
    {i j k : I} (ne : ref i j k ≠ 0) :
    0 < (ref i j k : ℝ) * area (place p i) (place p j) (place p k) := by
  exact matchSeed _ _ _ i.isLt j.isLt k.isLt ne

private theorem sign_pos {p : FixedLabel→Point} (matchSeed : Matches p)
    {i j k : I} (positive : 0 < ref i j k) : 0 < area (place p i) (place p j) (place p k) :=
  (mul_pos_iff_of_pos_left (show 0 < (ref i j k:ℝ) by exact_mod_cast positive)).mp
    (scale matchSeed positive.ne')

private theorem sign_neg {p : FixedLabel→Point} (matchSeed : Matches p)
    {i j k : I} (negative : ref i j k < 0) : area (place p i) (place p j) (place p k) < 0 := by
  by_contra! h
  exact (mul_nonpos_of_nonpos_of_nonneg (show (ref i j k:ℝ) ≤ 0 by exact_mod_cast negative.le) h).not_gt
    (scale matchSeed negative.ne)

private theorem determining_at (q : Role→Point) (s : Fin 3) :
    determining q s = area (q (lastTriple s 0)) (q (lastTriple s 1)) (q (lastTriple s 2)) := by
  fin_cases s <;> rfl

/-- Anchors 0,1, the swapped labels 4,5 and any two unmarked labels
from different blocks give a forbidden six-point restriction. -/
theorem conflict_forbids {p : FixedLabel→Point} (matchSeed : Matches p) {i j : I} (bad : conflict i j) :
    ¬Separated (place p ∘ frameLabels i j) := by
  let f := frameLabels i j
  let q := place p ∘ f
  obtain ⟨_,_,high,first,last,negative⟩:=inputs i j bad
  have frame : Frame q (frameSwap i) :=
    ⟨fun r=>sign_pos matchSeed (high r),fun r t rt=>sign_pos matchSeed (first r t rt),
      fun r t rt=>sign_pos matchSeed (last r t rt)⟩
  have fail : determining q (frameSwap i) < 0 := (determining_at q _).trans_lt (sign_neg matchSeed negative)
  intro split
  exact fail.not_gt ((cut_iff frame fail.ne).mp split)

private theorem blocks_agree {p : FixedLabel→Point} (seed : Matches p) {B : Finset I} (core : marked ⊆ B)
    (split : InSplit (place p) B) {i j : I} (im : i∈B) (jm : j∈B) (io : i∉marked) (jo : j∉marked) (ij : i < j) :
    block i=block j := by
  by_contra different
  let f:=frameLabels i j
  have bad : conflict i j := ⟨io,jo,ij,different⟩
  obtain ⟨T,z,ambient,h,tfit,members⟩:=split
  obtain ⟨inj,present,_⟩:=inputs i j bad
  let e : Role ↪ ℕ := ⟨fun k=>h (f k),h.injective.comp inj⟩
  have inside (k : Role) : f k∈B := by
    rcases present k with old|same|same
    · exact core old
    · change frameLabels i j k∈B;rw [same];exact im
    · change frameLabels i j k∈B;rw [same];exact jm
  apply conflict_forbids seed bad
  apply E107SplitInheritance.six_inherits T (turnColor ambient) z tfit _ e
  · exact fun k=>(members _ (inside k)).1
  · intro a b c
    change decide (0 < area (ambient (h (f a))) (ambient (h (f b))) (ambient (h (f c)))) = _
    rw [(members _ (inside a)).2,(members _ (inside b)).2,(members _ (inside c)).2]
    rfl

theorem one_block {p : FixedLabel→Point} (matchSeed : Matches p) {B : Finset I}
    (core : marked⊆B) (split : InSplit (place p) B) : ∃ b, B⊆kept b := by
  by_cases someUnmarked : ∃i∈B,i∉marked
  · obtain ⟨i,im,io⟩:=someUnmarked
    refine ⟨block i,?_⟩
    intro j jm
    by_cases old : j∈marked
    · exact mem_union_left _ old
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,old,?_⟩
    rcases lt_trichotomy j i with less|rfl|more
    · exact blocks_agree matchSeed core split jm im old io less
    · rfl
    · exact (blocks_agree matchSeed core split im jm io old more).symm
  · exact ⟨0,fun i im=>mem_union_left _ (by_contra (fun miss=>someUnmarked ⟨i,im,miss⟩))⟩

private def spine : ℕ→Tree
  | 0 => .leaf
  | n+1 => .cut false false .leaf (spine n)

private def laterTree (n : ℕ) := Tree.cut false true .leaf (.cut true true (spine 2) (spine n))
private def hostTree : Fin 4→Tree :=
  ![.cut false true .leaf (.cut true false (.cut false true .leaf (spine 1)) (spine 1)),
    laterTree 2,laterTree 3,laterTree 5]
private def leaves : Fin 4 → Array I :=
  ![#[0,1,2,3,4,5],#[0,1,4,5,6,7,8],#[0,1,4,5,9,10,11,12],#[0,1,4,5,13,14,15,16,17,18]]
private def name (b : Fin 4) (i : ℕ) : I := (leaves b)[i]!
private def slotOf (b : Fin 4) (i : I) : ℕ :=
  if i ∈ kept b then ((kept b).filter (· < i)).card else 19+i.val
private noncomputable def model (b : Fin 4) : Color :=
  fun i j k=>decide (0 < ref (name b i) (name b j) (name b k))

private noncomputable instance decConsistency (C : Color) (T : Tree) (z : ℕ) : Decidable (T.Consistent C z) := by
  induction T generalizing z with
  | leaf => exact isTrue trivial
  | cut s t A B la rb =>
    letI mx : Decidable (Mixed C (A.span z) (B.span (z+A.size)) s t) := by unfold Mixed; infer_instance
    letI cl := la z
    letI cr := rb (z+A.size)
    change Decidable (Mixed C (A.span z) (B.span (z+A.size)) s t ∧ A.Consistent C z ∧ B.Consistent C (z+A.size))
    infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem hosts : ∀ b : Fin 4, (hostTree b).Consistent (model b) 0 ∧
    Function.Injective (slotOf b) ∧ (∀i∈kept b, slotOf b i < (hostTree b).size ∧ name b (slotOf b i)=i) ∧
    (kept b).card ≤ 10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem reference_general : ∀ i j k : I, i≠j → i≠k → j≠k → ref i j k≠0 := by decide +kernel

private theorem same {p : FixedLabel→Point} (matchSeed : Matches p) (i j k : I) :
    decide (0 < area (place p i) (place p j) (place p k)) = decide (0 < ref i j k) := by
  by_cases zero : ref i j k=0
  · have repeatLabel : i=j ∨ i=k ∨ j=k := by
      by_contra! distinct
      exact reference_general i j k distinct.1 distinct.2.1 distinct.2.2 zero
    rw [zero]
    rcases repeatLabel with rfl|rfl|rfl <;> simp [area,mul_comm]
  rcases lt_or_gt_of_ne zero with neg|pos
  · rw [decide_eq_false (sign_neg matchSeed neg).not_gt,decide_eq_false neg.not_gt]
  · rw [decide_eq_true (sign_pos matchSeed pos),decide_eq_true pos]

/-- Each of the four full blocks can be retained, with both anchors and
twins, in one explicit signed split tree of its own size. -/
theorem block_fits {p : FixedLabel→Point} (matchSeed : Matches p) {B : Finset I} {b : Fin 4}
    (sub : B⊆kept b) : InSplit (place p) B := by
  obtain ⟨tree,inj,loc,_⟩:=hosts b
  let y (i : ℕ) := place p (name b i)
  let h : I ↪ ℕ := ⟨slotOf b,inj⟩
  have eq : turnColor y=model b := by funext i j k;exact same matchSeed _ _ _
  refine ⟨hostTree b,0,y,h,eq.symm ▸ tree,?_⟩
  intro i im
  obtain ⟨bound,eqi⟩:=loc i (sub im)
  refine ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa [h] using bound⟩,congrArg (place p) eqi⟩

/-- Exact characterization of the portions of the fixed seed that embed
when all four marked labels are retained. -/
theorem marked_iff {p : FixedLabel→Point} (matchSeed : Matches p) {B : Finset I} (core : marked⊆B) :
    InSplit (place p) B ↔ ∃ b, B⊆kept b :=
  ⟨one_block matchSeed core,fun ⟨_,sub⟩=>block_fits matchSeed sub⟩

theorem marked_bound {p : FixedLabel→Point} (matchSeed : Matches p) {B : Finset I} (core : marked⊆B)
    (split : InSplit (place p) B) : B.card ≤ 10 := by
  obtain ⟨b,sub⟩:=one_block matchSeed core split
  exact (card_le_card sub).trans (hosts b).2.2.2

theorem attained_ten {p : FixedLabel→Point} (matchSeed : Matches p) :
    (kept 3).card=10 ∧ marked⊆kept 3 ∧ InSplit (place p) (kept 3) :=
  ⟨by decide +kernel,subset_union_left,block_fits matchSeed (Subset.rfl)⟩

/-- This seed cannot be present in any recursively homogeneous signed
split host, regardless of the host's cardinality or largest convex polygon. -/
theorem seed_forbidden {p : FixedLabel→Point} (matchSeed : Matches p) :
    ¬InSplit (place p) univ := by
  intro present
  have bound:=marked_bound matchSeed (subset_univ _) present
  simp at bound

#print axioms conflict_forbids
#print axioms marked_iff
#print axioms marked_bound
#print axioms attained_ten
#print axioms seed_forbidden
end E107SeedSplitMinor
