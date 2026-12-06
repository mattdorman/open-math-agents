import TwoCrossingSourceData
import TwoCrossingInsertion

/-! # Missing comparisons in the stationary two-crossing formula

The geometric prefix omits at least one of the two anchor variables at
eleven flank/observer ranks. Copying the other anchor value onto an
unused variable makes the two signs agree without changing any queried
literal. The sorted ranks are part of the certificate. -/
namespace E107UnqueriedCrossingPairs
open Finset
open E107SingleCrossingCounter (PairIndex leftIndex rightIndex Different index)
open E107ZeroCrossing (Label)
open E107TwoCrossingInsertion (segment)
open E107TwoCrossingCounter (mismatches)
open E107TwoCrossSources (geometryPrefix)

def exceptionPairs : Finset (Label × Label) :=
  {(11,20),(14,20),(16,20),(16,23),(15,27),(15,30),(13,31),(15,31),(16,31),(15,32),(16,32)}

def exceptions : Finset PairIndex := {9,12,14,65,132,183,198,200,201,217,218}

set_option maxRecDepth 10000 in
theorem ranks : exceptions.map segment = exceptionPairs ∧ exceptions.card=11 := by decide +kernel

/-- At (15,30) and (15,32) the first anchor sign is absent. -/
def missingLeft (i : PairIndex) : Bool := decide (i=183 ∨ i=217)

/-- At every exception except (15,30) the second anchor sign is absent. -/
def missingRight (i : PairIndex) : Bool := decide (i∈exceptions ∧ i≠183)

private def clauseMask (c : List Sat.Literal) : ℕ :=
  c.foldr (fun l bits => (1 <<< index l) ||| bits) 0

def occurrenceMask (f : Sat.Fmla) : ℕ :=
  f.foldr (fun c bits => clauseMask c ||| bits) 0

private theorem clause_bit {l : Sat.Literal} {c : List Sat.Literal} (mem : l∈c) :
    (clauseMask c).testBit (index l)=true := by
  induction c with
  | nil => cases mem
  | cons h c ih =>
    change ((1 <<< index h) ||| clauseMask c).testBit (index l)=true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp mem with rfl|inside
    · simp
    · simp [ih inside]

theorem queried_bit {f : Sat.Fmla} {c : Sat.Clause} {l : Sat.Literal}
    (hc : c∈f) (hl : List.Mem l c) : (occurrenceMask f).testBit (index l)=true := by
  induction f with
  | nil => cases hc
  | cons x xs ih =>
    change (clauseMask x ||| occurrenceMask xs).testBit (index l)=true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hc with rfl|inside
    · simp [clause_bit hl]
    · simp [ih inside]

private def anchorMask (onlyQueried : Bool) : ℕ :=
  (List.finRange 221).foldr (fun i bits =>
    let a := if onlyQueried && missingLeft i then 0 else 1 <<< leftIndex i.val
    let b := if onlyQueried && missingRight i then 0 else 1 <<< rightIndex i.val
    a ||| b ||| bits) 0

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
/-- This equality scans every literal of every geometric clause once. -/
theorem prefix_mask : occurrenceMask geometryPrefix &&& anchorMask false = anchorMask true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mask_bits : ∀ i : PairIndex,
    (anchorMask false).testBit (leftIndex i.val)=true ∧ (anchorMask false).testBit (rightIndex i.val)=true ∧
    (anchorMask true).testBit (leftIndex i.val)=(!missingLeft i) ∧
    (anchorMask true).testBit (rightIndex i.val)=(!missingRight i) := by decide +kernel

/-- Exact presence of both input variables at every one of the 221 ranks. -/
theorem anchor_occurrences (i : PairIndex) :
    (occurrenceMask geometryPrefix).testBit (leftIndex i.val)=(!missingLeft i) ∧
    (occurrenceMask geometryPrefix).testBit (rightIndex i.val)=(!missingRight i) := by
  obtain ⟨a,b,c,d⟩ := mask_bits i
  have left := congrArg (fun bits : ℕ => bits.testBit (leftIndex i.val)) prefix_mask
  have right := congrArg (fun bits : ℕ => bits.testBit (rightIndex i.val)) prefix_mask
  exact ⟨by simpa only [Nat.testBit_and,a,Bool.and_true,c] using left,
    by simpa only [Nat.testBit_and,b,Bool.and_true,d] using right⟩

private def rightCopies := (exceptions.erase 183).image (fun i => rightIndex i.val)

/-- One hidden left input copies its right partner. The other ten
exceptions copy the left input onto their hidden right partner. -/
def redirect (k : ℕ) : ℕ :=
  if k=leftIndex 183 then rightIndex 183 else if k∈rightCopies then k-18 else k

def patched (v : Sat.Valuation) : Sat.Valuation := fun k => v (redirect k)

set_option maxRecDepth 10000 in
private theorem redirect_pair : ∀ i : PairIndex, if i∈exceptions then
    redirect (leftIndex i.val)=redirect (rightIndex i.val)
  else redirect (leftIndex i.val)=leftIndex i.val ∧ redirect (rightIndex i.val)=rightIndex i.val := by
  decide +kernel

theorem remaining_mismatches (v : Sat.Valuation) :
    mismatches (patched v) = mismatches v \ exceptions := by
  ext i
  simp only [mismatches,mem_filter,mem_sdiff,mem_univ,true_and]
  by_cases h : i∈exceptions
  · have eq := if_pos h ▸ redirect_pair i
    simp [Different,patched,h,(eq : redirect (leftIndex i.val)=redirect (rightIndex i.val))]
  · obtain ⟨left,right⟩ := if_neg h ▸ redirect_pair i
    simp [Different,patched,left,right,h]

private theorem same_on_queried {k : ℕ} (used : (occurrenceMask geometryPrefix).testBit k=true) :
    redirect k=k := by
  unfold redirect
  split
  · rename_i eq
    subst k
    change (occurrenceMask geometryPrefix).testBit (leftIndex (183 : PairIndex).val)=true at used
    rw [(anchor_occurrences 183).1] at used
    contradiction
  split
  · rename_i mem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    obtain ⟨ne,inside⟩ := mem_erase.mp hi
    rw [(anchor_occurrences i).2] at used
    simp [missingRight,inside,ne] at used
  · rfl

/-- Patching uses the literal positions in the entire geometric prefix,
including its affine circuit clauses. -/
theorem preserved (v : Sat.Valuation) (sat : v.satisfies_fmla geometryPrefix) :
    (patched v).satisfies_fmla geometryPrefix := by
  have lift (c : List Sat.Literal)
      (agree : ∀ l∈c, redirect (index l)=index l) :
      v.satisfies c → (patched v).satisfies c := by
    induction c with
    | nil => exact id
    | cons l xs ih =>
      have head := agree l (.head _)
      intro yes no
      apply ih (fun x hx => agree x (.tail _ hx))
      apply yes
      cases l with
      | pos k =>
        change ¬v (redirect k) at no
        change redirect k=k at head
        rwa [head] at no
      | neg k =>
        change v (redirect k) at no
        change redirect k=k at head
        rwa [head] at no
  exact ⟨fun c hc => lift c (fun l hl => same_on_queried (queried_bit hc hl)) (sat.prop c hc)⟩

#print axioms ranks
#print axioms prefix_mask
#print axioms anchor_occurrences
#print axioms remaining_mismatches
#print axioms preserved
end E107UnqueriedCrossingPairs
