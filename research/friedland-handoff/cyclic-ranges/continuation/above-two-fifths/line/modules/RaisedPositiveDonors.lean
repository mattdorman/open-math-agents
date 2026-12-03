import RaisedPositiveCross
import RaisedRayArithmetic
import FriedlandCompleteLine
import SeventyConverse
import Batteries.Tactic.OpenPrivate

/-! Gluing arbitrary positive-surplus sources at the full raised dimension. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted)
open private FriedlandMultiway.extend from FriedlandMultiway

private theorem stack {C R : ℕ} (parts : List ℕ) (r : ℕ→ℕ)
    (paid : (parts.map r).sum ≤ R) (each : ∀ i∈parts, Aug 10 i C (r i) 0 (R-r i) 0) :
    Aug 10 parts.sum C (parts.map r).sum 0 (R-(parts.map r).sum) 0 := by
  induction parts with
  | nil => simpa only [List.map_nil,List.sum_nil,Nat.sub_zero] using empty_middle 10 C 0 0 R 0
  | cons i rest ih =>
    simp only [List.map_cons,List.sum_cons] at paid ⊢
    have head:=each i (by simp)
    have tail:=ih (by omega) (fun j member=>each j (List.mem_cons_of_mem _ member))
    let spare:=R-(r i+(rest.map r).sum)
    have headSlots : spare+(rest.map r).sum=R-r i := by dsimp only [spare];omega
    have tailSlots : spare+r i=R-(rest.map r).sum := by dsimp only [spare];omega
    rw [←headSlots] at head
    rw [←tailSlots] at tail
    exact split_second (r₁:=r i) (r₂:=(rest.map r).sum) (α₁:=0) (α₂:=0) (β:=spare) (γ₁:=0) (γ₂:=0) head tail

/-- For a target of any third dimension, possibly overlapping heterogeneous
source third dimensions are extended before joining their middle coordinates.
The source point counts sum to exactly the target count. -/
theorem list_span (parts : List ℕ) (c r : ℕ→ℕ) (C R : ℕ) (marks : (parts.map r).sum=R)
    (each : ∀ i∈parts, c i ≤ C ∧ Aug 10 i (c i) (r i) 0 0 0 ∧ CrossFits i (c i) (r i) C R) :
    Aug 10 parts.sum C R 0 0 0 := by
  have combined := stack parts r marks.le (by
    intro i member
    obtain ⟨within,start,fit⟩:=each i member
    exact FriedlandMultiway.extend within start (cross_of_fits fit))
  simpa only [marks,Nat.sub_self] using combined

/-- An explicit list of sharp sources on the completed two-fifths line
certifies the predicted rank one third coordinate above it. -/
theorem rank_from_list (b : ℕ) (parts : List ℕ) (critical : 195 ≤ b)
    (width : parts.sum=b) (marks : (parts.map price).sum=predicted b 1)
    (each : ∀ i∈parts, 193 ≤ i ∧ CrossFits i (third i) (price i) (third b+1) (predicted b 1)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  have witness:=list_span parts third price (third b+1) (predicted b 1) marks (by
    intro i member
    obtain ⟨old,fit⟩:=each i member
    have inside := List.le_sum_of_mem member
    rw [width] at inside
    have tangent:=FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic (FriedlandCompleteLine.critical i old)
    exact ⟨by unfold third;omega,zero_iff_spans.mpr tangent,fit⟩)
  rw [width] at witness
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by unfold third;omega) rfl (zero_iff_spans.mp witness)

/-- The two-anchor specialization of list gluing. -/
theorem rank_from_pair (b i j : ℕ) (critical : 195 ≤ b) (leftCritical : 193 ≤ i) (rightCritical : 193 ≤ j)
    (width : i+j=b) (marks : price i+price j=predicted b 1)
    (left : CrossFits i (third i) (price i) (third b+1) (predicted b 1))
    (right : CrossFits j (third j) (price j) (third b+1) (predicted b 1)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  apply rank_from_list b [i,j] critical (by simpa using width) (by simpa using marks)
  intro a member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact ⟨leftCritical,left⟩
  · exact ⟨rightCritical,right⟩

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.list_span
#print axioms FriedlandRaisedDonors.rank_from_list
#print axioms FriedlandRaisedDonors.rank_from_pair
