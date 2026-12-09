import FriedlandRaisedFusion
import FriedlandRaisedOneFinite
import RaisedDonorCoverage
import RaisedAnchorPointwise
import Batteries.Tactic.OpenPrivate

/-! Finite positive-mass donor lists before the periodic selector starts. -/

namespace FriedlandRaisedBackfill
open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented
open FriedlandRaisedFinite (direct direct_witness pure_parts)
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted)
open private FriedlandRaisedDonors.stack from RaisedPositiveDonors
open private FriedlandMultiway.extend from FriedlandMultiway

abbrev crossBudget (i c r C R : ℕ) : Prop :=
  let f:=9*i-r
  let u:=i-24*f
  let t:=C-c
  let k:=(R-r)-t
  let v:=t-24*k
  r ≤ 9*i ∧ 0 < f ∧ t ≤ R-r ∧
    (t ≤ k*(i/f) ∨
      (0 < u ∧ u ≤ f ∧ 0 < v ∧ v*(f ⌈/⌉ u) ≤ k ∧
        i=24*f+u ∧ r=215*f+9*u ∧ t=24*k+v ∧ R-r=25*k+v))

theorem cross {i c r C R : ℕ} (ip : 0 < i) (data : crossBudget i c r C R) :
    Aug 10 i (C-c) 0 0 (R-r) r := by
  let f:=9*i-r;let u:=i-24*f;let t:=C-c;let k:=R-r-t;let v:=t-24*k
  obtain ⟨cap,fp,within,paid|positive⟩:=data
  · have bounds : ∀ z∈List.replicate k (1:ℕ), z ≤ 8 := by
      intro z hz;rw [List.eq_of_mem_replicate hz];decide
    change t ≤ k*(i/f) at paid
    have funds : t ≤ ((List.replicate k (1:ℕ)).map (fun x=>x*i/f)).sum := by
      simpa [List.sum_replicate,nsmul_eq_mul] using paid
    have w:=pure_parts i f t (List.replicate k 1) ip fp bounds funds
    have slots : t+k=R-r := Nat.add_sub_of_le within
    have price : 9*i-f=r := by dsimp only [f];omega
    have ones : (List.replicate k (1:ℕ)).sum=k := by simp [List.sum_replicate]
    rw [ones,slots,price] at w
    exact w
  · exact FriedlandRaisedDonors.cross_of_fits ⟨f,u,k,v,positive⟩

local instance fitsDec (h A B n r t d e : ℕ) : Decidable (CriticalRationalPackets.Fits h A B n r t d e) := by
  unfold CriticalRationalPackets.Fits
  infer_instance

abbrev Source (C R : ℕ) (p : ℕ × ℕ) : Prop :=
  193 ≤ p.1 ∧ p.2 ≤ C ∧ price p.1 ≤ R ∧
    (p.2=third p.1 ∨ direct p.1 p.2 (price p.1)) ∧ crossBudget p.1 p.2 (price p.1) C R

abbrev Valid (b : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  let C:=third b+1;let R:=predicted b 1
  195 ≤ b ∧ b ≤ C ∧ (ps.map Prod.fst).sum=b ∧ ((ps.map Prod.fst).map price).sum=R ∧
    (ps.all (fun p=>decide (Source C R p)))=true

theorem from_sources {b : ℕ} (ps : List (ℕ × ℕ)) (v : Valid b ps) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  obtain ⟨crit,ord,width,marks,all⟩:=v
  have big:=FriedlandRaisedDonors.stack (C:=third b+1) (R:=predicted b 1) (ps.map Prod.fst) price marks.le (by
    intro i member
    obtain ⟨p,mem,eq⟩:=List.mem_map.mp member
    subst i
    have hit : Source (third b+1) (predicted b 1) p := of_decide_eq_true ((List.all_eq_true.mp all) p mem)
    obtain ⟨start,size,budget,src,positive⟩:=hit
    have one : Aug 10 p.1 p.2 (price p.1) 0 0 0 := by
      rcases src with e|w
      · rw [e];exact zero_iff_spans.mpr
          (FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic
            (FriedlandCompleteLine.critical p.1 start))
      · exact direct_witness w
    exact FriedlandMultiway.extend size one (cross (by omega) positive))
  rw [width,marks,Nat.sub_self] at big
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega) ord rfl
    (zero_iff_spans.mp big)

end FriedlandRaisedBackfill
#print axioms FriedlandRaisedBackfill.from_sources
