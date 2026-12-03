import FriedlandMultiwayCofinite
import RaisedRayArithmetic
import Batteries.Tactic.OpenPrivate

/-! A cone of sharp propagation by compatible zero-mass donors. -/

namespace FriedlandRaisedDonors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open private FriedlandPeriod120.middle from FriedlandTwoFifthsPropagation
open private FriedlandMultiway.extend FriedlandMultiway.save_one_many FriedlandMultiway.stack from FriedlandMultiway
open private FriedlandMultiway.menu from FriedlandMultiwayCofinite

private theorem expand_third_fibres {a b c β γ Γ : ℕ} (under : γ≤Γ)
    (old : Aug a b c 0 0 β γ) : Aug a b c 0 0 β Γ := by
  have empty := empty_middle a c 0 0 β (Γ-γ)
  have pair := split_second (b₁:=b) (b₂:=0) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
    (β:=β) (γ₁:=γ) (γ₂:=Γ-γ) (by simpa only [Nat.add_zero] using old)
    (by simpa only [Nat.add_zero] using empty)
  simpa only [Nat.add_zero,Nat.add_sub_of_le under] using pair

private theorem advance {b c r k : ℕ} (ds : List ℕ) (size : ds.sum=5*k)
    (forward : 68≤c) (mass : FriedlandPeriod120.charge b≤r) (credit : 25*c≤24*r+1720)
    (start : Aug 10 b c r 0 0 0)
    (ready : ∀ d∈ds, FriedlandMultiway.Donor d ∧ d%5=3) :
    Aug 10 (b+120*k) (c+1032*k) (r+1075*k) 0 0 0 := by
  let C:=c+1032*k
  let R:=r+1075*k
  have tile:=expand_third_fibres mass (FriedlandPeriod120.middle b)
  have empty:=swap_last_two (empty_middle 10 b 0 0 (r-0) 0)
  have copies:=repeat_third (L:=r) (r₀:=0) (m:=0) empty tile k (by simp)
  have side : Aug 10 b (C-c) 0 0 (R-r) r := by
    simpa only [C,R,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
      Nat.sub_zero,Nat.mul_comm k 1032,Nat.mul_comm k 1075] using copies
  have moved := FriedlandMultiway.extend (by dsimp only [C];omega : c≤C) start side
  have width : 24*ds.sum=120*k := by rw [size];ring
  have points : 215*ds.sum=1075*k := by rw [size];ring
  have donors : Aug 10 (24*ds.sum) C (215*ds.sum) 0 (R-215*ds.sum) 0 := by
    apply FriedlandMultiway.stack ds (by dsimp only [R];omega)
    intro d member
    obtain ⟨complete,optimal⟩:=ready d member
    have fits:=List.le_sum_of_mem member
    have target : third (24*d)≤C := by dsimp only [C,third];omega
    have good : 25*third (24*d)=24*(215*d)+1720 := by unfold third;omega
    have cash : 25*(C-third (24*d))≤24*(R-215*d) := by dsimp only [C,R] at *;omega
    exact FriedlandMultiway.extend target complete (FriedlandMultiway.save_one_many d _ _ cash)
  have front : R-r=215*ds.sum := by dsimp only [R];omega
  have rear : R-215*ds.sum=r := by dsimp only [R];omega
  rw [front] at moved;rw [rear] at donors
  have both:=split_second (r₁:=r) (r₂:=215*ds.sum) (α₁:=0) (α₂:=0) (β:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using moved) (by simpa only [Nat.zero_add] using donors)
  simpa only [C,R,width,points,Nat.zero_add] using both

private theorem eight_steps {b c r : ℕ} (forward : 68≤c)
    (mass : FriedlandPeriod120.charge b≤r) (credit : 25*c≤24*r+1720)
    (start : Aug 10 b c r 0 0 0) (j : ℕ) (small : j<8) :
    Aug 10 (b+120*(8+j)) (c+1032*(8+j)) (r+1075*(8+j)) 0 0 0 := by
  have tested : ∀ i : Fin 8, (FriedlandMultiway.menu i.val).sum=5*(8+i.val) ∧
      (FriedlandMultiway.menu i.val).all (fun d=>decide (d=8 ∨ d=13 ∨ d=18))=true := by decide
  obtain ⟨size,list⟩:=tested ⟨j,small⟩
  apply advance (FriedlandMultiway.menu j) size forward mass credit start
  intro d member
  have safe:=of_decide_eq_true ((List.all_eq_true.mp list) d member)
  exact ⟨FriedlandMultiway.perfect_donors d safe,by rcases safe with rfl|rfl|rfl <;> decide⟩

/-- Full-sharp propagation of an arbitrary third coordinate and point count
in the two scalar half-spaces. The propagator covers every period shift k≥8. -/
theorem donor_cone {b c r : ℕ} (width : 68≤c) (mass : FriedlandPeriod120.charge b≤r)
    (potential : 25*c≤24*r+1720) (start : Aug 10 b c r 0 0 0) (k : ℕ) (large : 8≤k) :
    Aug 10 (b+120*k) (c+1032*k) (r+1075*k) 0 0 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases short : k<16
    · have run:=eight_steps width mass potential start (k-8) (by omega)
      rwa [show 8+(k-8)=k by omega] at run
    · have previous:=ih (k-8) (by omega) (by omega)
      have price : FriedlandPeriod120.charge (b+120*(k-8))≤r+1075*(k-8) := by
        unfold FriedlandPeriod120.charge at mass ⊢;omega
      have run:=eight_steps (by omega : 68≤c+1032*(k-8)) price (by omega) previous 0 (by decide)
      simpa only [show b+120*(k-8)+120*(8+0)=b+120*k by omega,
        show c+1032*(k-8)+1032*(8+0)=c+1032*k by omega,
        show r+1075*(k-8)+1075*(8+0)=r+1075*k by omega] using run

/-- Favorable phase for donors on the previously proved line. -/
abbrev Good (b : ℕ) := 25*(third b+1)≤24*predicted b 1+1720

private abbrev Seed (b : ℕ) :=
  let c:=third b+1
  let r:=predicted b 1
  let H:=9*(b-1)+1-r
  11≤b ∧ b≤c ∧ c≤r ∧ r+H=9*(b-1)+1 ∧
    (H=0 ∨ H=1 ∨ H=2 ∨ (3≤H ∧
      ((10+2*H≤b+1 ∧ (r-c)*((b+8)%H-7)≤r*(10+b+c-2)-10*b*c) ∨
        ∃ d : Fin 5, CriticalRationalPackets.Fits H b 10 c r ((b+8)%H) d.val (d.val*((b+8)%H)/H))))

private theorem build_seed {b : ℕ} (cell : Seed b) :
    Aug 10 b (third b+1) (predicted b 1) 0 0 0 := by
  let c:=third b+1
  let r:=predicted b 1
  let H:=9*(b-1)+1-r
  obtain ⟨ordered,bc,cr,level,low|one|two|⟨height,⟨wide,slack⟩|⟨d,fit⟩⟩⟩:=cell
  · exact FriedlandLowMidpoint.height_zero _ _ _ _ cr (by omega)
  · exact FriedlandIntegralGroups.one_count _ _ _ _ (by decide) ordered (by omega) rfl
  · exact FriedlandLowMidpoint.height_two _ _ _ _ (by decide) (by omega) (by omega) rfl
  · apply zero_iff_spans.mpr
    have packet := (FriedlandNeighborPackets.packet_iff (a:=10) (b:=b) (c:=c) (r:=r) (H:=H)
      (by decide) (by omega) height wide level rfl).mpr
      (by simpa only [show 10+b-2=b+8 by omega] using slack)
    obtain ⟨t,d,e,hit⟩:=packet
    exact CriticalRationalPackets.spans_of_fit height cr level hit
  · have swapped : r+H=(b-1)*(10-1)+1 := by rw [Nat.mul_comm (b-1)];exact level
    have witness:=CriticalRationalPackets.spans_of_fit height cr swapped fit
    exact zero_iff_spans.mpr (CriticalRationalPackets.transpose_spans witness)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem start_table : ∀ s : Fin 120, Seed (240+s.val) := by
  unfold Seed CriticalRationalPackets.Fits;decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem prefix_table : ∀ s : Fin 1005, Good (195+s.val) → Seed (195+s.val) := by
  unfold Good Seed CriticalRationalPackets.Fits;decide

/-- The 56 favorable phase classes work at every critical middle width. -/
theorem favorable (b : ℕ) (critical : 195≤b) (good : Good b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  have span : Aug 10 b (third b+1) (predicted b 1) 0 0 0 := by
    by_cases early : b<1200
    · have record:=prefix_table ⟨b-195,by omega⟩
      rw [show 195+(b-195)=b by omega] at record
      exact build_seed (record good)
    · let m:=b/120-2
      let s:=b%120
      let b₀:=240+s
      have split : b=b₀+120*m := by dsimp only [s,m,b₀];omega
      have sm : s<120 := Nat.mod_lt _ (by decide)
      have hit:=build_seed (start_table ⟨s,sm⟩)
      have bc : 195≤b₀ := by dsimp only [b₀];omega
      have costs : predicted b 1=predicted b₀ 1+1075*m := by
        rw [FriedlandRaised.critical_count b critical,FriedlandRaised.critical_count b₀ bc]
        unfold FriedlandRaised.affine
        rw [show b₀%120=b%120 by dsimp only [b₀,s];omega]
        unfold FriedlandRaised.baseline;omega
      have sides : third b+1=third b₀+1+1032*m := by unfold third;omega
      have paid : FriedlandPeriod120.charge b₀≤predicted b₀ 1 := by
        rw [FriedlandRaised.critical_count b₀ bc]
        unfold FriedlandRaised.affine FriedlandRaised.baseline FriedlandPeriod120.charge;omega
      have enough : 25*(third b₀+1)≤24*predicted b₀ 1+1720 := by
        change 25*(third b+1)≤24*predicted b 1+1720 at good
        omega
      have next:=donor_cone (by unfold third;omega : 68≤third b₀+1) paid enough hit m (by dsimp only [m];omega)
      rw [←split,←sides,←costs] at next
      exact next
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by unfold third;omega) rfl (zero_iff_spans.mp span)

theorem good_count : ((List.range 120).filter (fun s=>decide (Good (240+s)))).length=56 := by decide

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.donor_cone
#print axioms FriedlandRaisedDonors.favorable
#print axioms FriedlandRaisedDonors.good_count
