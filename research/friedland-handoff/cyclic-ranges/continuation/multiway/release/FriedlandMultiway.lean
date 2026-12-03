import FriedlandTwoFifthsPropagation
import Batteries.Tactic.OpenPrivate

/-! Simultaneous middle-axis blocks for the fixed two-fifths line. -/

namespace FriedlandMultiway

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open private FriedlandPeriod120.middle FriedlandPeriod120.save_one from FriedlandTwoFifthsPropagation

abbrev third (b : ℕ) := FriedlandTwoFifths.third b
abbrev charge (b : ℕ) := FriedlandPeriod120.charge b
abbrev At (b : ℕ) := Aug 10 b (third b) (charge b) 0 0 0
abbrev Donor (d : ℕ) := Aug 10 (24*d) (third (24*d)) (215*d) 0 0 0

/-- A donor's shifted third side must accommodate the residual block's
true phase, not a fixed integer intercept shared by every donor. -/
abbrev Credit (b d : ℕ) : Prop :=
  25*third b+24*(215*d) ≤ 24*charge b+25*third (24*d)

private theorem shifted_third (b k : ℕ) : third (b+120*k)=third b+1032*k := by
  unfold third FriedlandTwoFifths.third;omega

private theorem shifted_charge (b k : ℕ) : charge (b+120*k)=charge b+1075*k := by
  unfold charge FriedlandPeriod120.charge;omega

theorem credit_periodic (b d k : ℕ) : Credit (b+120*k) d ↔ Credit b d := by
  unfold Credit
  rw [shifted_third,shifted_charge]
  omega

/-- Phase three donors have maximal credit at every middle width. -/
theorem max_credit (b d : ℕ) (phase : d%5=3) : Credit b d := by
  unfold Credit third FriedlandTwoFifths.third charge FriedlandPeriod120.charge
  omega

private theorem save_one_many (d t r : ℕ) (cap : 25*t ≤ 24*r) :
    Aug 10 (24*d) t 0 0 r (215*d) := by
  have tr : t ≤ r := by omega
  have short:=FriedlandPeriod120.save_one t (r-t) (by omega)
  rw [Nat.add_sub_of_le tr] at short
  have start:=empty_middle 10 t 0 0 (r-0) 0
  have joined:=repeat_middle (L:=r) (r₀:=0) (m:=0) start short d (by simp)
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.mul_comm d 24,Nat.mul_comm d 215] using joined

private theorem extend {a b c C r R : ℕ} (cut : c ≤ C) (old : Aug a b c r 0 0 0)
    (extra : Aug a b (C-c) 0 0 (R-r) r) : Aug a b C r 0 (R-r) 0 := by
  have joined := split_third (a:=a) (b:=b) (r₁:=r) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=0) (β₂:=R-r) (γ:=0) old (by simpa only [Nat.zero_add] using extra)
  simpa only [Nat.add_sub_of_le cut,Nat.add_zero,Nat.zero_add] using joined

/-- Combine donors only after every donor has independently reached the
full target's third dimension. Intermediate floor phases impose no constraint. -/
private theorem stack (ds : List ℕ) {C R : ℕ} (bounded : 215*ds.sum ≤ R)
    (each : ∀ d ∈ ds, Aug 10 (24*d) C (215*d) 0 (R-215*d) 0) :
    Aug 10 (24*ds.sum) C (215*ds.sum) 0 (R-215*ds.sum) 0 := by
  induction ds with
  | nil => simpa only [List.sum_nil,Nat.mul_zero,Nat.sub_zero] using empty_middle 10 C 0 0 R 0
  | cons d ds ih =>
    simp only [List.sum_cons,Nat.mul_add] at bounded ⊢
    have head:=each d (by simp)
    have tail:=ih (by omega) (fun x hx => each x (by simp [hx]))
    let beta:=R-(215*d+215*ds.sum)
    have hb : beta+215*ds.sum=R-215*d := by dsimp only [beta];omega
    have tb : beta+215*d=R-215*ds.sum := by dsimp only [beta];omega
    rw [←hb] at head
    rw [←tb] at tail
    exact split_second (r₁:=215*d) (r₂:=215*ds.sum) (α₁:=0) (α₂:=0)
      (β:=beta) (γ₁:=0) (γ₂:=0) head tail

/-- Add any collection of full donors after checking the two scalar
interactions. A donor index d denotes 24d middle coordinates and 215d points. -/
theorem transfer {b k : ℕ} (ds : List ℕ) (size : ds.sum=5*k)
    (start : At b) (ready : ∀ d ∈ ds, Donor d ∧ Credit b d) : At (b+120*k) := by
  let C:=third b+1032*k
  let R:=charge b+1075*k
  have endC : third (b+120*k)=C := shifted_third b k
  have endR : charge (b+120*k)=R := shifted_charge b k
  have mid := FriedlandPeriod120.middle b
  have empty:=swap_last_two (empty_middle 10 b 0 0 (charge b-0) 0)
  have copies:=repeat_third (L:=charge b) (r₀:=0) (m:=0) empty mid k (by simp)
  have residual : Aug 10 b (C-third b) 0 0 (R-charge b) (charge b) := by
    simpa only [C,R,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.sub_zero,
                Nat.mul_comm k 1032,Nat.mul_comm k 1075] using copies
  have shifted := extend (show third b ≤ C by dsimp only [C];omega) start residual
  have totalB : 24*ds.sum=120*k := by rw [size];ring
  have totalR : 215*ds.sum=1075*k := by rw [size];ring
  have donors : Aug 10 (24*ds.sum) C (215*ds.sum) 0 (R-215*ds.sum) 0 := by
    apply stack ds (by dsimp only [R];omega)
    intro d member
    obtain ⟨w,credit⟩:=ready d member
    have dim : d ≤ ds.sum := List.le_sum_of_mem member
    have width : 24*d ≤ b+120*k := by omega
    have fits : 215*d ≤ R := by dsimp only [R];omega
    have side : third (24*d) ≤ C := by rw [←endC]; unfold third FriedlandTwoFifths.third;omega
    have money : 25*(C-third (24*d)) ≤ 24*(R-215*d) := by
      change 25*third b+24*(215*d) ≤ 24*charge b+25*third (24*d) at credit
      dsimp only [C,R] at *;omega
    exact extend side w (save_one_many d _ _ money)
  have front : R-charge b=215*ds.sum := by dsimp only [R];omega
  have rear : R-215*ds.sum=charge b := by dsimp only [R];omega
  rw [front] at shifted
  rw [rear] at donors
  have joined:=split_second (r₁:=charge b) (r₂:=215*ds.sum) (α₁:=0) (α₂:=0)
    (β:=0) (γ₁:=0) (γ₂:=0) (by simpa only [Nat.zero_add] using shifted)
                              (by simpa only [Nat.zero_add] using donors)
  unfold At
  rw [endC,endR,←totalB]
  simpa only [R,totalR,Nat.zero_add,Nat.add_zero] using joined

end FriedlandMultiway

#print axioms FriedlandMultiway.max_credit
#print axioms FriedlandMultiway.transfer
