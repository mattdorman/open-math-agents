import FriedlandMultiwayCofinite

/-! Finite starts on the two-fifths ray. A component is extended to the target
third side using a strip whose individual tiles use at most eight extra fibres.
Different middle components may have different widths and phases. -/

namespace FriedlandSeedCover

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandMultiway (At Seed third charge)

private abbrev capacity (b k : ℕ) := k*b/(b/24)

private theorem strip {b w k : ℕ} (bpos : 192 ≤ b) (small : k ≤ 8)
    (capacityOK : w ≤ capacity b k) : Aug 10 b w 0 0 (w+k) (charge b) := by
  have enough := (Nat.le_div_iff_mul_le (by omega : 0 < b/24)).mp capacityOK
  exact FriedlandCyclicRectangle.rectangle 8 b w (b/24) k (by omega) small
    (Nat.div_le_self _ _) (by simpa only [Nat.mul_comm w (b/24)] using enough)

private theorem many_strips {b k tail : ℕ} (bpos : 192 ≤ b) (small : k ≤ 8)
    (rest : tail ≤ 8) (copies w : ℕ)
    (room : w ≤ copies*capacity b k+capacity b tail) :
    Aug 10 b w 0 0 (w+copies*k+tail) (charge b) := by
  induction copies generalizing w with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using
      (strip bpos rest (by simpa only [Nat.zero_mul,Nat.zero_add] using room))
  | succ copies ih =>
      let last:=min w (capacity b k)
      have leW : last≤w := Nat.min_le_left _ _
      have leK : last≤capacity b k := Nat.min_le_right _ _
      have pay : w-last ≤ copies*capacity b k+capacity b tail := by
        rw [Nat.succ_mul] at room
        dsimp only [last];omega
      have block := split_third (α₁:=0) (α₂:=0) (r₁:=0) (r₂:=0) (γ:=charge b)
        (ih (w-last) pay) (strip bpos small leK)
      have widths : w-last+last=w := Nat.sub_add_cancel leW
      have marks : w-last+copies*k+tail+(last+k)=w+(copies+1)*k+tail := by
        rw [Nat.succ_mul];omega
      simpa only [Nat.add_zero,Nat.zero_add,widths,marks] using block

private abbrev FitsCross (n w z : ℕ) : Prop :=
  w ≤ z ∧ ∃ i : Fin 8,
    let K:=i.val+1
    let k:=z-w
    w ≤ (k/K)*capacity n K+capacity n (k%K)

private theorem cross_of_fits {n w z : ℕ} (big : 192 ≤ n) (fits : FitsCross n w z) :
    Aug 10 n w 0 0 z (charge n) := by
  obtain ⟨wz,i,space⟩:=fits
  let K:=i.val+1
  let k:=z-w
  change w ≤ (k/K)*capacity n K+capacity n (k%K) at space
  have pos : 0<K := by dsimp only [K];omega
  have small : K ≤ 8 := by have := i.isLt;dsimp only [K];omega
  have tail := (Nat.mod_lt k pos).le.trans small
  have chunks := many_strips big small tail (k/K) w space
  have split := Nat.div_add_mod k K
  rw [Nat.mul_comm K (k/K)] at split
  have total : w+(k/K)*K+k%K=z := by dsimp only [k] at *;omega
  rwa [total] at chunks

private theorem stack (parts : List ℕ) (C R : ℕ) (paid : (parts.map charge).sum≤R)
    (blocks : ∀ n ∈ parts, Aug 10 n C (charge n) 0 (R-charge n) 0) :
    Aug 10 parts.sum C (parts.map charge).sum 0 (R-(parts.map charge).sum) 0 := by
  induction parts with
  | nil => simpa using (empty_middle 10 C 0 0 R 0)
  | cons n ns tail =>
      simp only [List.map_cons,List.sum_cons] at paid ⊢
      have one:=blocks n (by simp)
      have rest:=tail (by omega) (fun x hx => blocks x (by simp [hx]))
      let remain:=R-(charge n+(ns.map charge).sum)
      have a : remain+(ns.map charge).sum=R-charge n := by dsimp only [remain];omega
      have b : remain+charge n=R-(ns.map charge).sum := by dsimp only [remain];omega
      rw [←a] at one
      rw [←b] at rest
      exact split_second (r₁:=charge n) (r₂:=(ns.map charge).sum) (α₁:=0) (α₂:=0)
        (β:=remain) (γ₁:=0) (γ₂:=0) one rest

private abbrev Ready (b n : ℕ) : Prop :=
  192 ≤ n ∧ n < b ∧ n ≠ 1032 ∧ third n ≤ third b ∧ charge n ≤ charge b ∧
    FitsCross n (third b-third n) (charge b-charge n)

private theorem glue (b : ℕ) (parts : List ℕ) (width : parts.sum=b)
    (marks : (parts.map charge).sum=charge b)
    (all : ∀ n ∈ parts, At n ∧ Ready b n) : At b := by
  have combined:=stack parts (third b) (charge b) marks.le (by
    intro n mem
    obtain ⟨old,big,_,_,cut,_,fit⟩:=all n mem
    have cross:=cross_of_fits big fit
    have together:=split_third (a:=10) (b:=n) (r₁:=charge n) (r₂:=0) (α₁:=0) (α₂:=0)
      (β₁:=0) (β₂:=charge b-charge n) (γ:=0) old (by simpa only [Nat.zero_add] using cross)
    simpa only [Nat.add_sub_of_le cut,Nat.zero_add,Nat.add_zero] using together)
  simpa only [width,marks,Nat.sub_self] using combined

private abbrev choices (b : ℕ) (j : Fin 7) : List ℕ :=
  match j.val with
  | 0 => [192,b-192]
  | 1 => [193,b-193]
  | 2 => [195,b-195]
  | 3 => [290,b-290]
  | 4 => [312,b-312]
  | 5 => [192,192,b-384]
  | _ => [192,193,b-385]

private abbrev Split (b : ℕ) : Prop := ∃ j : Fin 7,
  let L:=choices b j
  L.sum=b ∧ (L.map charge).sum=charge b ∧ ∀ i : Fin L.length, Ready b (L.get i)

private theorem transpose_912 : At 912 := by
  have w:=CriticalRationalPackets.spans_of_fit (A:=912) (B:=10) (n:=7912) (r:=8170)
    (h:=30) (t:=20) (d:=3) (e:=2) (by decide) (by decide) (by decide) (by
      unfold CriticalRationalPackets.Fits
      decide)
  exact zero_iff_spans.mpr (CriticalRationalPackets.transpose_spans w)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
private theorem finite_budget : ∀ i : Fin 1008,
    let b:=192+i.val
    b=1032 ∨ b=912 ∨ Seed b ∨ Split b := by
  unfold Seed Split Ready FitsCross
  decide

/-- Every width needed below the universal donor threshold has a full
normalized-charge tangent witness, apart from the one separately isolated format. -/
theorem below_1200 {b : ℕ} (lo : 192 ≤ b) (hi : b < 1200) (different : b ≠ 1032) : At b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have record:=finite_budget ⟨b-192,by omega⟩
    dsimp only at record
    rw [show 192+(b-192)=b by omega] at record
    rcases record with miss|rfl|direct|⟨j,width,marks,parts⟩
    · exact False.elim (different miss)
    · exact transpose_912
    · exact FriedlandMultiway.seed_at direct
    · apply glue _ (choices b j) width marks
      intro n mem
      obtain ⟨i,atIndex⟩:=List.mem_iff_get.mp mem
      have good:=parts i
      rw [atIndex] at good
      exact ⟨ih n good.2.1 good.1 (by omega) good.2.2.1,good⟩

theorem exact_except {b : ℕ} (critical : 193 ≤ b)
    (sector : ¬FriedlandPeriod120.lowCharge (b%120)) (different : b ≠ 1032) :
    IsGenericRank [10,b,third b] (FriedlandTwoFifths.price b) := by
  by_cases large : 1200 ≤ b
  · exact FriedlandMultiway.rank_by_width b large sector
  by_cases first : b < 240
  · exact FriedlandTwoFifths.consecutive b critical (by omega)
  have room:=below_1200 (b:=b) (by omega : 192 ≤ b) (by omega) different
  have back:=Nat.div_add_mod b 120
  have shape:=FriedlandMultiway.rank_of_at (m:=b/120) (s:=b%120)
    (Nat.mod_lt _ (by decide)) ((Nat.le_div_iff_mul_le (by decide : 0<120)).mpr (by omega))
    sector (by simpa only [Nat.div_add_mod] using room)
  simpa only [back] using shape

end FriedlandSeedCover

#print axioms FriedlandSeedCover.below_1200
#print axioms FriedlandSeedCover.exact_except
