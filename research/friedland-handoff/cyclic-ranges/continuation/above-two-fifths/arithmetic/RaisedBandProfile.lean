import RaisedBandArithmetic

/-! Explicit maximal upward band with unchanged secant dimension count
for every critical width on the first raised two-fifths parallel. -/

namespace FriedlandRaised

open FriedlandTwoFifths (price third)

abbrev residueErr (s : ℕ) := (43*(s+8))%5
abbrev G (s d : ℕ) := 5*d-residueErr s
abbrev stableBand (s : ℕ) :=
  if FriedlandPeriod120.lowCharge s then 0 else (48*(s%24)+25*residueErr s)/125
abbrev lastBonus (s : ℕ) :=
  if FriedlandPeriod120.lowCharge s then 0 else
    let g:=G s (stableBand s+1)
    (384+g)*(s%24)/(25*g-48*(s%24))
abbrev band (b : ℕ) := stableBand (b%120) + if b≤lastBonus (b%120) then 1 else 0

private theorem residue_test {b s : ℕ} (phase : b%120=s) (notLow : ¬ FriedlandPeriod120.lowCharge s)
    (critical : 195≤b) (d : ℕ) (pos : 0<d) :
    predicted b d=price b ↔ (25*G s d-48*(s%24))*b≤(384+G s d)*(s%24) := by
  have old:=FriedlandCompleteLine.count_eq b (by omega)
  unfold FriedlandCompleteLine.closedRank at old
  rw [phase,if_neg notLow,Nat.sub_zero] at old
  change price b=baseline b at old
  have form:=linear_threshold b d 0 pos
  dsimp only at form
  simp only [Nat.mul_zero,Nat.add_zero] at form
  change predicted b d≤baseline b ↔
    (25*(5*d-(43*(b+8))%5)-48*(b%24))*b ≤ (384+(5*d-(43*(b+8))%5))*(b%24) at form
  rw [←old,show b%24=s%24 by omega,show (43*(b+8))%5=residueErr s by dsimp only [residueErr];omega] at form
  have mono:=monotone_from_line b d
  exact (show predicted b d=price b ↔ predicted b d≤price b by omega).trans form

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem limits : ∀ s : Fin 120,
    let x:=s.val%24
    let L:=stableBand s.val
    lastBonus s.val≤5317 ∧ L≤9 ∧ (195≤lastBonus s.val → L≤8) ∧
    (¬FriedlandPeriod120.lowCharge s.val →
      (L=0 ∨ 25*G s.val L≤48*x) ∧
      48*x<25*G s.val (L+1) ∧
      (384+G s.val (L+2))*x<195*(25*G s.val (L+2)-48*x)) := by decide

/-- Exact largest displacement preserving the original count. Each residue
has one eventual width, with a computable initial one-slice extension. -/
theorem full_band_iff (b d : ℕ) (critical : 195≤b) :
    predicted b d=price b ↔ d≤band b := by
  let s:=b%120
  let x:=s%24
  let L:=stableBand s
  have size : s<120 := Nat.mod_lt _ (by decide)
  obtain ⟨_,_,_,tab⟩ := limits ⟨s,size⟩
  have criterion (k : ℕ) := same_band b k
  have nozero : predicted b 0=price b := by
    apply (same_band b 0).2
    simp only [Nat.mul_zero];exact Nat.zero_le _
  by_cases low : FriedlandPeriod120.lowCharge s
  · have base : L=0 := by dsimp only [L,stableBand];rw [if_pos low]
    have endAt : lastBonus s=0 := by dsimp only [lastBonus];rw [if_pos low]
    have ans : band b=0 := by change L+(if b≤lastBonus s then 1 else 0)=0;rw [base,endAt,if_neg (by omega)]
    have old := price_one b critical
    have jj : jump s := Or.inr low
    change predicted b 1=price b+(if jump s then 1 else 0) at old
    rw [if_pos jj] at old
    have bad : ¬codim b≤ slack b := by
      intro h
      have p := (criterion 1).2 (by simpa only [Nat.mul_one] using h)
      omega
    rw [ans]
    constructor
    · intro hit
      have h := (criterion d).1 hit
      by_contra! pos
      have pay := Nat.mul_le_mul_left (codim b) (show 1≤d by omega)
      rw [Nat.mul_one] at pay;omega
    · intro small;simpa only [show d=0 by omega] using nozero
  · obtain ⟨small,above,more⟩ := tab low
    change L=0 ∨ 25*G s L≤48*x at small
    change 48*x<25*G s (L+1) at above
    change (384+G s (L+2))*x<195*(25*G s (L+2)-48*x) at more
    have lowHit : predicted b L=price b := by
      rcases small with zero|room
      · rw [zero];exact nozero
      · by_cases zero : L=0
        · rw [zero];exact nozero
        · apply (residue_test (s:=s) rfl low critical L (by omega)).2
          change (25*G s L-48*x)*b ≤ (384+G s L)*x
          rw [Nat.sub_eq_zero_of_le room,Nat.zero_mul]
          exact Nat.zero_le _
    have next : predicted b (L+1)=price b ↔ b≤lastBonus s := by
      rw [residue_test (s:=s) rfl low critical (L+1) (by omega)]
      dsimp only [lastBonus];rw [if_neg low]
      rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt above),Nat.mul_comm b]
    have highMiss : ¬predicted b (L+2)=price b := by
      intro got
      have bad := (residue_test (s:=s) rfl low critical (L+2) (by omega)).1 got
      change (25*G s (L+2)-48*x)*b ≤ (384+G s (L+2))*x at bad
      have lower := Nat.mul_le_mul_right (25*G s (L+2)-48*x) critical
      rw [Nat.mul_comm (25*G s (L+2)-48*x) b] at bad
      omega
    let k:=band b
    have bracket : predicted b k=price b ∧ ¬predicted b (k+1)=price b := by
      change (predicted b (L+(if b≤lastBonus s then 1 else 0))=price b ∧
        ¬predicted b (L+(if b≤lastBonus s then 1 else 0)+1)=price b)
      by_cases extra : b≤lastBonus s
      · rw [if_pos extra];exact ⟨next.2 extra,highMiss⟩
      · rw [if_neg extra,Nat.add_zero];exact ⟨lowHit,fun e=>extra (next.1 e)⟩
    have left := (criterion k).1 bracket.1
    have right : slack b < codim b*(k+1) := by
      by_contra! bad;exact bracket.2 ((criterion (k+1)).2 bad)
    rw [criterion d]
    change codim b*d≤ slack b ↔ d≤k
    constructor
    · intro inside
      by_contra! larger
      have bad := Nat.mul_le_mul_left (codim b) (show k+1≤d by omega)
      omega
    · intro within
      exact (Nat.mul_le_mul_left (codim b) within).trans left

theorem band_size (b : ℕ) (critical : 195≤b) : band b≤9 := by
  obtain ⟨_,cap,bonus,_⟩ := limits ⟨b%120,Nat.mod_lt _ (by decide)⟩
  change stableBand (b%120)≤9 at cap
  change 195≤lastBonus (b%120) → stableBand (b%120)≤8 at bonus
  unfold band
  split
  · rename_i hb
    have fine:=bonus (critical.trans hb)
    omega
  · omega

theorem stable_from (b : ℕ) (large : 5318≤b) : band b=stableBand (b%120) := by
  have cap := (limits ⟨b%120,Nat.mod_lt _ (by decide)⟩).1
  change lastBonus (b%120)≤5317 at cap
  unfold band;rw [if_neg (by omega),Nat.add_zero]

theorem last_band_anomaly : band 5317=5 ∧ stableBand (5317%120)=4 := by decide

end FriedlandRaised

#print axioms FriedlandRaised.full_band_iff
#print axioms FriedlandRaised.band_size
#print axioms FriedlandRaised.stable_from
#print axioms FriedlandRaised.last_band_anomaly
