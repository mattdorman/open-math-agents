import FriedlandSeedCover

/-! Four explicit affine families characterize the remaining problem on the whole two-fifths ray. -/

namespace FriedlandAffineRemainder

open Arxiv.«0805.3777» FriedlandPeriodCore

abbrev onRay (b : ℕ) : Prop :=
  IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b)

/-- All sufficiently large members in the only four sectors of negative mass. -/
def FourFamilies : Prop := ∀ m : ℕ, 6 ≤ m →
  IsGenericRank [10,120*m+23,1032*m+266] (1075*m+206) ∧
  IsGenericRank [10,120*m+70,1032*m+670] (1075*m+627) ∧
  IsGenericRank [10,120*m+71,1032*m+679] (1075*m+636) ∧
  IsGenericRank [10,120*m+95,1032*m+885] (1075*m+851)

theorem high_classes_of_center (center : IsGenericRank [10,1032,8944] 9245)
    {b : ℕ} (critical : 193 ≤ b) (sector : ¬FriedlandPeriod120.lowCharge (b%120)) : onRay b := by
  by_cases same : b=1032
  · subst b;exact center
  · exact FriedlandSeedCover.exact_except critical sector same

private theorem at_phase (m s : ℕ) (small : s < 120) (large : 2 ≤ m) :
    onRay (120*m+s) ↔ IsGenericRank [10,120*m+s,1032*m+43*(s+8)/5]
      (1075*m+FriedlandPeriod120.sharp s) := by
  have third : FriedlandTwoFifths.third (120*m+s)=1032*m+43*(s+8)/5 := by
    unfold FriedlandTwoFifths.third;omega
  unfold onRay
  rw [third,FriedlandPeriod120.price m s small large]

private abbrev Standard (b : ℕ) : Prop :=
  let c:=FriedlandTwoFifths.third b
  let r:=FriedlandTwoFifths.price b
  let H:=9*(b-1)+1-r
  10 ≤ b ∧ b ≤ c ∧ 3 ≤ H ∧ 10+2*H ≤ b+1 ∧ r+H=9*(b-1)+1 ∧
  (r-c)*((10+b-2)%H-7) ≤ r*(10+b+c-2)-10*b*c

private abbrev FiveExceptions (b : ℕ) : Prop := b=430 ∨ b=431 ∨ b=670 ∨ b=671 ∨ b=695

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem initial_table : ∀ i : Fin 480, let b:=240+i.val
    ¬FriedlandPeriod120.lowCharge (b%120) ∨ FiveExceptions b ∨ Standard b := by
  unfold FriedlandPeriod120.lowCharge FiveExceptions Standard
  decide

private theorem initial (e430 : IsGenericRank [10,430,3766] 3852)
    (e431 : IsGenericRank [10,431,3775] 3861) (e670 : IsGenericRank [10,670,5830] 6002)
    (e671 : IsGenericRank [10,671,5839] 6011) (e695 : IsGenericRank [10,695,6045] 6226)
    {b : ℕ} (start : 240 ≤ b) (finish : b < 720) (sector : FriedlandPeriod120.lowCharge (b%120)) :
    onRay b := by
  have cell:=initial_table ⟨b-240,by omega⟩
  dsimp only at cell
  rw [show 240+(b-240)=b by omega] at cell
  rcases cell with nope|exc|good
  · contradiction
  · rcases exc with rfl|rfl|rfl|rfl|rfl
    · exact e430
    · exact e431
    · exact e670
    · exact e671
    · exact e695
  · obtain ⟨ab,bc,height,wide,level,paid⟩:=good
    exact FriedlandNeighborPackets.rank_of_slack (by decide) ab bc height wide level rfl paid

/-- Finite established endpoints and the multiway recurrence reduce *all*
critical middle widths to four explicitly parameterized infinite targets. -/
theorem remaining_iff_of_centers (center : IsGenericRank [10,1032,8944] 9245)
    (e430 : IsGenericRank [10,430,3766] 3852) (e431 : IsGenericRank [10,431,3775] 3861)
    (e670 : IsGenericRank [10,670,5830] 6002) (e671 : IsGenericRank [10,671,5839] 6011)
    (e695 : IsGenericRank [10,695,6045] 6226) :
    (∀ b : ℕ, 193 ≤ b → onRay b) ↔ FourFamilies := by
  constructor
  · intro all m hm
    exact ⟨(at_phase m 23 (by decide) (by omega)).mp (all _ (by omega)),
      (at_phase m 70 (by decide) (by omega)).mp (all _ (by omega)),
      (at_phase m 71 (by decide) (by omega)).mp (all _ (by omega)),
      (at_phase m 95 (by decide) (by omega)).mp (all _ (by omega))⟩
  · intro left b critical
    by_cases high : ¬FriedlandPeriod120.lowCharge (b%120)
    · exact high_classes_of_center center critical high
    · have sector := Classical.not_not.mp high
      by_cases early : b<240
      · exact FriedlandTwoFifths.consecutive b critical (by omega)
      by_cases initialRange : b<720
      · exact initial e430 e431 e670 e671 e695 (by omega) initialRange sector
      let m:=b/120
      have enough : 6 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mpr (by omega)
      obtain ⟨one,two,three,four⟩:=left m enough
      have idb : 120*m+(b%120)=b := Nat.div_add_mod b 120
      rcases sector with h|h|h|h
      · rw [←idb,h]
        exact (at_phase m 23 (by decide) (by omega)).mpr one
      · rw [←idb,h]
        exact (at_phase m 70 (by decide) (by omega)).mpr two
      · rw [←idb,h]
        exact (at_phase m 71 (by decide) (by omega)).mpr three
      · rw [←idb,h]
        exact (at_phase m 95 (by decide) (by omega)).mpr four

end FriedlandAffineRemainder

#print axioms FriedlandAffineRemainder.high_classes_of_center
#print axioms FriedlandAffineRemainder.remaining_iff_of_centers
