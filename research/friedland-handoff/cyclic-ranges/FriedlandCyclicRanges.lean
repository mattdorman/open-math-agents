import FriedlandNeighborWidths
import Friedland430Wrapped
import Friedland431Wrapped

/-! Closing whole intervals of the two-fifths line from a finite list of cyclic endpoint certificates. -/

namespace FriedlandCyclicRanges

open Arxiv.«0805.3777» FriedlandPeriodCore
open FriedlandTwoFifths (third price)

private abbrev height (b : ℕ) := 9*(b-1)+1-price b
private abbrev cap (b : ℕ) := FriedlandNeighborEndpoints.top 10 b (price b)
private abbrev sideConditions (b n : ℕ) : Prop :=
  10 ≤ b ∧ b ≤ n ∧ n ≤ price b ∧ 3 ≤ height b ∧
  price b+height b=9*(b-1)+1 ∧ 10*b*n ⌈/⌉ (10+b+n-2)=price b
private abbrev material (b n : ℕ) : Prop :=
  let H:=height b
  let r:=price b
  let s:=(b+8)%H
  (10+2*H ≤ b+1 ∧ (r-n)*(s-7) ≤ r*(10+b+n-2)-10*b*n) ∨
    ∃ d : Fin 5, CriticalRationalPackets.Fits H b 10 n r s d.val (d.val*s/H)
private abbrev five (b : ℕ) : Prop := b=464 ∨ b=475 ∨ b=507 ∨ b=510 ∨ b=511

private theorem rank_from_material {b n : ℕ} (sides : sideConditions b n) (budget : material b n) :
    IsGenericRank [10,b,n] (price b) := by
  obtain ⟨ab,bn,nr,hh,lvl,count⟩ := sides
  rcases budget with ⟨wide,paid⟩ | ⟨d,packet⟩
  · exact FriedlandNeighborPackets.rank_of_slack (by decide) ab bn hh wide lvl count
      (by simpa only [show 10+b-2=b+8 by omega] using paid)
  · have flipped : price b+height b=(b-1)*(10-1)+1 := by
      rw [Nat.mul_comm (b-1) (10-1)];exact lvl
    have spans := CriticalRationalPackets.spans_of_fit hh nr flipped packet
    exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) ab bn count.symm
      (CriticalRationalPackets.transpose_spans spans)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem rounded_table : ∀ j : Fin 238,
    let b:=432+j.val
    sideConditions b (third b) ∧ material b (third b) := by
  unfold sideConditions material CriticalRationalPackets.Fits
  decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
private theorem top_table : ∀ j : Fin 88,
    let b:=432+j.val
    b ≤ third b ∧ third b ≤ cap b ∧ sideConditions b (cap b) ∧ (five b ∨ material b (cap b)) := by
  unfold sideConditions material CriticalRationalPackets.Fits five cap FriedlandNeighborEndpoints.top
  decide

/-- Every middle width from 432 through 669 on the rounded line is certified.
Some rows use packets built by transposing the two base axes. -/
theorem rounded_tail (b : ℕ) (lo : 432 ≤ b) (hi : b ≤ 669) :
    IsGenericRank [10,b,third b] (price b) := by
  have entry:=rounded_table ⟨b-432,by omega⟩
  change sideConditions (432+(b-432)) (third (432+(b-432))) ∧ _ at entry
  rw [show 432+(b-432)=b by omega] at entry
  exact rank_from_material entry.1 entry.2

/-- Including the two cyclic endpoints removes both intervening holes. -/
theorem all_rounded_from_ends (at430 : IsGenericRank [10,430,3766] 3852)
    (at431 : IsGenericRank [10,431,3775] 3861) (b : ℕ) (lo : 193 ≤ b) (hi : b ≤ 669) :
    IsGenericRank [10,b,third b] (price b) := by
  rcases (show b≤429 ∨ b=430 ∨ b=431 ∨ 432≤b by omega) with old|rfl|rfl|nextWidth
  · exact FriedlandTwoFifths.consecutive b lo old
  · exact at430
  · exact at431
  · exact rounded_tail b nextWidth hi

/-- The top third dimension and the entire corresponding rank plateau. -/
def Plateau (b : ℕ) : Prop :=
  let N:=FriedlandNeighborEndpoints.top 10 b (price b)
  b ≤ third b ∧ third b ≤ N ∧ IsGenericRank [10,b,N] (price b) ∧
    ∀ n, b ≤ n → n ≤ N → 10*b*n ⌈/⌉ (10+b+n-2)=price b → IsGenericRank [10,b,n] (price b)

private theorem from_top {b : ℕ} (bc : b ≤ third b) (up : third b ≤ cap b)
    (rank : IsGenericRank [10,b,cap b] (price b)) : Plateau b := by
  refine ⟨bc,up,rank,?_⟩
  intro n _ small count
  exact CriticalHigher.generic_rank_project small (by omega) count rank

/-- Below the next obstruction, the two cyclic proofs suffice for every top plateau. -/
theorem top_to_463 (at430 : IsGenericRank [10,430,3766] 3852)
    (at431 : IsGenericRank [10,431,3775] 3861) (b : ℕ) (lo : 193 ≤ b) (hi : b ≤ 463) : Plateau b := by
  rcases (show b≤429 ∨ b=430 ∨ b=431 ∨ 432≤b by omega) with old|rfl|rfl|nextWidth
  · exact FriedlandTwoFifths.plateaus b lo old
  · exact from_top (by decide) (by decide) at430
  · exact from_top (by decide) (by decide) at431
  · have entry:=top_table ⟨b-432,by omega⟩
    dsimp only at entry
    rw [show 432+(b-432)=b by omega] at entry
    obtain ⟨bc,up,sides,fit⟩:=entry
    have miss : ¬five b := by unfold five;omega
    exact from_top bc up (rank_from_material sides (fit.resolve_left miss))

/-- Five cyclic top certificates cover every remaining plateau through b=519. -/
theorem top_to_519 (at430 : IsGenericRank [10,430,3766] 3852)
    (at431 : IsGenericRank [10,431,3775] 3861)
    (at464 : IsGenericRank [10,464,4062] 4157) (at475 : IsGenericRank [10,475,4161] 4256)
    (at507 : IsGenericRank [10,507,4430] 4542) (at510 : IsGenericRank [10,510,4457] 4569)
    (at511 : IsGenericRank [10,511,4466] 4578)
    (b : ℕ) (lo : 193 ≤ b) (hi : b ≤ 519) : Plateau b := by
  by_cases old : b ≤ 463
  · exact top_to_463 at430 at431 b lo old
  have entry:=top_table ⟨b-432,by omega⟩
  dsimp only at entry
  rw [show 432+(b-432)=b by omega] at entry
  obtain ⟨bc,up,sides,fit⟩:=entry
  apply from_top bc up
  rcases fit with exc|ok
  · rcases exc with rfl|rfl|rfl|rfl|rfl
    · exact at464
    · exact at475
    · exact at507
    · exact at510
    · exact at511
  · exact rank_from_material sides ok

/-- At the next two breaks, even allowing all rational packet rates in
both orientations leaves a capacity deficit. -/
theorem next_gaps :
    let fails (b n r h : ℕ) :=
      ¬(∃ t d e, CriticalRationalPackets.Fits h 10 b n r t d e) ∧
      ¬(∃ t d e, CriticalRationalPackets.Fits h b 10 n r t d e)
    price 520=4659 ∧ cap 520=4547 ∧ fails 520 4547 4659 13 ∧
      third 670=5830 ∧ price 670=6002 ∧ cap 670=5830 ∧ fails 670 5830 6002 20 := by
  intro fails
  refine ⟨by decide,by decide,⟨?_,?_⟩,by decide,by decide,by decide,⟨?_,?_⟩⟩
  · intro pack
    have bad := (FriedlandNeighborPackets.packet_iff (a:=10) (b:=520) (c:=4547) (r:=4659) (H:=13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp pack
    exact (by decide : ¬((4659-4547)*((10+520-2)%13-(10-3)) ≤ 4659*(10+520+4547-2)-10*520*4547)) bad
  · rintro ⟨t,d,e,_,small,_,donor,pos,split,pay,_,budget⟩
    change t ≤ 8 at small
    change 2*d+1 ≤ 10 at donor
    change 13*e ≤ d*t at pay
    change d*4659 ≤ 112*(d*41+e) at budget
    have cap := Nat.mul_le_mul_left d small
    have bound : d ≤ 4 := by omega
    interval_cases d <;> omega
  · intro pack
    have bad := (FriedlandNeighborPackets.packet_iff (a:=10) (b:=670) (c:=5830) (r:=6002) (H:=20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp pack
    exact (by decide : ¬((6002-5830)*((10+670-2)%20-(10-3)) ≤ 6002*(10+670+5830-2)-10*670*5830)) bad
  · rintro ⟨_,d,e,_,_,_,donor,_,split,_,_,budget⟩
    change 2*d+1 ≤ 10 at donor
    change d*6002 ≤ 172*(d*34+e) at budget
    omega

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.rounded_tail
#print axioms FriedlandCyclicRanges.all_rounded_from_ends
#print axioms FriedlandCyclicRanges.top_to_463
#print axioms FriedlandCyclicRanges.top_to_519
#print axioms FriedlandCyclicRanges.next_gaps

namespace FriedlandCyclicRanges

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)

/-- All 477 consecutive middle widths on the rounded 2/5 line, using the
two checked cyclic endpoint theorems at b=430 and b=431. -/
theorem rounded_193_669 (b : ℕ) (lo : 193 ≤ b) (hi : b ≤ 669) :
    IsGenericRank [10,b,third b] (price b) :=
  all_rounded_from_ends Case430.Friedland430.rank Case431.Friedland431.rank b lo hi

/-- Every top and all third widths in its rank plateau through b=463. -/
theorem plateaus_193_463 (b : ℕ) (lo : 193 ≤ b) (hi : b ≤ 463) : Plateau b :=
  top_to_463 Case430.Friedland430.rank Case431.Friedland431.rank b lo hi

theorem exact_count_431 (n : ℕ) : 10*431*n ⌈/⌉ (10+431+n-2)=3861 ↔ 3766 ≤ n ∧ n ≤ 3775 := by
  have positive : 0<10+431+n-2 := by omega
  have lower : 10*431*n ⌈/⌉ (10+431+n-2) ≤ 3860 ↔ 10*431*n ≤ (10+431+n-2)*3860 :=
    ceilDiv_le_iff_le_mul positive
  have upper : 10*431*n ⌈/⌉ (10+431+n-2) ≤ 3861 ↔ 10*431*n ≤ (10+431+n-2)*3861 :=
    ceilDiv_le_iff_le_mul positive
  omega

/-- Every third width on the 3,861-point plateau has that generic rank. -/
theorem plateau_at_431 (n : ℕ) (lo : 3766 ≤ n) (hi : n ≤ 3775) :
    IsGenericRank [10,431,n] 3861 :=
  FriedlandPeriodCore.CriticalHigher.generic_rank_project hi (by omega)
    ((exact_count_431 n).mpr ⟨lo,hi⟩) Case431.Friedland431.rank

end FriedlandCyclicRanges

#print axioms FriedlandCyclicRanges.rounded_193_669
#print axioms FriedlandCyclicRanges.plateaus_193_463
#print axioms FriedlandCyclicRanges.exact_count_431
#print axioms FriedlandCyclicRanges.plateau_at_431
