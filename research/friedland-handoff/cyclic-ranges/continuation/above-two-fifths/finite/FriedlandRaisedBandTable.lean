import FriedlandRaisedFusion
import Friedland464
import Friedland475
import Friedland507
import Friedland510
import Friedland511
import Friedland520
import Friedland521
import Friedland522
import Friedland523
import Friedland524

/-! Checked stretches on the neighboring raised two-fifths lines. Each
source of rank in the finite case table is constructed or supplied explicitly. -/

namespace FriedlandRaisedFinite
open Arxiv.«0805.3777»



private def splitRows : Array Fusion := #[
  ⟨537,3,⟨195,1747,1747,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1]⟩,⟨342,3012,3064,[8,7,7,7,7,7,7,7,7,5]⟩⟩,
  ⟨547,7,⟨199,1783,1783,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1]⟩,⟨348,3066,3118,[7,7,7,7,7,7,7,7,7,6]⟩⟩,
  ⟨582,2,⟨194,1738,1738,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2]⟩,⟨388,3407,3476,[8,8,8,8,8,8,8,8,5]⟩⟩,
  ⟨594,7,⟨198,1774,1774,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2]⟩,⟨396,3479,3548,[8,8,8,8,8,8,8,8,5]⟩⟩,
  ⟨597,8,⟨199,1783,1783,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2]⟩,⟨398,3497,3566,[8,8,8,8,8,8,8,8,5]⟩⟩,
  ⟨620,8,⟨198,1774,1774,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3]⟩,⟨422,3703,3781,[5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩⟩,
  ⟨650,1,⟨265,2348,2374,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2]⟩,⟨385,3380,3449,[8,8,8,8,8,8,8,8,8,8,8,7]⟩⟩,
  ⟨666,7,⟨197,1765,1765,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4]⟩,⟨469,4107,4202,[6,6,6,6,6,6,6,6,6,6,6,3]⟩⟩,
  ⟨669,8,⟨198,1774,1774,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4]⟩,⟨471,4125,4220,[8,8,8,8,8,8,8,8,5]⟩⟩,
  ⟨691,7,⟨197,1765,1765,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,5]⟩,⟨494,4322,4426,[6,6,6,6,6,6,6,6,6,6,6,3]⟩⟩,
  ⟨714,7,⟨197,1765,1765,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,5]⟩,⟨517,4520,4632,[7,7,5,5,5,5,5,5,5,5,5,5,5]⟩⟩,
  ⟨738,7,⟨222,1980,1989,[8,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3]⟩,⟨516,4511,4623,[8,7,7,7,7,7,7,7,7,7,7]⟩⟩,
  ⟨739,7,⟨197,1765,1765,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,6]⟩,⟨542,4735,4856,[8,8,8,8,8,8,8,8,5]⟩⟩,
  ⟨890,1,⟨265,2348,2374,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩,⟨625,5444,5599,[8,8,8,8,8,8,8,8,8,8,8,7]⟩⟩,
  ⟨1010,1,⟨385,3380,3449,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩,⟨625,5444,5599,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,2]⟩⟩,
  ⟨1180,1,⟨193,1727,1729,[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]⟩,⟨987,8558,8842,[8,8,8,8,8,8,8,8,6]⟩⟩]

private def entry (i : Fin 16) : Fusion := (splitRows[i.val]?).getD default

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem splitProofs : ∀ i : Fin 16, Fuses (entry i) := by
  unfold Fuses Feed direct material level n T count CriticalRationalPackets.Fits
  decide

private abbrev inSplits (b d : ℕ) : Prop := ∃ i : Fin 16, (entry i).width=b ∧ (entry i).shift=d

private abbrev oldPoint (b d : ℕ) : Prop :=
  (b=464 ∧ d=3) ∨
  (b=475 ∧ d=8) ∨
  (b=507 ∧ d=1) ∨
  (b=510 ∧ d=3) ∨
  (b=511 ∧ d=3) ∨
  (b=520 ∧ d=7) ∨
  (b=521 ∧ d=7) ∨
  (b=522 ∧ d=7) ∨
  (b=523 ∧ d=8) ∨
  (b=524 ∧ d=8) ∨
  (b=578 ∧ d=1)

private theorem knownPoint (at578 : IsGenericRank [10,578,5040] 5178) {b d : ℕ} (old : oldPoint b d) :
    IsGenericRank [10,b,n b d] (count b (n b d)) := by
  rcases old with p | p | p | p | p | p | p | p | p | p | p
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland464.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland475.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland507.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland510.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland511.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland520.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland521.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland522.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland523.rank
  · obtain ⟨rfl,rfl⟩:=p;exact Friedland524.rank
  · obtain ⟨rfl,rfl⟩:=p;exact at578

private abbrev admitted (b d : ℕ) : Prop :=
  9*(b-1)<n b d ∨ direct b (n b d) (count b (n b d)) ∨ oldPoint b d ∨ inSplits b d

private theorem rank_of_entry (at578 : IsGenericRank [10,578,5040] 5178)
    {b d : ℕ} (ord : 10 ≤ b) (ok : admitted b d) :
    IsGenericRank [10,b,n b d] (predicted b (n b d)) := by
  by_cases high : 9*(b-1)<n b d
  · rw [predicted,if_pos high];exact unbalanced b _ ord high
  rw [predicted,if_neg high]
  rcases ok with bad|raw|known|⟨i,width,off⟩
  · exact (high bad).elim
  · exact direct_rank raw
  · exact knownPoint at578 known
  · have got:=fusion_rank (entry i) (splitProofs i)
    rwa [width,off] at got

/-- End of the certified initial interval for each of the eight positive lifts. -/
def bound (d : ℕ) : ℕ :=
  if d=1 then 697 else
  if d=2 then 747 else
  if d=3 then 582 else
  if d=4 then 632 else
  if d=5 then 634 else
  if d=6 then 637 else
  if d=7 then 759 else
  if d=8 then 714 else
    0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first1 : ∀ j : Fin 505, admitted (193+j.val) 1 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first2 : ∀ j : Fin 555, admitted (193+j.val) 2 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first3 : ∀ j : Fin 390, admitted (193+j.val) 3 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first4 : ∀ j : Fin 440, admitted (193+j.val) 4 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first5 : ∀ j : Fin 442, admitted (193+j.val) 5 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first6 : ∀ j : Fin 445, admitted (193+j.val) 6 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first7 : ∀ j : Fin 567, admitted (193+j.val) 7 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem first8 : ∀ j : Fin 522, admitted (193+j.val) 8 := by
  unfold admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

/-- Every b from zero through its listed limit, including the low unbalanced widths. -/
theorem bands_of_first_gap (at578 : IsGenericRank [10,578,5040] 5178) (b d : ℕ)
    (pos : 1 ≤ d) (near : d ≤ 8) (cut : b ≤ bound d) :
    IsGenericRank [10,b,n b d] (predicted b (n b d)) := by
  by_cases low : b ≤ 192
  · have u : (10-1)*(b-1)<n b d := by dsimp only [n,T];omega
    rw [predicted,if_pos u];exact small b d low
  apply rank_of_entry at578 (by omega)
  interval_cases d
  · change b ≤ 697 at cut
    have hit:=first1 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 1 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 747 at cut
    have hit:=first2 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 2 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 582 at cut
    have hit:=first3 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 3 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 632 at cut
    have hit:=first4 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 4 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 634 at cut
    have hit:=first5 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 5 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 637 at cut
    have hit:=first6 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 6 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 759 at cut
    have hit:=first7 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 7 at hit
    rwa [show 193+(b-193)=b by omega] at hit
  · change b ≤ 714 at cut
    have hit:=first8 ⟨b-193,by omega⟩
    change admitted (193+(b-193)) 8 at hit
    rwa [show 193+(b-193)=b by omega] at hit

/-- Middle widths left unclassified by this finite packet-and-split ledger on the first lift. -/
def remaining : List ℕ := [698,745,746,747,771,819,939,1011,1037,1058,1059,1083,1105,1106,1132,1178,1179]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
private theorem upperTable : ∀ j : Fin 502,
    (698+j.val) ∈ remaining ∨ admitted (698+j.val) 1 := by
  unfold remaining admitted direct material level n T count CriticalRationalPackets.Fits oldPoint inSplits
  decide

/-- All widths through 1199 on the raised line except the explicitly listed pending cases. -/
theorem first_lift_seed_table (at578 : IsGenericRank [10,578,5040] 5178) (b : ℕ) (hi : b≤1199)
    (covered : b∉remaining) : IsGenericRank [10,b,n b 1] (predicted b (n b 1)) := by
  by_cases early : b≤697
  · exact bands_of_first_gap at578 b 1 (by decide) (by decide) early
  apply rank_of_entry at578 (by omega)
  have entry:=upperTable ⟨b-698,by omega⟩
  change 698+(b-698)∈remaining ∨ admitted (698+(b-698)) 1 at entry
  rw [show 698+(b-698)=b by omega] at entry
  exact entry.resolve_left covered

theorem joined_650 : IsGenericRank [10,650,5659] 5823 := by
  let i : Fin 16 := ⟨6,by decide⟩
  have done:=fusion_rank (entry i) (splitProofs i)
  rw [show (entry i).width=650 by decide,show (entry i).shift=1 by decide] at done
  exact done

end FriedlandRaisedFinite

#print axioms FriedlandRaisedFinite.bands_of_first_gap
#print axioms FriedlandRaisedFinite.first_lift_seed_table
