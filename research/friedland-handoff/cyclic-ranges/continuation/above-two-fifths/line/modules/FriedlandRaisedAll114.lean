import RaisedBackfillSources
import FriedlandRaisedBandTable

/-! The 114 nonexceptional first-lift classes from the first critical width
onward. The finite prefix uses smaller diagonal witnesses, heterogeneous
interaction rectangles or verified finite bands, and the tail uses the
published phase-dependent donor schedules. -/
namespace FriedlandRaisedBackfill
open Arxiv.«0805.3777» FriedlandTwoFifths FriedlandRaisedDonors FriedlandAnchorTable
open FriedlandRaised (predicted)
open FriedlandRaisedFinite (direct first_lift_seed_table remaining)

local instance finiteFitsDec (h A B n r t d e : ℕ) : Decidable (CriticalRationalPackets.Fits h A B n r t d e) := by
  unfold CriticalRationalPackets.Fits
  infer_instance

/-- A second construction of the first packet gap, using the two smaller
middle widths 193 and 385. The first cross is paid by unit-spread rectangles,
and the second cross uses the positive-surplus square. -/
theorem analytic578 : IsGenericRank [10,578,5040] 5178 := by
  have w:=from_sources (b:=578) [(193,1729),(385,3380)] (by decide +kernel)
  exact w

/-- Two finite members of exceptional residue 99 already have source lists. -/
theorem early99 :
    IsGenericRank [10,819,7113] 7337 ∧ IsGenericRank [10,1059,9177] 9487 := by
  constructor
  · exact from_sources (b:=819) [(193,1729),(626,5453)] (by decide +kernel)
  · exact from_sources (b:=1059) [(337,2967),(337,2967),(385,3380)] (by decide +kernel)

private def sourceTable : Array (ℕ × List (ℕ × ℕ)) := #[
  (771,[(193,1729),(193,1729),(385,3380)]),
  (1011,[(337,2967),(337,2967),(337,2967)]),
  (1037,[(193,1728),(193,1728),(217,1935),(217,1935),(217,1935)]),
  (1132,[(265,2348),(867,7526)]),
  (1204,[(193,1728),(337,2967),(337,2967),(337,2967)]),
  (1252,[(241,2141),(337,2967),(337,2967),(337,2967)]),
  (1612,[(217,1935),(385,3380),(505,4412),(505,4412)]),
  (1732,[(361,3173),(457,3999),(457,3999),(457,3999)]),
  (1852,[(265,2347),(1587,13718)]),
  (2092,[(361,3173),(577,5031),(577,5031),(577,5031)]),
  (2212,[(529,4618),(529,4618),(577,5031),(577,5031)]),
  (2332,[(313,2760),(2019,17433)]),
  (2452,[(433,3792),(2019,17433)]),
  (2692,[(649,5650),(649,5650),(697,6063),(697,6063)]),
  (2812,[(217,1935),(865,7508),(865,7508),(865,7508)]),
  (2932,[(481,4205),(817,7095),(817,7095),(817,7095)]),
  (3052,[(601,5237),(817,7095),(817,7095),(817,7095)]),
  (3172,[(217,1935),(985,8540),(985,8540),(985,8540)]),
  (3292,[(337,2967),(985,8540),(985,8540),(985,8540)]),
  (3412,[(601,5237),(937,8127),(937,8127),(937,8127)]),
  (3532,[(721,6269),(937,8127),(937,8127),(937,8127)]),
  (3652,[(217,1935),(985,8540),(1225,10604),(1225,10604)]),
  (3772,[(601,5237),(1057,9159),(1057,9159),(1057,9159)]),
  (3892,[(721,6269),(1057,9159),(1057,9159),(1057,9159)]),
  (4012,[(841,7301),(1057,9159),(1057,9159),(1057,9159)]),
  (4132,[(361,3173),(1225,10604),(2546,21965)]),
  (4252,[(721,6269),(1177,10191),(1177,10191),(1177,10191)]),
  (4372,[(841,7301),(1177,10191),(1177,10191),(1177,10191)]),
  (4492,[(721,6269),(1225,10604),(2546,21965)]),
  (4612,[(841,7301),(1225,10604),(2546,21965)]),
  (4732,[(841,7301),(1297,11223),(1297,11223),(1297,11223)]),
  (4852,[(961,8333),(1297,11223),(1297,11223),(1297,11223)]),
  (5212,[(961,8333),(1417,12255),(1417,12255),(1417,12255)]),
  (5332,[(1081,9365),(1417,12255),(1417,12255),(1417,12255)]),
  (5452,[(385,3379),(5067,43646)]),
  (5572,[(961,8333),(1537,13287),(1537,13287),(1537,13287)]),
  (5692,[(1081,9365),(1537,13287),(1537,13287),(1537,13287)]),
  (5812,[(1201,10397),(1537,13287),(1537,13287),(1537,13287)]),
  (5932,[(961,8333),(1657,14319),(1657,14319),(1657,14319)]),
  (6052,[(1081,9365),(1657,14319),(1657,14319),(1657,14319)]),
  (6172,[(1201,10397),(1657,14319),(1657,14319),(1657,14319)]),
  (6292,[(1321,11429),(1657,14319),(1657,14319),(1657,14319)])]

private def cell (i : Fin 42) : ℕ × List (ℕ × ℕ) := (sourceTable[i.val]?).getD default

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem witnesses : ∀ i : Fin 42, Valid (cell i).1 (cell i).2 := by decide +kernel

private abbrev listed (b : ℕ) : Prop := ∃ i : Fin 42, (cell i).1=b

private abbrev finiteTest (b : ℕ) : Prop :=
  Hard (b%120) ∨ Good b ∨ ready b ∨ (b ≤ 1199 ∧ b∉remaining) ∨
    direct b (third b+1) (predicted b 1) ∨ listed b

private def Run (s n : ℕ) : Prop := ∀ j : Fin n,finiteTest (s+j.val)

private theorem appendRuns (s u v : ℕ) (x : Run s u) (y : Run (s+u) v) : Run s (u+v) := by
  intro i
  by_cases low : i.val < u
  · exact x ⟨i.val,low⟩
  · have eq : s+u+(i.val-u)=s+i.val := by omega
    have h:=y ⟨i.val-u,by have := i.isLt;omega⟩
    simpa only [eq] using h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase195 : Run 195 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase315 : Run 315 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase435 : Run 435 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase555 : Run 555 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase675 : Run 675 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase795 : Run 795 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase915 : Run 915 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1035 : Run 1035 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1155 : Run 1155 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1275 : Run 1275 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1395 : Run 1395 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1515 : Run 1515 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1635 : Run 1635 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1755 : Run 1755 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1875 : Run 1875 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase1995 : Run 1995 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2115 : Run 2115 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2235 : Run 2235 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2355 : Run 2355 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2475 : Run 2475 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2595 : Run 2595 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2715 : Run 2715 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2835 : Run 2835 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase2955 : Run 2955 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3075 : Run 3075 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3195 : Run 3195 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3315 : Run 3315 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3435 : Run 3435 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3555 : Run 3555 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3675 : Run 3675 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3795 : Run 3795 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase3915 : Run 3915 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4035 : Run 4035 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4155 : Run 4155 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4275 : Run 4275 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4395 : Run 4395 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4515 : Run 4515 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4635 : Run 4635 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4755 : Run 4755 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4875 : Run 4875 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase4995 : Run 4995 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5115 : Run 5115 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5235 : Run 5235 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5355 : Run 5355 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5475 : Run 5475 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5595 : Run 5595 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5715 : Run 5715 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5835 : Run 5835 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase5955 : Run 5955 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase6075 : Run 6075 120 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem phase6195 : Run 6195 98 := by
  unfold Run finiteTest direct FriedlandRaisedFinite.material FriedlandRaisedFinite.level
    FriedlandRaisedFinite.count CriticalRationalPackets.Fits listed
  decide +kernel

private theorem finite_test (b : ℕ) (lo : 195 ≤ b) (hi : b ≤ 6292) : finiteTest b := by
  have all : Run 195 6098 := (appendRuns 195 3840 2258 (appendRuns 195 1920 1920 (appendRuns 195 960 960 (appendRuns 195 480 480 (appendRuns 195 240 240 (appendRuns 195 120 120 phase195 phase315) (appendRuns 435 120 120 phase435 phase555)) (appendRuns 675 240 240 (appendRuns 675 120 120 phase675 phase795) (appendRuns 915 120 120 phase915 phase1035))) (appendRuns 1155 480 480 (appendRuns 1155 240 240 (appendRuns 1155 120 120 phase1155 phase1275) (appendRuns 1395 120 120 phase1395 phase1515)) (appendRuns 1635 240 240 (appendRuns 1635 120 120 phase1635 phase1755) (appendRuns 1875 120 120 phase1875 phase1995)))) (appendRuns 2115 960 960 (appendRuns 2115 480 480 (appendRuns 2115 240 240 (appendRuns 2115 120 120 phase2115 phase2235) (appendRuns 2355 120 120 phase2355 phase2475)) (appendRuns 2595 240 240 (appendRuns 2595 120 120 phase2595 phase2715) (appendRuns 2835 120 120 phase2835 phase2955))) (appendRuns 3075 480 480 (appendRuns 3075 240 240 (appendRuns 3075 120 120 phase3075 phase3195) (appendRuns 3315 120 120 phase3315 phase3435)) (appendRuns 3555 240 240 (appendRuns 3555 120 120 phase3555 phase3675) (appendRuns 3795 120 120 phase3795 phase3915))))) (appendRuns 4035 1920 338 (appendRuns 4035 960 960 (appendRuns 4035 480 480 (appendRuns 4035 240 240 (appendRuns 4035 120 120 phase4035 phase4155) (appendRuns 4275 120 120 phase4275 phase4395)) (appendRuns 4515 240 240 (appendRuns 4515 120 120 phase4515 phase4635) (appendRuns 4755 120 120 phase4755 phase4875))) (appendRuns 4995 480 480 (appendRuns 4995 240 240 (appendRuns 4995 120 120 phase4995 phase5115) (appendRuns 5235 120 120 phase5235 phase5355)) (appendRuns 5475 240 240 (appendRuns 5475 120 120 phase5475 phase5595) (appendRuns 5715 120 120 phase5715 phase5835)))) (appendRuns 5955 240 98 (appendRuns 5955 120 120 phase5955 phase6075) phase6195)))
  have t:=all ⟨b-195,by omega⟩
  change finiteTest (195+(b-195)) at t
  rwa [show 195+(b-195)=b by omega] at t

/-- All critical b in 114 residue classes, including every width before the
cofinite donor threshold. The six residue exceptions describe this theorem. -/
theorem all_114 (b : ℕ) (critical : 195 ≤ b) (other : ¬Hard (b%120)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  by_cases high : 6293 ≤ b
  · exact cofinite_114 b high other
  by_cases favorableCharge : Good b
  · exact favorable b critical favorableCharge
  have negative : Negative (b%120) := by
    by_contra fail
    exact favorableCharge ((phase critical).mpr fail)
  have active : Active (b%120) := ⟨negative,other⟩
  obtain hard|finGood|finReady|⟨hi,covered⟩|mat|⟨i,eq⟩ := finite_test b critical (by omega)
  · exact False.elim (other hard)
  · exact favorable b critical finGood
  · exact rank_of_ready b critical active finReady
  · have answer:=first_lift_seed_table analytic578 b hi covered
    have cap:=(FriedlandRaisedFinite.one_critical_iff b).mpr critical
    simpa only [FriedlandRaisedFinite.predicted,if_neg (by omega :
      ¬(10-1)*(b-1)<FriedlandRaisedFinite.n b 1)] using answer
  · exact FriedlandRaisedFinite.direct_rank mat
  · have done:=from_sources (cell i).2 (witnesses i)
    rwa [eq] at done

/-- Including the unbalanced part for these residue classes. -/
theorem all_middle (b : ℕ) (other : ¬Hard (b%120)) :
    IsGenericRank [10,b,third b+1] (FriedlandRaisedFinite.predicted b (third b+1)) := by
  by_cases critical : 195 ≤ b
  · have cap:=(FriedlandRaisedFinite.one_critical_iff b).mpr critical
    simpa only [FriedlandRaisedFinite.predicted,if_neg (by omega :
      ¬(10-1)*(b-1)<FriedlandRaisedFinite.n b 1)] using all_114 b critical other
  · exact FriedlandRaisedFinite.one_all_to_577 b (by omega)

end FriedlandRaisedBackfill
#print axioms FriedlandRaisedBackfill.all_114
#print axioms FriedlandRaisedBackfill.all_middle
#print axioms FriedlandRaisedBackfill.analytic578
#print axioms FriedlandRaisedBackfill.early99
