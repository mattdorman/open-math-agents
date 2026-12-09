import FriedlandTwoFifthsPropagation
import Batteries.Tactic.OpenPrivate

/-! A one-point generic-rank window at every middle width on Friedland's
critical 10 by b by floor(43(b+8)/5) line. -/

namespace FriedlandTwoFifthsWindow

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandPeriod120
open private FriedlandPeriod120.tile FriedlandPeriod120.middle FriedlandPeriod120.save_one
  FriedlandPeriod120.core from FriedlandTwoFifthsPropagation

abbrev Window (b : ℕ) : Prop :=
  let c:=FriedlandTwoFifths.third b
  let r:=FriedlandTwoFifths.price b
  ∃ U : Set (Holor ℂ [10,b,c]), IsOpen U ∧ Dense U ∧
    ∀ T ∈ U, r ≤ T.cprank ∧ T.cprank ≤ r+1

private theorem extra_middle (s : ℕ) : Aug 10 s 1032 0 0 1075 (charge s+1) := by
  have empty : Aug 10 0 1032 0 0 1075 1 := empty_middle _ _ _ _ _ _
  have more := split_second (a:=10) (c:=1032) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
    (β:=1075) (γ₁:=charge s) (γ₂:=1) (FriedlandPeriod120.middle s) empty
  simpa only [Nat.add_zero] using more

private theorem extra_third (s : ℕ) :
    Aug 10 120 (rise s) 0 0 (charge s+1) 1075 := by
  let t:=rise s
  let v:=charge s+1
  have cap : 25*t ≤ 24*v := by dsimp only [t,v,rise,charge];omega
  have tv : t ≤ v := by omega
  have piece := FriedlandPeriod120.save_one t (v-t) (by omega)
  rw [Nat.add_sub_of_le tv] at piece
  have start := empty_middle 10 t 0 0 (v-0) 0
  have join := repeat_middle (L:=v) (r₀:=0) (m:=0) start piece 5 (by simp)
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.sub_zero] using join

private abbrev ExtraRoom (m s : ℕ) : Prop :=
  FriedlandOffsetGluing.Shift 10 120 1032 68 1075 s (rise s) (charge s+1) m

private abbrev Seed (m s : ℕ) : Prop :=
  let b:=120*m+s
  let c:=1032*m+68+rise s
  let r:=1075*m+(charge s+1)
  let H:=9*(b-1)+1-r
  11 ≤ b ∧ c ≤ r ∧ r+H=9*(b-1)+1 ∧
    ((H=1 ∧ 10*b*c ≤ (10+b+c-2)*r) ∨
     (2 ≤ H ∧ 5*H ≤ 10+b-2 ∧ r ≤ (r-c)*(1+(10+b-2)/H)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private theorem initial : ∀ i : Fin 120, missedSlice i.val → Seed 2 i.val ∧ Seed 3 i.val := by decide

private theorem from_seed {m s : ℕ} (seed : Seed m s) : ExtraRoom m s := by
  let b:=120*m+s
  let c:=1032*m+68+rise s
  let r:=1075*m+(charge s+1)
  let H:=9*(b-1)+1-r
  obtain ⟨ab,cr,level,room⟩:=seed
  change 11 ≤ b at ab
  change c ≤ r at cr
  change r+H=9*(b-1)+1 at level
  change Aug 10 b c r 0 0 0
  rcases room with ⟨one,vol⟩|⟨two,wide,capacity⟩
  · change H=1 at one
    exact FriedlandIntegralGroups.one_volume 10 b c r (by decide) ab
      (by change r=9*(b-1);omega) vol
  · have ord := CriticalLargeAxis.ordinary_linear_raw H 10 b two (by decide) (by omega) wide
    dsimp only at ord
    rw [show (10-1)*(b-1)+1-H=r by change 9*(b-1)+1-H=r;omega] at ord
    exact FriedlandIntegralGroups.of_ordinary cr capacity ord

private theorem propagated (m s : ℕ) (small : s < 120) (large : 2 ≤ m)
    (miss : missedSlice s) : ExtraRoom m s := by
  have seeds := initial ⟨s,small⟩ miss
  induction m using Nat.strong_induction_on with
  | h m prior =>
    by_cases two : m=2
    · subst m;exact from_seed seeds.1
    by_cases three : m=3
    · subst m;exact from_seed seeds.2
    have before:=prior (m-2) (by omega) (by omega)
    have both:=FriedlandOffsetGluing.add FriedlandPeriod120.tile (extra_middle s) (extra_third s)
      before FriedlandPeriod120.core
    rwa [show m-2+2=m by omega] at both

/-- The extra point stays with the initial residue block while every
subsequent scale increment uses the exact charge of the neutral core. -/
theorem missed_classes (m s : ℕ) (small : s < 120) (large : 2 ≤ m)
    (miss : missedSlice s) : Window (120*m+s) := by
  let b:=120*m+s
  let c:=FriedlandTwoFifths.third b
  let r:=FriedlandTwoFifths.price b
  have count : r=1075*m+charge s := (FriedlandPeriod120.one_below m s small miss large).2.2
  have span:=propagated m s small large miss
  change Aug 10 b (1032*m+68+rise s) (1075*m+(charge s+1)) 0 0 0 at span
  have side : c=1032*m+68+rise s := by dsimp only [c,b,FriedlandTwoFifths.third,rise];omega
  rw [←side,←Nat.add_assoc,←count] at span
  exact FriedlandNeighborWindow.one_extra (by decide) (by omega : 0 < r) rfl (zero_iff_spans.mp span)

private theorem exact_window {b : ℕ}
    (rank : IsGenericRank [10,b,FriedlandTwoFifths.third b] (FriedlandTwoFifths.price b)) :
    Window b := by
  obtain ⟨U,opn,dense,exactR⟩:=rank
  exact ⟨U,opn,dense,fun T mem => ⟨(exactR T mem).ge,(exactR T mem).le.trans (Nat.le_succ _)⟩⟩

/-- Every residue and every scale on the unprojected ray has generic
complex rank between the actual dimension count and one above it. -/
theorem all_scales (m s : ℕ) (small : s < 120) (large : 2 ≤ m) : Window (120*m+s) := by
  have cases := (FriedlandPeriod120.partition.2.2.2 ⟨s,small⟩).1
  rcases cases with exactCase|miss|low
  · obtain ⟨got,count⟩:=FriedlandPeriod120.rank m s small exactCase large
    exact exact_window (count.symm ▸ got)
  · exact missed_classes m s small large miss
  · exact (FriedlandPeriod120.four_residual m s small low large).2.2

/-- All ordered critical middle widths. The previously checked finite
interval supplies the prefix before the periodic propagation starts. -/
theorem all_critical_widths (b : ℕ) (critical : 193 ≤ b) : Window b := by
  by_cases small : b < 240
  · exact exact_window (FriedlandTwoFifths.consecutive b critical (by omega))
  · have d := Nat.div_add_mod b 120
    simpa only [d] using all_scales (b/120) (b%120) (Nat.mod_lt _ (by decide))
      ((Nat.le_div_iff_mul_le (by decide : 0 < 120)).mpr (by omega))

example : Window 437 := all_critical_widths 437 (by decide)

end FriedlandTwoFifthsWindow

#print axioms FriedlandTwoFifthsWindow.missed_classes
#print axioms FriedlandTwoFifthsWindow.all_scales
#print axioms FriedlandTwoFifthsWindow.all_critical_widths
