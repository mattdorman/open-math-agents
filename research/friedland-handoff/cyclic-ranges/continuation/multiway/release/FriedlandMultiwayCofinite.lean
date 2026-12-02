import FriedlandMultiway

/-! A finite collection of favorable donors reaches all sufficiently large
middle widths at the normalized charge 9b−floor(b/24). -/

namespace FriedlandMultiway

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented

abbrev Seed (b : ℕ) : Prop :=
  let c:=third b
  let r:=charge b
  let H:=9*(b-1)+1-r
  11 ≤ b ∧ b ≤ c ∧ c ≤ r ∧ r+H=9*(b-1)+1 ∧
    (H=0 ∨ (H=1 ∧ 10*b*c ≤ (10+b+c-2)*r) ∨
      (2 ≤ H ∧ 5*H ≤ 10+b-2 ∧ r ≤ (r-c)*(1+(10+b-2)/H)) ∨
      (H=2 ∧ 10*b*c ⌈/⌉ (10+b+c-2)=r) ∨
      (3 ≤ H ∧ 10+2*H ≤ b+1 ∧ 10*b*c ⌈/⌉ (10+b+c-2)=r ∧
         (r-c)*((10+b-2)%H-7) ≤ r*(10+b+c-2)-10*b*c) ∨
      (3 ≤ H ∧ 10+2*H ≤ b+1 ∧ 10*b*c ≤ (10+b+c-2)*r ∧ (10+b-2)%H+3 ≤ 10))

theorem seed_at {b : ℕ} (seed : Seed b) : At b := by
  let c:=third b
  let r:=charge b
  let H:=9*(b-1)+1-r
  obtain ⟨ab,bc,cr,level,which⟩:=seed
  change 11 ≤ b at ab
  change c ≤ r at cr
  change r+H=9*(b-1)+1 at level
  change Aug 10 b c r 0 0 0
  rcases which with zero|⟨one,vol⟩|⟨two,size,cap⟩|⟨htwo,count⟩|⟨three,wide,count,pay⟩|⟨three,wide,vol,trim⟩
  · change H=0 at zero
    exact FriedlandLowMidpoint.height_zero _ _ _ _ cr (by change r=9*(b-1)+1;omega)
  · change H=1 at one
    exact FriedlandIntegralGroups.one_volume _ _ _ _ (by decide) ab (by change r=9*(b-1);omega) vol
  · have ord:=CriticalLargeAxis.ordinary_linear_raw H 10 b two (by decide) (by omega) size
    dsimp only at ord
    rw [show (10-1)*(b-1)+1-H=r by change 9*(b-1)+1-H=r;omega] at ord
    exact FriedlandIntegralGroups.of_ordinary cr cap ord
  · change H=2 at htwo
    exact FriedlandLowMidpoint.height_two _ _ _ _ (by decide) (by omega)
      (by change r+2=9*(b-1)+1;omega) count
  · obtain ⟨t,d,e,fit⟩:=(FriedlandNeighborPackets.packet_iff (a:=10) (b:=b) (c:=c) (r:=r) (H:=H)
      (by decide) (by omega) three wide level count).mpr pay
    exact zero_iff_spans.mpr (CriticalRationalPackets.spans_of_fit three cr level fit)
  · exact FriedlandRationalWidening.wide_volume H 10 b c r three (by decide) (by omega) level vol trim wide

theorem donor_from_at {d : ℕ} (ready : At (24*d)) : Donor d := by
  have cost : charge (24*d)=215*d := by unfold charge FriedlandPeriod120.charge;omega
  simpa only [At,Donor,cost] using ready

/-- Every residue has a genuine normalized-charge seed in this complete period. -/
theorem starts (s : ℕ) (small : s < 120) : At (240+s) := by
  have table : ∀ i : Fin 120, Seed (240+i.val) := by decide
  exact seed_at (table ⟨s,small⟩)

theorem perfect_donors (d : ℕ) (used : d=8 ∨ d=13 ∨ d=18) : Donor d := by
  rcases used with rfl|rfl|rfl <;> apply donor_from_at <;> apply seed_at <;> decide

/-- Five donors of the same favorable phase give eight successive period
increments. Since their combined width is a whole period, the residual
fibre budget and third-coordinate rounding remain exact. -/
private def menu : ℕ → List ℕ
  | 0 => [8,8,8,8,8]
  | 1 => [13,8,8,8,8]
  | 2 => [18,8,8,8,8]
  | 3 => [18,13,8,8,8]
  | 4 => [18,18,8,8,8]
  | 5 => [18,18,13,8,8]
  | 6 => [18,18,18,8,8]
  | _ => [18,18,18,13,8]

theorem band_step {b : ℕ} (start : At b) (j : ℕ) (small : j < 8) : At (b+120*(8+j)) := by
  have table : ∀ i : Fin 8, (menu i.val).sum=5*(8+i.val) ∧
      (menu i.val).all (fun d => decide (d=8 ∨ d=13 ∨ d=18))=true := by decide
  obtain ⟨total,all⟩:=table ⟨j,small⟩
  apply transfer (menu j) total start
  intro d hd
  have entry:=of_decide_eq_true ((List.all_eq_true.mp all) d hd)
  refine ⟨perfect_donors d entry,max_credit b d ?_⟩
  rcases entry with rfl|rfl|rfl <;> decide

/-- One seed suffices for every period displacement at least eight. -/
theorem cofinite_steps {b : ℕ} (start : At b) (k : ℕ) (large : 8 ≤ k) : At (b+120*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 16
    · have first:=band_step start (k-8) (by omega)
      rwa [show 8+(k-8)=k by omega] at first
    · have prev:=ih (k-8) (by omega) (by omega)
      have next:=band_step prev 0 (by decide)
      rwa [show b+120*(k-8)+120*(8+0)=b+120*k by omega] at next

theorem all_upper_sectors (m s : ℕ) (small : s < 120) (large : 10 ≤ m) : At (120*m+s) := by
  have next:=cofinite_steps (starts s small) (m-2) (by omega)
  rwa [show 240+s+120*(m-2)=120*m+s by omega] at next

/-- The construction attains the count on every high-charge class. Four
rounding classes have a smaller count; those keep the previous one-point window. -/
theorem rank_of_at {m s : ℕ} (small : s < 120) (large : 2 ≤ m)
    (good : ¬FriedlandPeriod120.lowCharge s) (atWidth : At (120*m+s)) :
    IsGenericRank [10,120*m+s,third (120*m+s)] (FriedlandTwoFifths.price (120*m+s)) := by
  let b:=120*m+s
  have cnt:=FriedlandPeriod120.price m s small large
  have same : charge b=1075*m+FriedlandPeriod120.charge s := by
    dsimp only [b,charge,FriedlandPeriod120.charge];omega
  have eq : FriedlandTwoFifths.price b=charge b := by
    simpa only [FriedlandPeriod120.sharp,if_neg good,Nat.sub_zero,←same] using cnt
  rw [eq]
  have bc : b ≤ third b := by dsimp only [third,FriedlandTwoFifths.third];omega
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by dsimp only [b];omega : 10 ≤ b)
    bc eq.symm (zero_iff_spans.mp atWidth)

theorem exact_cofinite (m s : ℕ) (small : s < 120) (large : 10 ≤ m)
    (good : ¬FriedlandPeriod120.lowCharge s) :
    IsGenericRank [10,120*m+s,third (120*m+s)] (FriedlandTwoFifths.price (120*m+s)) :=
  rank_of_at small (by omega) good (all_upper_sectors m s small large)

/-- All fifty residue classes previously covered only one slice below
are now solved on the actual ray at every period scale at least ten. -/
theorem all_fifty (m s : ℕ) (small : s < 120) (large : 10 ≤ m)
    (oldGap : FriedlandPeriod120.missedSlice s) :
    IsGenericRank [10,120*m+s,third (120*m+s)] (FriedlandTwoFifths.price (120*m+s)) := by
  have disjoint:=(FriedlandPeriod120.partition.2.2.2 ⟨s,small⟩).2.2.2
  exact exact_cofinite m s small large (fun h => disjoint ⟨oldGap,h⟩)

/-- The statement in terms of the middle dimension alone. -/
theorem rank_by_width (b : ℕ) (large : 1200 ≤ b) (good : ¬FriedlandPeriod120.lowCharge (b%120)) :
    IsGenericRank [10,b,third b] (FriedlandTwoFifths.price b) := by
  have q:=exact_cofinite (b/120) (b%120) (Nat.mod_lt _ (by decide))
    ((Nat.le_div_iff_mul_le (by decide : 0<120)).mpr (by omega)) good
  simpa only [Nat.div_add_mod] using q

theorem solved_classes : ((List.range 120).filter (fun s => decide (¬FriedlandPeriod120.lowCharge s))).length=116 :=
  by decide

end FriedlandMultiway

#print axioms FriedlandMultiway.seed_at
#print axioms FriedlandMultiway.cofinite_steps
#print axioms FriedlandMultiway.rank_by_width
#print axioms FriedlandMultiway.all_fifty
#print axioms FriedlandMultiway.solved_classes
