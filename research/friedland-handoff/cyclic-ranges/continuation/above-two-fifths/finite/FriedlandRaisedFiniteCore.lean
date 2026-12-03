import FriedlandTwoFifthsPropagation
import FriedlandKnownUnbalanced

/-! Explicit sufficient conditions and middle-axis gluing for finite strips above
the ten-dimensional two-fifths line. -/

namespace FriedlandRaisedFinite
open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap

abbrev T (b : ℕ) := 43*(b+8)/5
abbrev n (b d : ℕ) := T b+d
abbrev count (b c : ℕ) := 10*b*c ⌈/⌉ (10+b+c-2)
abbrev predicted (b c : ℕ) := if (10-1)*(b-1)<c then min (10*b) c else count b c
abbrev level (b r : ℕ) := 9*(b-1)+1-r

abbrev material (b c r : ℕ) : Prop :=
  let H:=level b r
  let s:=(b+8)%H
  (H ≤ 2) ∨ (3 ≤ H ∧
    ((10+2*H ≤ b+1 ∧ (r-c)*(s-7) ≤ r*(10+b+c-2)-10*b*c) ∨
      ∃ d : Fin 5, CriticalRationalPackets.Fits H b 10 c r s d.val (d.val*s/H)))

abbrev direct (b c r : ℕ) : Prop :=
  11 ≤ b ∧ b ≤ c ∧ c ≤ r ∧ r+level b r=9*(b-1)+1 ∧ count b c=r ∧ material b c r

theorem direct_witness {b c r : ℕ} (verified : direct b c r) :
    Aug 10 b c r 0 0 0 := by
  obtain ⟨ab,bc,cr,lev,ct,how⟩:=verified
  rcases how with low|⟨high,⟨wide,credit⟩|⟨d,cert⟩⟩
  · rcases (show level b r=0 ∨ level b r=1 ∨ level b r=2 by omega) with h|h|h
    · apply FriedlandLowMidpoint.height_zero _ _ _ _ cr
      change r=9*(b-1)+1;omega
    · apply FriedlandIntegralGroups.one_count _ _ _ _ (by decide) ab _ ct
      change r=9*(b-1);omega
    · apply FriedlandLowMidpoint.height_two _ _ _ _ (by decide) (by omega) _ ct
      change r+2=9*(b-1)+1;omega
  · have z : 10+b-2=b+8 := by omega
    obtain ⟨t,d,e,cert⟩ := (FriedlandNeighborPackets.packet_iff (a:=10) (b:=b) (c:=c) (r:=r)
      (H:=level b r) (by decide) (by omega) high wide lev ct).mpr (by simpa only [z] using credit)
    exact zero_iff_spans.mpr (CriticalRationalPackets.spans_of_fit high cr lev cert)
  · have swap : r+level b r=(b-1)*(10-1)+1 := by rw [Nat.mul_comm (b-1)];exact lev
    exact zero_iff_spans.mpr (CriticalRationalPackets.transpose_spans
      (CriticalRationalPackets.spans_of_fit high cr swap cert))

theorem direct_rank {b c r : ℕ} (verified : direct b c r) : IsGenericRank [10,b,c] r :=
  CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by have:=verified.1;omega)
    verified.2.1 verified.2.2.2.2.1.symm (zero_iff_spans.mp (direct_witness verified))

theorem unbalanced (b c : ℕ) (ordered : 10 ≤ b) (out : 9*(b-1)<c) :
    IsGenericRank [10,b,c] (min (10*b) c) := by
  simpa only [Nat.min_comm (10*b) c] using
    (Critical.main (m₁:=10) (m₂:=b) (m₃:=c) (by decide) ordered out)

theorem small (b d : ℕ) (lo : b ≤ 192) :
    IsGenericRank [10,b,n b d] (min (10*b) (n b d)) := by
  by_cases order : 10 ≤ b
  · apply unbalanced _ _ order
    dsimp only [n,T];omega
  · have fit : 10*b ≤ n b d := by dsimp only [n,T];omega
    obtain ⟨U,op,den,lower⟩:=Critical.lower3 10 b (n b d) (10*b) fit le_rfl
    rw [Nat.min_eq_left fit]
    exact ⟨U,op,den,fun v hv => le_antisymm (Critical.cprank_le_mul v) (lower v hv)⟩

/-- Capacities of independent cyclic interaction rectangles add when the third
axis is split. The larger transverse mark count can be paid in pieces of at most eight. -/
theorem pure_parts (b f t : ℕ) (parts : List ℕ) (bp : 0 < b) (fp : 0 < f)
    (sizes : ∀ k ∈ parts, k ≤ 8) (paid : t ≤ (parts.map (fun k => k*b/f)).sum) :
    Aug 10 b t 0 0 (t+parts.sum) (9*b-f) := by
  induction parts generalizing t with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.le_zero] at paid
    subst t
    simpa only [List.sum_nil,Nat.zero_add,Nat.sub_zero] using
      swap_last_two (empty_middle 10 b 0 0 (9*b-f) 0)
  | cons k ks ih =>
    let s:=min t (k*b/f)
    have st : s ≤ t := Nat.min_le_left _ _
    have cut : s ≤ k*b/f := Nat.min_le_right _ _
    have cap : f*s ≤ k*b := by simpa only [Nat.mul_comm s f] using (Nat.le_div_iff_mul_le fp).mp cut
    have left := FriedlandCyclicRectangle.all_savings 10 b s f k (by decide) bp
      (sizes k (List.mem_cons_self ..)) cap
    have rest : t-s ≤ (ks.map (fun z=>z*b/f)).sum := by
      simp only [List.map_cons,List.sum_cons] at paid
      dsimp only [s];omega
    have right := ih (t-s) (fun z hz => sizes z (List.mem_cons_of_mem _ hz)) rest
    have join := split_third (a:=10) (b:=b) (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
      (β₁:=s+k) (β₂:=t-s+ks.sum) (γ:=9*b-f) left right
    simp only [Nat.add_zero] at join
    rw [Nat.add_sub_of_le st,show s+k+(t-s+ks.sum)=t+(k+ks.sum) by omega] at join
    exact join

/-- Two smaller full tangents and their independent off-diagonal rectangles
span the large tensor after allowing a common overlap on the third axis. -/
theorem heterogeneous {b₀ b₁ n₀ n₁ r₀ r₁ N : ℕ} (c₀ : n₀ ≤ N) (c₁ : n₁ ≤ N)
    (d₀ : Aug 10 b₀ n₀ r₀ 0 0 0) (d₁ : Aug 10 b₁ n₁ r₁ 0 0 0)
    (x₀ : Aug 10 b₀ (N-n₀) 0 0 r₁ r₀) (x₁ : Aug 10 b₁ (N-n₁) 0 0 r₀ r₁) :
    Aug 10 (b₀+b₁) N (r₀+r₁) 0 0 0 := by
  have first := split_third (a:=10) (b:=b₀) (r₁:=r₀) (r₂:=0)
    (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=r₁) (γ:=0) d₀ (by simpa only [Nat.zero_add] using x₀)
  have second := split_third (a:=10) (b:=b₁) (r₁:=r₁) (r₂:=0)
    (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=r₀) (γ:=0) d₁ (by simpa only [Nat.zero_add] using x₁)
  simp only [Nat.add_sub_of_le c₀,Nat.add_zero,Nat.zero_add] at first
  simp only [Nat.add_sub_of_le c₁,Nat.add_zero,Nat.zero_add] at second
  exact split_second (a:=10) (c:=N) (β:=0) (α₁:=0) (α₂:=0) (γ₁:=0) (γ₂:=0)
    (by simpa only [Nat.zero_add] using first) (by simpa only [Nat.zero_add] using second)

end FriedlandRaisedFinite

#print axioms FriedlandRaisedFinite.direct_witness
#print axioms FriedlandRaisedFinite.small
#print axioms FriedlandRaisedFinite.heterogeneous
