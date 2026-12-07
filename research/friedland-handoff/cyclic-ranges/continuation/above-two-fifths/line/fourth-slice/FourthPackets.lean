import FriedlandThreeSliceBand
import FriedlandRaisedFiniteCore

/-! Spanning criteria for the next parallel of Friedland's two-fifths band. -/

namespace FriedlandFourthPackets

open Arxiv.«0805.3777» FriedlandPeriodCore
open FriedlandRaisedResidual (B Z S D Full Partial Start)

abbrev count (b c : ℕ) := 10*b*c ⌈/⌉ (10+b+c-2)
abbrev height (b c : ℕ) := 9*(b-1)+1-count b c
abbrev intercept (b c : ℕ) := b-24*height b c
abbrev depth (b c : ℕ) := c-8*(b+8)
abbrev marks (b c : ℕ) := count b c-8*(10*b-count b c)

/-- Assemble eight full blocks and the remaining third coordinates into a spanning tangent. -/
theorem assemble {b c K h j m : ℕ} (order : 10 ≤ b ∧ b ≤ c)
    (width : B K h=b) (price : Z K h=count b c) (slices : j+8*S K h=c)
    (points : m+8*D K h=Z K h) (full : Full K h) (partialRoom : Partial K h j m) :
    IsGenericRank [10,b,c] (count b c) := by
  have room:=FriedlandRaisedResidual.assemble K h j m points full partialRoom
  rw [width, price, slices] at room
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) order.1 order.2 rfl
    (CriticalAugmented.zero_iff_spans.mp room)

/-- A single seed gives an entire progression. Both sides of the cap inequality
increase by 3,600 per step, so the amount of slack is constant. -/
theorem translate {K h j m : ℕ} (large : 192 ≤ K) (enough : 48 ≤ j) (active : 45 ≤ m)
    (room : m ≤ Z K h) (budget : 25*j ≤ 24*m+120) (seed : Partial K h j m) (t : ℕ) :
    Partial K (h+10*t) (j+144*t) (m+150*t) := by
  induction t with
  | zero => simpa using seed
  | succ t ih =>
    have paid : m+150*t ≤ Z K (h+10*t) := by unfold Z at room ⊢; omega
    have next:=FriedlandRaisedResidual.step FriedlandSaturatedCap.verified K (h+10*t)
      (j+144*t) (m+150*t) large (by omega) (by omega) paid (by omega) ih
    simpa only [Nat.mul_succ, Nat.add_assoc] using next

/-- Either build the fractional block directly, or start at the corresponding
height below ten and repeatedly add the published saturated cap. -/
abbrev FractionFit (K h j m : ℕ) : Prop :=
  Start K h j m ∨
    let t:=h/10
    let seedDepth := j-144*t
    let seedMarks := m-150*t
    Start K (h%10) seedDepth seedMarks ∧ 48 ≤ seedDepth ∧ 45 ≤ seedMarks ∧
      25*seedDepth ≤ 24*seedMarks+120 ∧ seedDepth+144*t=j ∧ seedMarks+150*t=m

theorem fraction_of_fit {K h j m : ℕ} (fit : FractionFit K h j m) : Partial K h j m := by
  rcases fit with seed | ⟨seed,wide,paid,budget,backJ,backM⟩
  · exact FriedlandRaisedResidual.seed K h j m seed
  · have all:=translate seed.1 wide paid seed.2.2.1 budget
      (FriedlandRaisedResidual.seed _ _ _ _ seed) (h/10)
    rwa [show h%10+10*(h/10)=h by omega, backJ, backM] at all

abbrev chooseStride (K h : ℕ) := (24*h+K+h+7)/(h+8)

/-- At positive height choose the least integer stride that meets the upper
width constraint. The remaining inequalities determine if it can be used. -/
abbrev StrideFit (K h : ℕ) : Prop :=
  let L:=chooseStride K h
  let k:=24*h+K-h*L
  0<h ∧ 192≤K ∧ 5≤L ∧ 10≤k ∧ k≤8*L ∧ 8*L+8≤10*k ∧ 24*h+K=k+h*L

theorem full_of_stride {K h : ℕ} (fit : StrideFit K h) : Full K h := by
  obtain ⟨pos,lo,step,base,upper,paid,width⟩:=fit
  exact FriedlandRaisedFull.change_stride _ _ _ _ pos step base upper paid width lo

/-- Coordinates to be verified purely in natural numbers for a proposed format. -/
abbrev Chart (b c : ℕ) : Prop :=
  let h:=height b c
  let K:=intercept b c
  10≤b ∧ b≤c ∧ B K h=b ∧ Z K h=count b c ∧ depth b c+8*S K h=c ∧
    marks b c+8*D K h=Z K h

theorem rank_of_pieces {b c : ℕ} (chart : Chart b c)
    (full : Full (intercept b c) (height b c))
    (frac : Partial (intercept b c) (height b c) (depth b c) (marks b c)) :
    IsGenericRank [10,b,c] (count b c) := by
  obtain ⟨ab,bc,w,r,s,m⟩:=chart
  exact assemble ⟨ab, bc⟩ w r s m full frac

abbrev Admitted (b c : ℕ) : Prop :=
  FriedlandRaisedFinite.direct b c (count b c) ∨
  (Chart b c ∧ StrideFit (intercept b c) (height b c) ∧
    FractionFit (intercept b c) (height b c) (depth b c) (marks b c))

theorem rank_of_admitted {b c : ℕ} (ok : Admitted b c) : IsGenericRank [10,b,c] (count b c) := by
  rcases ok with direct | ⟨chart,full,frac⟩
  · exact FriedlandRaisedFinite.direct_rank direct
  · exact rank_of_pieces chart (full_of_stride full) (fraction_of_fit frac)

end FriedlandFourthPackets

#print axioms FriedlandFourthPackets.assemble
#print axioms FriedlandFourthPackets.translate
#print axioms FriedlandFourthPackets.rank_of_admitted
