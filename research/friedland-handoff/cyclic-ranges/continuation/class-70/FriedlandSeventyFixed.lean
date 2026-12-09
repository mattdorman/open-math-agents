import FriedlandTwoFifthsPropagation

/-! # A sharp transverse strip with one ordinary tangent

Split off its marked third slice, where the prescribed third-axis fibres
fill the remaining matrix corner. On the other slices the cyclic rectangle
needs exactly the dimension budget. The concrete interaction has sides
10, 190, 72 and uses 74 middle-axis and 1701 third-axis fibres. -/

namespace FriedlandSeventyFixed
open FriedlandPeriodCore.CriticalAugmented
open FriedlandPeriodCore.CriticalFourGap

private theorem expand_middle {a b c r α β β' γ : ℕ} (le : β ≤ β')
    (w : Aug a b c r α β γ) : Aug a b c r α β' γ := by
  obtain ⟨F,good⟩ := w
  let G : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β') (Fin γ) ℂ :=
    ⟨F.x,F.y,F.z,F.ay,F.az,
      fun t => if p : t.val<β then F.bx ⟨t.val,p⟩ else 0,
      fun t => if p : t.val<β then F.bz ⟨t.val,p⟩ else 0,
      F.cx,F.cy⟩
  refine ⟨G,?_⟩
  intro H first middle last side cross endSide
  apply good H first middle last side _ endSide
  intro t j
  have val := cross (Fin.castLE le t) j
  simpa only [G,Fin.val_castLE,dif_pos t.isLt] using val

private theorem single_rectangle (a b n k : ℕ) (ha : 2 ≤ a) (hb : 0 < b)
    (room : k ≤ a-2) (budget : (a-2)*n ≤ k*b) :
    Aug a b (n+1) 1 0 (n+k) ((a-1)*(b-1)) := by
  have grow : (a-1)*b-(a-2)=(a-1)*(b-1)+1 := by
    obtain ⟨x,rfl⟩ : ∃ x,a=x+2 := ⟨a-2,by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y,b=y+1 := ⟨b-1,by omega⟩
    simp only [show x+2-1=x+1 by omega,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_one]
    omega
  have leaf : Aug a b 1 1 0 0 ((a-1)*(b-1)) :=
    third_leaf (by simp only [Nat.sub_zero,le_refl])
  have tail := FriedlandCyclicRectangle.all_savings a b n (a-2) k ha hb room budget
  rw [grow] at tail
  have built := split_third (c₁:=1) (c₂:=n) (r₁:=1) (r₂:=0)
    (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=n+k) (γ:=(a-1)*(b-1)) leaf tail
  simpa only [Nat.add_comm 1 n,Nat.add_zero,Nat.zero_add] using built

/-- If the single-slice matrix leaf is exactly filled by the third fibres,
the remaining second-axis requirement is the linear inequality below. -/
theorem single_tangent_strip (a b n β : ℕ) (ha : 2 ≤ a) (hb : 0 < b) (ordered : n ≤ b)
    (volume : (a+b-2)*n ≤ β*b) : Aug a b (n+1) 1 0 β ((a-1)*(b-1)) := by
  have sum : a+b-2=(a-2)+b := by omega
  have bn := Nat.mul_le_mul_right n (show b ≤ a+b-2 by omega)
  have low : n ≤ β := Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_comm b n] using bn.trans volume) hb
  have recover := congrArg (·*b) (Nat.sub_add_cancel low)
  rw [Nat.add_mul] at recover
  rw [sum,Nat.add_mul,Nat.mul_comm b n] at volume
  have pay : (a-2)*n ≤ (β-n)*b := by omega
  let k := min (β-n) (a-2)
  have bound : (a-2)*n ≤ k*b := by
    dsimp only [k]
    rcases le_total (β-n) (a-2) with small | big
    · rw [Nat.min_eq_left small];exact pay
    · rw [Nat.min_eq_right big];exact Nat.mul_le_mul_left (a-2) ordered
  apply expand_middle (β:=n+k)
  · have cut := Nat.min_le_left (β-n) (a-2)
    dsimp only [k];omega
  · exact single_rectangle a b n k ha hb (Nat.min_le_right _ _) bound

/-- The usual tensor parameter count is exactly the preceding inequality. -/
theorem strip_volume_iff (a b n β : ℕ) (ha : 2 ≤ a) (hb : 0 < b) :
    a*b*(n+1) ≤ (a+b+(n+1)-2)+β*b+((a-1)*(b-1))*(n+1) ↔ (a+b-2)*n ≤ β*b := by
  obtain ⟨x,rfl⟩ : ∃ x,a=x+2 := ⟨a-2,by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y,b=y+1 := ⟨b-1,by omega⟩
  rw [show x+2+(y+1)+(n+1)-2=x+y+n+2 by omega,
    show x+2-1=x+1 by omega,show y+1-1=y by omega,show x+2+(y+1)-2=x+y+1 by omega]
  constructor <;> intro arithmetic <;> nlinarith only [arithmetic]

/-- The ordinary point fills a single third slice. Its contribution to the other
71 slices pays for one more third-axis fibre. -/
theorem cross : Aug 10 190 72 1 0 74 1701 := by
  have leaf : Aug 10 190 1 1 0 0 1701 := third_leaf (by decide)
  have bulk : Aug 10 190 71 0 0 74 1702 :=
    FriedlandCyclicRectangle.pure_rectangle 10 190 71 8 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact split_third (a:=10) (b:=190) (c₁:=1) (c₂:=71) (r₁:=1) (r₂:=0)
    (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=74) (γ:=1701) leaf bulk

end FriedlandSeventyFixed
