import RaisedCapPacking

/-! Exact mixed finite tangents from a height-zero marked strip and a pure
complement. The certificate consists only of two middle widths. -/

namespace FriedlandMixedSplit

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

private theorem scalar (w m : ℕ) (width : 0<w) (room : m≤9*w-8) :
    Aug 10 w m m 0 0 (9*w-8-m) := by
  have empty : Aug 10 w 0 0 0 0 ((9*w-8)-0) := swap_last_two (empty_middle 10 w 0 0 ((9*w-8)-0) 0)
  have one : Aug 10 w 1 1 0 0 ((9*w-8)-1) := third_leaf (by omega)
  simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.mul_one] using
    repeat_third (L:=9*w-8) (r₀:=0) (m:=1) empty one m (by simpa only [Nat.zero_add,Nat.mul_one] using room)

/-- The marked component has boundary sample count. Splitting off its m
scalar slices leaves exactly the two ordinary Cauchy rectangles. -/
theorem two_rectangles {b c m β γ w t s v : ℕ}
    (width : w+t=b) (wp : 0<w) (tp : 0<t) (marks : m≤c) (fit : m≤9*w-8)
    (surplus : v≤8) (fibres : β=(c-m)+v)
    (price : (9*w-8-m)+(9*t-s)=γ)
    (left : 8*(c-m)≤v*w) (right : s*c≤v*t) :
    Aug 10 b c m 0 β γ := by
  have box : Aug 10 w (c-m) 0 0 β (9*w-8) := by
    rw [fibres]
    exact FriedlandCyclicRectangle.all_savings 10 w (c-m) 8 v (by decide) wp surplus left
  have head : Aug 10 w c m 0 β (9*w-8-m) := by
    have build:=split_third (a:=10) (b:=w) (r₁:=m) (r₂:=0) (α₁:=0) (α₂:=0)
      (β₁:=0) (β₂:=β) (γ:=9*w-8-m) (by simpa only [Nat.add_zero] using scalar w m wp fit)
      (by simpa only [Nat.sub_add_cancel fit] using box)
    simpa only [Nat.add_sub_of_le marks,Nat.add_zero,Nat.zero_add] using build
  have tail : Aug 10 t c 0 0 (β+m) (9*t-s) := by
    rw [show β+m=c+v by omega]
    exact FriedlandCyclicRectangle.all_savings 10 t c s v (by decide) tp surplus right
  have all:=split_second (r₁:=m) (r₂:=0) (α₁:=0) (α₂:=0) (β:=β)
    (γ₁:=9*w-8-m) (γ₂:=9*t-s) (by simpa only [Nat.add_zero] using head) tail
  simpa only [width,price,Nat.add_zero] using all

/-- A computable test. At equality it amounts to divisibility of
8(c-m) by v=m+β-c, together with the scalar-leaf bounds. -/
def Fits (b c m β γ : ℕ) : Prop :=
  let v:=m+β-c
  let w:=8*(c-m)/v
  let t:=b-w
  let s:=9*b-(γ+m)-8
  w+t=b ∧ 0<w ∧ 0<t ∧ m≤c ∧ m≤9*w-8 ∧ v≤8 ∧ β=(c-m)+v ∧
    (9*w-8-m)+(9*t-s)=γ ∧ 8*(c-m)≤v*w ∧ s*c≤v*t

instance (b c m β γ : ℕ) : Decidable (Fits b c m β γ) := by unfold Fits;infer_instance

theorem of_fit {b c m β γ : ℕ} (fits : Fits b c m β γ) : Aug 10 b c m 0 β γ := by
  obtain ⟨size,w,t,mc,room,v,beta,gamma,left,right⟩:=fits
  exact two_rectangles size w t mc room v beta gamma left right

open FriedlandFinitePacking (Cap units rows Piece)
def Easy (δ j a : ℕ) : Prop :=
  let l:=units δ j a
  let v:=rows δ j a
  let p:=δ*l+a
  Fits (24*(8+j)+δ) (24*v+δ*l) p (25*v+δ*l-p) (215*(8+j)+9*δ-p)

instance (δ j a : ℕ) : Decidable (Easy δ j a) := by unfold Easy;infer_instance

theorem cap_of_easy {δ j a : ℕ} (test : Easy δ j a) : Cap δ j a := by
  dsimp only [Cap,Piece]
  simpa only [Nat.add_comm 8 j] using (of_fit test)

theorem delta_one_table : ∀ j a : Fin 8, 1≤a.val → a.val≤j.val →
    Easy 1 j.val a.val ∨ (j.val=5 ∧ a.val=4) ∨ (j.val=7 ∧ (a.val=1 ∨ a.val=2 ∨ a.val=4)) := by decide

theorem delta_two_table : ∀ j a : Fin 8, Odd j.val → 1≤a.val → a.val≤j.val →
    Easy 2 j.val a.val ∨ (j.val=7 ∧ (a.val=1 ∨ a.val=2 ∨ a.val=4)) := by decide

private theorem add_cap {b c d p q β β' z : ℕ} (cost : p+q≤z)
    (one : Aug 10 b c p 0 β (z-p)) (two : Aug 10 b d q 0 β' (z-q)) :
    Aug 10 b (c+d) (p+q) 0 (β+β') (z-(p+q)) := by
  exact split_third (a:=10) (b:=b) (r₁:=p) (r₂:=q) (α₁:=0) (α₂:=0)
    (β₁:=β) (β₂:=β') (γ:=z-(p+q))
    (by simpa only [show z-(p+q)+q=z-p by omega] using one)
    (by simpa only [show z-(p+q)+p=z-q by omega] using two)

theorem all_one (s1 : Cap 1 7 1) (s2 : Cap 1 7 2) (s4 : Cap 1 7 4)
    (j a : ℕ) (ap : 1≤a) (small : a≤j) (range : j≤7) : Cap 1 j a := by
  rcases delta_one_table ⟨j,by omega⟩ ⟨a,by omega⟩ ap small with direct|⟨jj,aa⟩|⟨jj,aa|aa|aa⟩
  · exact cap_of_easy direct
  · change j=5 at jj;change a=4 at aa;subst j;subst a
    exact add_cap (z:=2804) (by decide) (cap_of_easy (δ:=1) (j:=5) (a:=1) (by decide))
      (cap_of_easy (δ:=1) (j:=5) (a:=3) (by decide))
  · change j=7 at jj;change a=1 at aa;simpa only [jj,aa] using s1
  · change j=7 at jj;change a=2 at aa;simpa only [jj,aa] using s2
  · change j=7 at jj;change a=4 at aa;simpa only [jj,aa] using s4

theorem all_two (s1 : Cap 2 7 1) (j a : ℕ) (odd : Odd j) (ap : 1≤a) (small : a≤j) (range : j≤7) :
    Cap 2 j a := by
  rcases delta_two_table ⟨j,by omega⟩ ⟨a,by omega⟩ odd ap small with direct|⟨jj,aa|aa|aa⟩
  · exact cap_of_easy direct
  · change j=7 at jj;change a=1 at aa;simpa only [jj,aa] using s1
  · change j=7 at jj;change a=2 at aa;subst j;subst a
    exact add_cap (z:=3243) (by decide) s1 s1
  · change j=7 at jj;change a=4 at aa;subst j;subst a
    exact add_cap (z:=3243) (by decide) s1 (cap_of_easy (δ:=2) (j:=7) (a:=3) (by decide))

end FriedlandMixedSplit

#print axioms FriedlandMixedSplit.two_rectangles
#print axioms FriedlandMixedSplit.all_one
#print axioms FriedlandMixedSplit.all_two
