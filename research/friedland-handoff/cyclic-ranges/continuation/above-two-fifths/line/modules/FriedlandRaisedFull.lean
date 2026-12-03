import RaisedPositiveSquare

/-! Full-relation tangents beyond the 192-column stride boundary.
The construction uses the positive-surplus squares with sides 24f+1
and 24(f-8)+1. Different widths are joined with ordinary points in
the interaction rather than an overspent pure sector. -/

namespace FriedlandRaisedFull

set_option maxRecDepth 14000
open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

abbrev Full (K h : ℕ) : Prop :=
  Aug 10 (24*h+K) (24*h+K+8) (25*h+K+8) 0 0 (215*h+9*K-8-(25*h+K+8))

private abbrev W (f : ℕ) := 24*f+1
private abbrev P (f : ℕ) := 25*f+1
private abbrev G (f : ℕ) := 215*f+9

private theorem scalar192 (j : ℕ) (room : j≤1720) :
    Aug 10 192 j j 0 0 (1720-j) := by
  have old : Aug 10 192 0 0 0 0 (1720-0) := swap_last_two (empty_middle 10 192 0 0 (1720-0) 0)
  have one : Aug 10 192 1 1 0 0 (1720-1) := third_leaf (by decide)
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.mul_one] using
    repeat_third (L:=1720) (r₀:=0) (m:=1) old one j (by simpa only [Nat.zero_add,Nat.mul_one] using room)

private theorem core (l : ℕ) (lp : 0<l) :
    Aug 10 (192*l) (192*l+8) (200*l) 0 0 (1520*l) := by
  have sq : Aug 10 192 192 0 0 200 (1520+200) :=
    FriedlandCyclicRectangle.unrestricted_square 8 192 (by decide)
  have first : FriedlandMidpointGluing.H 10 192 192 8 200 1520 1 :=
    scalar192 200 (by decide)
  change FriedlandMidpointGluing.H 10 192 192 8 200 1520 l
  induction l,lp using Nat.le_induction with
  | base => exact first
  | succ l _ ih => exact FriedlandMidpointGluing.add sq ih first

private theorem cross192 (k f : ℕ) (kl : k≤1720) :
    Aug 10 192 (k*W f) k 0 (25*(k*f)) (1720-k) := by
  have square : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  have neutral : Aug 10 192 24 0 0 25 (1720-0) :=
    FriedlandMidpointGluing.cross (a:=10) (b₀:=24) (c₀:=24) (r₀:=25) (e₀:=190) square 8 1
  have grow:=repeat_third (L:=1720) (r₀:=k) (m:=0) (scalar192 k kl) neutral (k*f) (by simp;exact kl)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,show k+k*f*24=k*W f by unfold W;ring,
              show k*f*25=25*(k*f) by ring] using grow

private theorem square (f : ℕ) : Aug 10 (W f) (W f) 0 0 (P f) (G f) := by
  have got:=FriedlandRaisedDonors.positive_square 22 f
  change Aug 10 (24*f+1) (24*f+1) 0 0 (24*f+1+f) (9*(24*f+1)-f) at got
  simpa only [W,P,G,show 24*f+1+f=25*f+1 by omega,show 9*(24*f+1)-f=215*f+9 by omega] using got

/-- A special block saves 192 third coordinates and 201 middle fibres,
and replaces one exterior fibre with an ordinary point. -/
theorem special (f : ℕ) (eight : 8≤f) :
    Aug 10 (24*f+1) (24*(f-8)+1) 1 0 (25*(f-8)) (215*f+8) := by
  let g:=f-8
  have front : Aug 10 192 (W g) 1 0 (25*g) 1719 := by
    simpa only [Nat.one_mul] using cross192 1 g (by decide)
  have tail : Aug 10 (W g) (W g) 0 0 (25*g+1) (G g) := square g
  have both:=split_second (r₁:=1) (r₂:=0) (α₁:=0) (α₂:=0) (β:=25*g) (γ₁:=1719) (γ₂:=G g)
    (by simpa only [Nat.add_zero] using front) tail
  simpa only [Nat.add_zero,Nat.zero_add,show 192+W g=24*f+1 by dsimp only [W,g];omega,
              show 1719+G g=215*f+8 by dsimp only [G,g];omega] using both

private theorem pureCopies (f j : ℕ) :
    Aug 10 (W f) (j*W f) 0 0 (j*P f) (G f) := by
  let empty:=swap_last_two (empty_middle 10 (W f) 0 0 (G f-0) 0)
  have copies:=repeat_third (L:=G f) (r₀:=0) (m:=0) empty (square f) j (by simp)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.sub_zero] using copies

/-- The right sector for one positive-surplus width. Both its third size
and its two transverse point counts are exact. -/
private theorem right_row (k f l A : ℕ) (kp : 1≤k) (hf : 8≤f)
    (pay : l+A=P f) (capacity : A≤200+k) :
    Aug 10 (W f) (192*l+8+k*W f) A 0 ((200+k)*l+(k-1)*A) (G f-A) := by
  let N:=200+k
  let j:=N-A
  let g:=f-8
  have back : j+A=N := Nat.sub_add_cancel capacity
  have reach := special f hf
  change Aug 10 (W f) (W g) 1 0 (25*g) (G f-1) at reach
  have fit : A≤G f := by dsimp only [P] at pay;unfold G;omega
  have run:=repeat_third (L:=G f) (r₀:=0) (m:=1) (pureCopies f j) reach A (by simpa only [Nat.zero_add,Nat.mul_one] using fit)
  have sub : W g+192=W f := by dsimp only [W,g];omega
  have subP : 25*g+201=P f := by dsimp only [P,g];omega
  have factor : 200*W f=192*P f+8 := by unfold W P;ring
  have dim : j*W f+A*W g=192*l+8+k*W f := by
    have s:=congrArg (·*W f) back
    have t:=congrArg (A*·) sub
    have u:=congrArg (192*·) pay
    dsimp only [N] at s
    nlinarith only [s,t,u,factor]
  have rank : j*P f+A*(25*g)=(200+k)*l+(k-1)*A := by
    have s:=congrArg (·*P f) back
    have t:=congrArg (A*·) subP
    have u:=congrArg ((200+k)*·) pay
    have v:=congrArg (·*A) (Nat.sub_add_cancel kp)
    dsimp only [N] at s
    nlinarith only [s,t,u,v]
  simpa only [Nat.zero_add,Nat.mul_one,dim,rank] using run

private theorem right (k f l A : ℕ) (kp : 1≤k) (hf : 8≤f)
    (pay : l+A=P f) (capacity : A≤200+k) :
    Aug 10 (k*W f) (192*l+8+k*W f) (k*A) 0 ((200+k)*l) (k*(G f-A)) := by
  let v:=(200+k)*l+k*A
  have funded : k*A ≤ v := Nat.le_add_left _ _
  have old:=empty_middle 10 (192*l+8+k*W f) 0 0 (v-0) 0
  have bet : v-A=(200+k)*l+(k-1)*A := by
    have id:=congrArg (·*A) (Nat.sub_add_cancel kp)
    dsimp only [v];nlinarith only [id, Nat.sub_add_cancel (show A≤(200+k)*l+k*A by
      have big:=Nat.mul_le_mul_right A kp;rw [Nat.one_mul] at big;omega)]
  have row:=right_row k f l A kp hf pay capacity
  rw [←bet] at row
  have out:=repeat_middle (L:=v) (r₀:=0) (m:=A) old row k (by simpa only [Nat.zero_add] using funded)
  simpa only [v,Nat.zero_add,Nat.mul_zero,Nat.add_sub_cancel] using out

private theorem left (k f l A : ℕ) (kl : k≤1520) (lp : 0<l) (pay : l+A=P f) :
    Aug 10 (192*l) (192*l+8+k*W f) ((200+k)*l) 0 (k*A) (1720*l-(200+k)*l) := by
  let V:=k*P f
  have payK:=congrArg (k*·) pay
  rw [Nat.mul_add] at payK
  have unit:=cross192 k f (by omega)
  have oneB : V-k=25*(k*f) := by dsimp only [V,P];rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel];ring
  rw [←oneB] at unit
  have empty:=empty_middle 10 (k*W f) 0 0 (V-0) 0
  have stripe:=repeat_middle (L:=V) (r₀:=0) (m:=k) empty unit l (by dsimp only [V];rw [Nat.mul_comm l k];omega)
  have fit:=Nat.mul_le_mul_right l kl
  have price : 200*l+k*l ≤ 1720*l := by nlinarith only [fit]
  have income : V-k*l=k*A := by dsimp only [V];omega
  have amount : l*(1720-k)=1720*l-k*l := by rw [Nat.mul_comm l _,Nat.sub_mul]
  have side : Aug 10 (192*l) (k*W f) (k*l) 0 (k*A) (1720*l-k*l) := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_comm l 192,Nat.mul_comm l k,income,amount] using stripe
  have old:=core l lp
  have gamma : 1720*l-200*l=1520*l := by omega
  rw [←gamma] at old
  have add:=repeat_third (L:=1720*l) (r₀:=200*l) (m:=k*l) old side 1 (by simpa only [Nat.one_mul] using price)
  simpa only [Nat.one_mul,Nat.zero_add,show 200*l+k*l=(200+k)*l by ring] using add

/-- A rational-grid certificate for the full packet. It accommodates all
positive residual surpluses up to 1520 without a new finite tangent test. -/
theorem grid (h k f l A : ℕ) (kp : 1≤k) (limit : k≤1520) (hf : 8≤f)
    (lp : 0<l) (pay : l+A=25*f+1) (capacity : A≤200+k) (link : h+8=8*l+k*f) :
    Full (192+k) h := by
  have first:=left k f l A limit lp pay
  have next:=right k f l A kp hf pay capacity
  have all:=split_second (a:=10) (r₁:=(200+k)*l) (r₂:=k*A) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=1720*l-(200+k)*l) (γ₂:=k*(G f-A)) (by simpa only [Nat.zero_add] using first)
                                  (by simpa only [Nat.zero_add] using next)
  have bw : 192*l+k*W f=24*h+(192+k) := by dsimp only [W];nlinarith only [link]
  have depth : 192*l+8+k*W f=24*h+(192+k)+8 := by omega
  have marks : (200+k)*l+k*A=25*h+(192+k)+8 := by
    have s:=congrArg (k*·) pay
    nlinarith only [s,link]
  have pa:=Nat.mul_le_mul_right l limit
  have paid1 : (200+k)*l ≤ 1720*l := by nlinarith only [pa]
  have paid2 : A≤G f := by unfold G;omega
  have entire : 1720*l+k*G f=215*h+9*(192+k)-8 := by
    dsimp only [G]; have reserve : 8 ≤ 215*h+9*(192+k) := by omega
    nlinarith only [link,Nat.sub_add_cancel reserve]
  have fibres : 1720*l-(200+k)*l+k*(G f-A) = 215*h+9*(192+k)-8-(25*h+(192+k)+8) := by
    rw [Nat.mul_sub]
    have kcap:=Nat.mul_le_mul_left k paid2
    have x:=Nat.sub_add_cancel paid1
    have y:=Nat.sub_add_cancel kcap
    omega
  simpa only [Full,bw,depth,marks,Nat.zero_add,fibres] using all

theorem full_packet (h : ℕ) (large : 1608 ≤ h) : Full 193 h := by
  let t:=25*h/201
  let f:=h-8*t
  let A:=25*h%201
  have split:=Nat.div_add_mod (25*h) 201
  change 201*t+A=25*h at split
  have rem : A<201 := Nat.mod_lt _ (by decide)
  apply grid h 1 f (t+1) A (by decide) (by decide) (by dsimp only [f];omega)
    (by omega) (by dsimp only [f];omega) (by omega) (by dsimp only [f];omega)

theorem full_packet_194_even (h : ℕ) (large : 1616 ≤ h) (even : Even h) : Full 194 h := by
  obtain ⟨u,rfl⟩:=even
  let t:=25*u/101
  let f:=u-4*t
  let A:=25*u%101
  have split:=Nat.div_add_mod (25*u) 101
  change 101*t+A=25*u at split
  have rem : A<101 := Nat.mod_lt _ (by decide)
  apply grid (u+u) 2 f (25*f+1-A) A (by decide) (by decide) (by dsimp only [f];omega)
    (by dsimp only [f];omega) (by dsimp only [f];omega) (by omega) (by dsimp only [f];omega)

theorem full_packet_195 (h : ℕ) (large : 1827 ≤ h) : Full 195 h := by
  let t:=76*h/203
  let f:=3*h-8*t
  let A:=76*h%203
  have split:=Nat.div_add_mod (76*h) 203
  change 203*t+A=76*h at split
  have rem : A<203 := Nat.mod_lt _ (by decide)
  apply grid h 3 f (25*f+1-A) A (by decide) (by decide) (by dsimp only [f];omega)
    (by dsimp only [f];omega) (by dsimp only [f];omega) (by omega) (by dsimp only [f];omega)

end FriedlandRaisedFull

#print axioms FriedlandRaisedFull.special
#print axioms FriedlandRaisedFull.grid
#print axioms FriedlandRaisedFull.full_packet
#print axioms FriedlandRaisedFull.full_packet_194_even
#print axioms FriedlandRaisedFull.full_packet_195
