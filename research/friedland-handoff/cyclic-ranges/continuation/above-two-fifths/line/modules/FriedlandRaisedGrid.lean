import FriedlandRaisedFull
import FriedlandPositiveSquareSmall
import Batteries.Tactic.OpenPrivate

/-! Mixed full packets with small positive-surplus rows. -/

namespace FriedlandRaisedGrid

set_option maxRecDepth 15000
open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open private FriedlandRaisedFull.scalar192 FriedlandRaisedFull.core from FriedlandRaisedFull

private abbrev W (f u : ℕ) := 24*f+u
private abbrev P (f u : ℕ) := 25*f+u
private abbrev G (f u : ℕ) := 215*f+9*u
abbrev Cap (u n s : ℕ) := Aug 10 (24*(n*s)) (24+u) s 0 (25+u-s) (215*(n*s)-s)

private theorem neutral (j : ℕ) : Aug 10 (24*j) 24 0 0 25 (215*j) := by
  have sq : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  exact FriedlandMidpointGluing.cross (a:=10) (b₀:=24) (c₀:=24) (r₀:=25) (e₀:=190) sq j 1

private theorem plain (k f : ℕ) (bound : k ≤ 1720) :
    Aug 10 192 (24*f+k) k 0 (25*f) (1720-k) := by
  have out:=repeat_third (L:=1720) (r₀:=k) (m:=0) (FriedlandRaisedFull.scalar192 k bound) (neutral 8) f (by simp;exact bound)
  simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,show k+f*24=24*f+k by omega,Nat.mul_comm f 25] using out

theorem default_cap (u n : ℕ) (nu : n*u=8) (low : u ≤ 5) : Cap u n u := by
  unfold Cap
  rw [nu]
  simpa only [Nat.mul_one,Nat.add_sub_cancel] using plain u 1 (by omega)

private theorem square (f u : ℕ) (up : 0 < u) (low : u ≤ 5) :
    Aug 10 (W f u) (W f u) 0 0 (P f u) (G f u) := by
  have good:=FriedlandRaisedDonors.positive_square_small 22 f u up low
  change Aug 10 (24*f+u) (24*f+u) 0 0 (24*f+u+f) (9*(24*f+u)-f) at good
  simpa only [W,P,G,show 24*f+u+f=25*f+u by omega,show 9*(24*f+u)-f=215*f+9*u by omega] using good

/-- A mixed tile with s ordinary points. A fixed small cap handles the
remainder and a positive-surplus square handles all other middle coordinates. -/
theorem special (f u n s : ℕ) (up : 0 < u) (low : u ≤ 5) (room : s ≤ u+25)
    (enough : n*s+1 ≤ f) (cash : s ≤ 215*(n*s)) (cap : Cap u n s) :
    let g:=f-n*s
    Aug 10 (W f u) (W g u) s 0 (25*g+u-s) (G f u-s) := by
  intro g
  have gp : 1 ≤ g := by dsimp only [g];omega
  have plus : g+n*s=f := Nat.sub_add_cancel (by omega)
  have line:=repeat_third (L:=215*(n*s)) (r₀:=s) (m:=0) cap (neutral (n*s)) (g-1) (by simp;exact cash)
  have small : Aug 10 (24*(n*s)) (W g u) s 0 (25*g+u-s) (215*(n*s)-s) := by
    simpa only [Nat.zero_add,Nat.mul_zero,Nat.add_zero,show 24+u+(g-1)*24=W g u by unfold W;omega,
                show 25+u-s+(g-1)*25=25*g+u-s by omega] using line
  have pure : Aug 10 (W g u) (W g u) 0 0 (25*g+u-s+s) (G g u) := by
    simpa only [Nat.sub_add_cancel (show s ≤ 25*g+u by omega)] using square g u up low
  have out:=split_second (r₁:=s) (r₂:=0) (α₁:=0) (α₂:=0) (β:=25*g+u-s) (γ₁:=215*(n*s)-s) (γ₂:=G g u)
    (by simpa only [Nat.add_zero] using small) pure
  have wb : 24*(n*s)+W g u=W f u := by unfold W;omega
  have cost : 215*(n*s)-s+G g u=G f u-s := by unfold G;omega
  simpa only [Nat.zero_add,Nat.add_zero,wb,cost] using out

private theorem row {f u n s t l j : ℕ} (up : 0 < u) (low : u ≤ 5) (tp : 0 < t)
    (nu : n*u=8) (room : s ≤ u+25) (enough : n*s+1 ≤ f) (ub : u ≤ s)
    (cash : s ≤ 215*(n*s)) (cap : Cap u n s) (bound : j+1 ≤ 25*n+t)
    (pay : u*l+(u*j+s)=P f u) :
    Aug 10 (W f u) (192*l+8+t*W f u) (u*j+s) 0
      ((200+t*u)*l+(t-1)*(u*j+s)) (G f u-(u*j+s)) := by
  let N:=25*n+t
  let z:=N-(j+1)
  let A:=u*j+s
  have zback : z+(j+1)=N := Nat.sub_add_cancel bound
  have upCost:=Nat.mul_le_mul_left n ub
  have fu : n*u+1 ≤ f := by omega
  have fg : 0 < f-n*s := by omega
  have gu : 0 < f-n*u := by omega
  have cashU : u ≤ 215*(n*u) := by rw [nu];omega
  have start:=swap_last_two (empty_middle 10 (W f u) 0 0 (G f u-0) 0)
  have qs:=repeat_third (L:=G f u) (r₀:=0) (m:=0) start (square f u up low) z (by simp)
  have zero : Aug 10 (W f u) (z*W f u) 0 0 (z*P f u) (G f u-0) := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.sub_zero] using qs
  have fit : A ≤ G f u := by dsimp only [A,P,G] at pay ⊢;omega
  have two:=special f u n u up low (by omega) fu cashU (default_cap u n nu low)
  have pieces:=repeat_third (L:=G f u) (r₀:=0) (m:=u) zero two j (by
    rw [Nat.zero_add,Nat.mul_comm j u];dsimp only [A] at fit;omega)
  have last:=special f u n s up low room enough cash cap
  have old : Aug 10 (W f u) (z*W f u+j*W (f-n*u) u) (j*u) 0
      (z*P f u+j*(25*(f-n*u)+u-u)) (G f u-j*u) := by simpa only [Nat.zero_add] using pieces
  have run:=repeat_third (L:=G f u) (r₀:=j*u) (m:=s) old last 1
    (by rw [Nat.one_mul,Nat.mul_comm j u];exact fit)
  have wsub (v : ℕ) (fits : n*v ≤ f) : W (f-n*v) u+24*(n*v)=W f u := by unfold W;omega
  have psub (v : ℕ) (fits : n*v ≤ f) (can : v ≤ 25*(f-n*v)+u) :
      25*(f-n*v)+u-v+(25*n+1)*v=P f u := by
    have sub:=Nat.sub_add_cancel can
    have back:=congrArg (25*·) (Nat.sub_add_cancel fits)
    unfold P;nlinarith only [sub,back]
  have comp : 25*n*W f u=24*n*P f u+8 := by dsimp only [W,P];nlinarith only [nu]
  have w1:=wsub u (by omega)
  have w2:=wsub s (by omega)
  have p1:=psub u (by omega) (by omega)
  have p2:=psub s (by omega) (by omega)
  have width1:=congrArg (·*W f u) zback
  have price1:=congrArg (·*P f u) zback
  dsimp only [N] at width1 price1
  have lift1:=congrArg (24*n*·) pay
  have mass : 24*n*(u*l)=192*l := by
    calc 24*n*(u*l)=24*(n*u)*l := by ring
         _=192*l := by rw [nu]
  have width : z*W f u+j*W (f-n*u) u+W (f-n*s) u=192*l+8+t*W f u := by
    nlinarith only [congrArg (j*·) w1,w2,width1,lift1,comp,mass]
  have lift2:=congrArg ((25*n+t)*·) pay
  have cMass : 25*n*(u*l)=200*l := by
    calc 25*n*(u*l)=25*(n*u)*l := by ring
         _=200*l := by rw [nu]
  have pred:=congrArg (·*(u*j+s)) (show t-1+1=t by omega)
  have beta : z*P f u+j*(25*(f-n*u)+u-u)+(25*(f-n*s)+u-s)
      =(200+t*u)*l+(t-1)*(u*j+s) := by
    nlinarith only [congrArg (j*·) p1,p2,price1,lift2,cMass,pred]
  simpa only [Nat.one_mul,Nat.zero_add,width,beta,Nat.mul_comm j u] using run

/-- A full packet formed from t equal positive-surplus rows and one core.
The crossed side uses exactly t*u ordinary points per old 192-column block. -/
theorem grid {f u n s t l j h : ℕ} (up : 0 < u) (low : u ≤ 5) (tp : 0 < t)
    (nu : n*u=8) (room : s ≤ u+25) (enough : n*s+1 ≤ f) (ub : u ≤ s)
    (cash : s ≤ 215*(n*s)) (cap : Cap u n s) (bound : j+1 ≤ 25*n+t)
    (pay : u*l+(u*j+s)=P f u) (link : h+8=8*l+t*f) (lp : 0 < l) (kl : t*u ≤ 1520) :
    FriedlandRaisedFull.Full (192+t*u) h := by
  let k:=t*u
  let A:=u*j+s
  let R:=t*P f u
  have eq:=congrArg (t*·) pay
  have divs : R=k*l+t*A := by dsimp only [k,A,R];nlinarith only [eq]
  have r0:=row (t:=t) up low tp nu room enough ub cash cap bound pay
  have rfit : A ≤ G f u := by dsimp only [A,P,G] at pay ⊢;omega
  let V:=(200+k)*l+t*A
  have vb : V-A=(200+k)*l+(t-1)*A := by
    have id:=congrArg (·*A) (show t-1+1=t by omega)
    have mult:=Nat.mul_le_mul_right A (show 1 ≤ t from tp)
    rw [Nat.one_mul] at mult
    dsimp only [V];nlinarith only [id,Nat.sub_add_cancel (show A ≤ (200+k)*l+t*A by omega)]
  change Aug 10 (W f u) (192*l+8+t*W f u) A 0 ((200+k)*l+(t-1)*A) (G f u-A) at r0
  rw [←vb] at r0
  have empty:=empty_middle 10 (192*l+8+t*W f u) 0 0 (V-0) 0
  have rr:=repeat_middle (L:=V) (r₀:=0) (m:=A) empty r0 t (by dsimp only [V];simp only [Nat.zero_add];omega)
  have right : Aug 10 (t*W f u) (192*l+8+t*W f u) (t*A) 0 ((200+k)*l) (t*(G f u-A)) := by
    simpa only [V,Nat.zero_add,Nat.mul_zero,Nat.add_sub_cancel] using rr
  have part:=plain k (t*f) (by dsimp only [k];omega)
  have wk : 24*(t*f)+k=t*W f u := by dsimp only [k,W];ring
  have beta : R-k=25*(t*f) := by
    have id : R=25*(t*f)+k := by dsimp only [R,k,P];ring
    rw [id,Nat.add_sub_cancel]
  rw [wk,←beta] at part
  have emp:=empty_middle 10 (t*W f u) 0 0 (R-0) 0
  have cRun:=repeat_middle (L:=R) (r₀:=0) (m:=k) emp part l (by rw [Nat.zero_add,Nat.mul_comm l k];omega)
  have xs : Aug 10 (192*l) (t*W f u) (k*l) 0 (t*A) (1720*l-k*l) := by
    simpa only [Nat.zero_add,Nat.mul_zero,Nat.mul_comm l 192,Nat.mul_comm l k,
                show R-k*l=t*A by omega,show l*(1720-k)=1720*l-k*l by rw [Nat.mul_comm l _,Nat.sub_mul]] using cRun
  have old : Aug 10 (192*l) (192*l+8) (200*l) 0 0 (1720*l-200*l) := by
    simpa only [show 1720*l-200*l=1520*l by omega] using FriedlandRaisedFull.core l lp
  have fcost : (200+k)*l ≤ 1720*l := by
    have more:=Nat.mul_le_mul_right l kl
    change k*l ≤ 1520*l at more
    nlinarith only [more]
  have left0:=repeat_third (L:=1720*l) (r₀:=200*l) (m:=k*l) old xs 1
    (by simpa only [Nat.one_mul,Nat.add_mul] using fcost)
  have left : Aug 10 (192*l) (192*l+8+t*W f u) ((200+k)*l) 0 (t*A) (1720*l-(200+k)*l) := by
    simpa only [Nat.one_mul,Nat.zero_add,show 200*l+k*l=(200+k)*l by ring] using left0
  have all:=split_second (r₁:=(200+k)*l) (r₂:=t*A) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=1720*l-(200+k)*l) (γ₂:=t*(G f u-A)) (by simpa only [Nat.zero_add] using left)
                                       (by simpa only [Nat.zero_add] using right)
  have bw : 192*l+t*W f u=24*h+(192+k) := by dsimp only [W,k];nlinarith only [link]
  have depth : 192*l+8+t*W f u=24*h+(192+k)+8 := by omega
  have marks : (200+k)*l+t*A=25*h+(192+k)+8 := by
    have mass:=congrArg (t*·) pay
    dsimp only [k,A,P] at mass ⊢
    nlinarith only [mass,link]
  have entire : 1720*l+t*G f u=215*h+9*(192+k)-8 := by
    have reserve : 8 ≤ 215*h+9*(192+k) := by omega
    dsimp only [k] at reserve;dsimp only [G,k];nlinarith only [link,Nat.sub_add_cancel reserve]
  have fibres : 1720*l-(200+k)*l+t*(G f u-A)=215*h+9*(192+k)-8-(25*h+(192+k)+8) := by
    rw [Nat.mul_sub]
    have enoughR:=Nat.mul_le_mul_left t rfit
    have a:=Nat.sub_add_cancel fcost
    have b:=Nat.sub_add_cancel enoughR
    omega
  simpa only [FriedlandRaisedFull.Full,bw,depth,marks,Nat.zero_add,fibres] using all

end FriedlandRaisedGrid

#print axioms FriedlandRaisedGrid.special
#print axioms FriedlandRaisedGrid.grid
