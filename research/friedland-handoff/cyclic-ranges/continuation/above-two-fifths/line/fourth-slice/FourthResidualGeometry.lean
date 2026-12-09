import RaisedCapPacking
import RaisedPositiveCross
import RaisedResidualGeometry
import Batteries.Tactic.OpenPrivate

/-! Fractional packets from a split of the middle dimension into rows with
independent exterior budgets. -/

namespace FriedlandFourthFraction

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open private FriedlandEuclideanRectangles.pad from FriedlandTwoFifthsPropagation
open private FriedlandRaisedFull.scalar from RaisedFiniteFull
open private FriedlandFinitePacking.neutral from RaisedCapPacking

/-- A bounded saving permits any middle-fibre surplus. Cut off whole
squares and spend the remainder on one rectangle. -/
theorem pure_row (w c f u : ℕ) (small : f ≤ 8) (fit : f ≤ w)
    (cap : f*c ≤ u*w) : Aug 10 w c 0 0 (c+u) (9*w-f) := by
  by_cases zero : w=0
  · subst w; exact empty_middle _ _ _ _ _ _
  have pos : 0<w := by omega
  let q:=c/w
  let d:=c%w
  have dim : q*w+d=c := Nat.div_add_mod' c w
  have rem : d<w := Nat.mod_lt _ pos
  have weight : (q*f)*w+f*d=f*c := by
    rw [←dim]; ring
  have room : q*f ≤ u := Nat.le_of_mul_le_mul_right
    (show (q*f)*w ≤ u*w by omega) pos
  let k:=min (u-q*f) f
  have fitk : k ≤ 8 := (Nat.min_le_right _ _).trans small
  have tail : f*d ≤ k*w := by
    have balance := congrArg (·*w) (Nat.sub_add_cancel room)
    have space : f*d ≤ (u-q*f)*w := by rw [Nat.add_mul] at balance; omega
    have other := Nat.mul_le_mul_left f rem.le
    unfold k
    rcases le_total (u-q*f) f with le|le
    · simpa only [Nat.min_eq_left le] using space
    · simpa only [Nat.min_eq_right le] using other
  have sq := FriedlandCyclicRectangle.rectangle 8 w w f f pos small fit le_rfl
  have cut := FriedlandCyclicRectangle.rectangle 8 w d f k pos fitk fit tail
  let g:=9*w-f
  have sq' : Aug 10 w w 0 0 (w+f) (g-0) := sq
  have cut' : Aug 10 w d 0 0 (d+k) (g-0) := cut
  have moved := repeat_third (L:=g) (r₀:=0) (m:=0) cut' sq' q (by simp)
  have depth : d+q*w=c := by omega
  have charge : d+k+q*(w+f)=c+(q*f+k) := by rw [Nat.mul_add];omega
  have enough : q*f+k ≤ u := by have := Nat.min_le_left (u-q*f) f; dsimp only [k];omega
  have piece : Aug 10 w c 0 0 (c+(q*f+k)) g := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,depth,charge] using moved
  have done := FriedlandEuclideanRectangles.pad piece (u-(q*f+k))
  simpa only [show c+(q*f+k)+(u-(q*f+k))=c+u by omega] using done

/-- A height-zero row pays for its ordinary marks with scalar slices.
The remaining third coordinates form a pure rectangular row. -/
theorem scalar_row (w j u a : ℕ) (wide : 8 ≤ w) (size : a ≤ j)
    (paid : a ≤ 9*w-8) (room : 8*(j-a) ≤ u*w) :
    Aug 10 w j a 0 (j+u-a) (9*w-8-a) := by
  have basic:=FriedlandRaisedFull.scalar w a (by omega) paid
  have side:=pure_row w (j-a) 8 u le_rfl wide room
  have both:=repeat_third (L:=9*w-8) (r₀:=a) (m:=0) basic side 1 (by simp;exact paid)
  simpa only [Nat.one_mul,Nat.add_zero,Nat.zero_add,
      show a+(j-a)=j by omega, show j-a+u=j+u-a by omega] using both

structure Block where
  width : ℕ
  exterior : ℕ
  points : ℕ
  deriving DecidableEq

def Block.add (x y : Block) : Block :=
  ⟨x.width+y.width,x.exterior+y.exterior,x.points+y.points⟩

def Block.copies (n : ℕ) (x : Block) : Block :=
  ⟨n*x.width,n*x.exterior,n*x.points⟩

abbrev Witness (j m : ℕ) (x : Block) :=
  Aug 10 x.width j x.points 0 (m-x.points) (x.exterior-x.points)

theorem join {j m : ℕ} {x y : Block} (left : Witness j m x) (right : Witness j m y)
    (cash : x.points+y.points ≤ m) (xfit : x.points ≤ x.exterior) (yfit : y.points ≤ y.exterior) :
    Witness j m (x.add y) := by
  let paid:=m-(x.points+y.points)
  have out:=split_second (a:=10) (r₁:=x.points) (r₂:=y.points) (α₁:=0) (α₂:=0) (β:=paid)
    (γ₁:=x.exterior-x.points) (γ₂:=y.exterior-y.points)
    (by simpa only [show paid+y.points=m-x.points by dsimp only [paid];omega] using left)
    (by simpa only [show paid+x.points=m-y.points by dsimp only [paid];omega] using right)
  simpa only [Witness,Block.add,Nat.zero_add,
    show x.exterior-x.points+(y.exterior-y.points)=x.exterior+y.exterior-(x.points+y.points) by omega]
    using out

theorem copies {j m : ℕ} {x : Block} (n : ℕ) (part : Witness j m x) (cash : n*x.points ≤ m) :
    Witness j m (x.copies n) := by
  have start : Aug 10 0 j 0 0 (m-0) 0 := empty_middle _ _ _ _ _ _
  have out:=repeat_middle (L:=m) (r₀:=0) (m:=x.points) start part n (by simpa using cash)
  simpa only [Witness,Block.copies,Nat.zero_add,Nat.mul_sub] using out

/-- A short list of rectangular row types can encode a balanced distribution
of middle widths without expanding a copy for every row. -/
structure Row where
  count : ℕ
  width : ℕ
  saving : ℕ
  marks : ℕ
  deriving DecidableEq

def Row.block (x : Row) : Block := ⟨x.width,9*x.width-x.saving,x.marks⟩

def total : List Row → Block
  | [] => ⟨0,0,0⟩
  | x::xs => (x.block.copies x.count).add (total xs)

def Row.Ready (x : Row) (j u : ℕ) : Prop :=
  x.saving ≤ 8 ∧ x.saving ≤ x.width ∧ x.marks ≤ 9*x.width-x.saving ∧
  (if x.marks=0 then x.saving*j ≤ u*x.width else
     x.saving=8 ∧ x.marks ≤ j ∧ 8*(j-x.marks) ≤ u*x.width)

instance (x : Row) (j u : ℕ) : Decidable (x.Ready j u) := by unfold Row.Ready;infer_instance

private theorem one (x : Row) (j u : ℕ) (ok : x.Ready j u) :
    Witness j (j+u) x.block := by
  obtain ⟨small,fit,paid,room⟩:=ok
  by_cases zero : x.marks=0
  · rw [if_pos zero] at room
    simpa only [Witness,Row.block,zero,Nat.sub_zero] using pure_row x.width j x.saving u small fit room
  · rw [if_neg zero] at room
    obtain ⟨saved,size,tail⟩:=room
    simpa only [Witness,Row.block,saved] using
      scalar_row x.width j u x.marks (by omega) size (by omega) tail

theorem build (xs : List Row) (j u : ℕ)
    (each : ∀ x∈xs, x.Ready j u) (cash : (total xs).points ≤ j+u) :
    Witness j (j+u) (total xs) ∧ (total xs).points ≤ (total xs).exterior := by
  induction xs with
  | nil => exact ⟨empty_middle _ _ _ _ _ _,by decide⟩
  | cons x xs ih =>
    have ready:=each x (by simp)
    have old:=ih (fun y hy=>each y (by simp [hy])) (by
      change x.count*x.marks+(total xs).points ≤ j+u at cash;omega)
    have stripe:=copies x.count (one x j u ready) (by
      change x.count*x.marks+(total xs).points ≤ j+u at cash
      change x.count*x.marks ≤ j+u;omega)
    have price : (x.block.copies x.count).points ≤ (x.block.copies x.count).exterior :=
      Nat.mul_le_mul_left x.count ready.2.2.1
    exact ⟨join stripe old.1 cash price old.2,Nat.add_le_add price old.2⟩

/-- One height-zero row receives the remainder of the ordinary marks.
The remaining positive-width columns use the rectangular positive-surplus theorem. -/
theorem cofinite_grid (k s h u l a f : ℕ) (positive : 1<k) (sp : 0<s)
    (small : s ≤ 1720) (fit : a ≤ s) (height : h=8*l+f)
    (counts : l*s+a=25*u+s) (first : 8*(s-a) ≤ u)
    (last : s*(f ⌈/⌉ (k-1)) ≤ u) :
    FriedlandRaisedResidual.Partial (192+k) h (24*u+s) (25*u+s) := by
  let j:=24*u+s
  let m:=25*u+s
  let unit : Block := ⟨192,1720,s⟩
  let active : Block := ⟨193,1729,a⟩
  let rest : Block := ⟨24*f+(k-1),215*f+9*(k-1),0⟩
  have base : Witness j m unit := by
    have made:=FriedlandFinitePacking.neutral u s small
    simpa only [Witness,j,m,unit,Nat.add_sub_cancel] using made
  have center : Witness j m active := by
    have old:=scalar_row 193 j u a (by decide) (by dsimp only [j];omega)
      (by omega) (by dsimp only [j];omega)
    simpa only [Witness,j,m,active,show 24*u+s+u=25*u+s by omega] using old
  have tail : Witness j m rest := by
    simpa only [Witness,j,m,rest,Nat.sub_zero] using
      FriedlandRaisedDonors.positive_cross f (k-1) u s (by omega) sp last
  have front:=copies l base (by change l*s ≤ 25*u+s;omega)
  have placed:=join front center (by change l*s+a ≤ 25*u+s;omega)
    (Nat.mul_le_mul_left l small) (by change a ≤ 1729;omega)
  have done:=join placed tail (by change l*s+a+0 ≤ 25*u+s;omega)
    (by change l*s+a ≤ l*1720+1729;have :=Nat.mul_le_mul_left l small;omega) (Nat.zero_le _)
  have width : l*192+193+(24*f+(k-1))=24*h+(192+k) := by omega
  have level : l*1720+1729+(215*f+9*(k-1))=215*h+9*(192+k)-8 := by omega
  simpa only [Witness,Block.add,Block.copies,rest,active,unit,j,m,Nat.add_zero,
    counts,Nat.sub_self,width,level,FriedlandRaisedResidual.Partial,FriedlandRaisedResidual.B,
    FriedlandRaisedResidual.Z] using done

end FriedlandFourthFraction

#print axioms FriedlandFourthFraction.pure_row
#print axioms FriedlandFourthFraction.build
#print axioms FriedlandFourthFraction.cofinite_grid
