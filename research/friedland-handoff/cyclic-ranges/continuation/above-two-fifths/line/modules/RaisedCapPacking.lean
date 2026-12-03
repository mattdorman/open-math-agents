import RaisedFiniteFull
import Batteries.Tactic.OpenPrivate

/-! Finite mixed pieces for early heights. The three counts of a piece are additive. -/

namespace FriedlandFinitePacking

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open FriedlandRaisedFull (Full)
open private FriedlandRaisedFull.scalar from RaisedFiniteFull

/-- A positive-width component with v relations, s surplus coordinates and m ordinary points. -/
abbrev Piece (δ f v s m : ℕ) := Aug 10 (24*f+δ) (24*v+s) m 0 (25*v+s-m) (215*f+9*δ-m)

private theorem copy {δ f v s a v₁ s₁ a₁ : ℕ} (t : ℕ)
    (init : Piece δ f v s a) (unit : Piece δ f v₁ s₁ a₁)
    (paid : a ≤ 25*v+s) (paid₁ : a₁ ≤ 25*v₁+s₁) (fit : a+t*a₁ ≤ 215*f+9*δ) :
    Piece δ f (v+t*v₁) (s+t*s₁) (a+t*a₁) := by
  have made := repeat_third (L := 215*f+9*δ) init unit t fit
  have beta : 25*v+s-a+t*(25*v₁+s₁-a₁) = 25*(v+t*v₁)+(s+t*s₁)-(a+t*a₁) := by
    have left := Nat.sub_add_cancel paid
    have right := congrArg (t*·) (Nat.sub_add_cancel paid₁)
    have total : 25*(v+t*v₁)+(s+t*s₁) = (25*v+s)+t*(25*v₁+s₁) := by ring
    rw [Nat.mul_add] at right
    rw [total]
    omega
  simpa only [Piece, Nat.mul_zero, Nat.add_zero, beta,
    show 24*v+s+t*(24*v₁+s₁)=24*(v+t*v₁)+(s+t*s₁) by ring] using made

/-- A list of surplus-unit/ordinary-mark templates, with at most j relation rows each. -/
abbrev units (δ j a : ℕ) := (8/δ*a)/j+1
abbrev rows (δ j a : ℕ) := j*units δ j a - (8/δ)*a
abbrev Cap (δ j a : ℕ) :=
  Piece δ (j+8) (rows δ j a) (δ*units δ j a) (δ*units δ j a+a)

/-- Realize a single width-192 block in a common tall third space. -/
private theorem neutral (H A : ℕ) (fit : A ≤ 1720) : Aug 10 192 (24*H+A) A 0 (25*H) (1720-A) := by
  have sq : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  have tile : Aug 10 192 24 0 0 25 (1720-0) :=
    FriedlandMidpointGluing.cross (a := 10) (b₀ := 24) (c₀ := 24) (r₀ := 25) (e₀ := 190) sq 8 1
  have grow := repeat_third (L := 1720) (r₀ := A) (m := 0)
    (FriedlandRaisedFull.scalar 192 A (by decide) fit) tile H (by simpa using fit)
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_comm H 24, Nat.mul_comm H 25,
    Nat.add_comm A (24*H)] using grow

/-- The middle split only needs one positive row, repeated u times, together with the known
neutral rows. Each positive row may have any surplus δ. -/
theorem full_of_piece (h k δ u f l A : ℕ) (surplus : k=u*δ) (small : k≤1520)
    (link : h+8=8*l+u*f) (pay : δ*l+A=25*f+δ)
    (part : Piece δ f h (200+k) A) : Full (192+k) h := by
  let N:=200+k
  let D:=25*h+N
  have sizes : 192*l+u*(24*f+δ)=24*h+(192+k) := by nlinarith only [surplus, link]
  have mass : l*N+u*A=D := by
    have product := congrArg (u*·) pay
    have blocks := congrArg (·*l) surplus
    dsimp only [D,N]
    nlinarith only [product, blocks, surplus, link]
  have one : Aug 10 192 (24*h+N) N 0 (D-N) (1720-N) := by
    simpa only [show D-N=25*h by dsimp only [D]; omega] using neutral h N (by dsimp only [N]; omega)
  have empty := empty_middle 10 (24*h+N) 0 0 (D-0) 0
  have lhs := repeat_middle (L:=D) (r₀:=0) (m:=N) empty one l (by simp only [Nat.zero_add]; omega)
  have rhs : Aug 10 (24*f+δ) (24*h+N) A 0 (D-A) (215*f+9*δ-A) := part
  have both := repeat_middle (L:=D) (r₀:=l*N) (m:=A) (by simpa only [Nat.zero_add] using lhs) rhs u mass.le
  have cash : l*(1720-N)+u*(215*f+9*δ-A)+D=215*h+9*(192+k)-8 := by
    have left := congrArg (l*·) (Nat.sub_add_cancel (show N≤1720 by dsimp only [N]; omega))
    have right := congrArg (u*·) (Nat.sub_add_cancel (show A≤215*f+9*δ by omega))
    rw [Nat.mul_add] at left right
    have total : l*1720+u*(215*f+9*δ)+8=215*h+9*(192+k) := by nlinarith only [link, surplus]
    omega
  simpa only [FriedlandRaisedFull.Full, Nat.mul_comm l 192, sizes, mass, Nat.sub_self, show 24*h+(192+k)+8=24*h+N by dsimp only [N];omega,
    show 25*h+(192+k)+8=D by dsimp only [D,N];omega, show 215*h+9*(192+k)-8-D=l*(1720-N)+u*(215*f+9*δ-A) by omega] using both

/-- Combine regular units with copies of a maximum-bonus tile and at most one remainder tile.
The only hypothesis on the two sizes is the amount of available surplus units. -/
theorem packed_row (δ j U x : ℕ) (jp : 0<j) (divides : δ*(8/δ)=8)
    (regular : Piece δ (j+8) j δ δ)
    (templates : ∀ a, 1≤a → a≤j → Cap δ j a)
    (fitUnits : (x/j)*units δ j j + units δ j (x%j) ≤ U)
    (fitMarks : δ*U+x ≤ 215*(j+8)+9*δ) (short : j≤7) :
    ∃ v, δ*v+8*(δ*U+x)=(j+8)*(δ*U) ∧ Piece δ (j+8) v (δ*U) (δ*U+x) := by
  let Q:=x/j
  let a:=x%j
  let L:=units δ j j
  let T:=units δ j a
  let N:=U-(Q*L+T)
  let V:=rows δ j a
  have aq : a<j := Nat.mod_lt _ jp
  have spend : Q*j+a=x := Nat.div_add_mod' x j
  have leftover : N+(Q*L+T)=U := Nat.sub_add_cancel fitUnits
  have Lcalc : L=8/δ+1 := by
    dsimp only [L, units]
    rw [Nat.mul_div_cancel _ jp]
  have bigRows : rows δ j j=j := by dsimp only [rows]; change j*L-(8/δ)*j=j; rw [Lcalc, Nat.mul_add, Nat.mul_one, Nat.mul_comm j (8/δ)]; omega
  have arith : V+(8/δ)*a=j*T := by
    have tally := Nat.div_add_mod ((8/δ)*a) j
    have rem := Nat.mod_lt ((8/δ)*a) jp
    change j*T-(8/δ)*a+(8/δ)*a=j*T
    apply Nat.sub_add_cancel
    dsimp only [T, units]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have positive : 0<V := by
    have tally := Nat.div_add_mod ((8/δ)*a) j
    have rem := Nat.mod_lt ((8/δ)*a) jp
    dsimp only [T, units] at arith
    rw [Nat.mul_add,Nat.mul_one] at arith
    omega
  have big : Piece δ (j+8) j (δ*L) (δ*L+j) := by
    simpa only [Cap, bigRows] using templates j jp le_rfl
  have tail : Piece δ (j+8) V (δ*T) (δ*T+a) := by
    by_cases az:a=0
    · simpa only [V, T, az, rows, units, Nat.mul_zero, Nat.zero_div, Nat.zero_add, Nat.mul_one,
        Nat.sub_zero, Nat.add_zero] using regular
    · exact templates a (by omega) aq.le
  have budgetEq : δ*N+Q*(δ*L+j)+(δ*T+a)=δ*U+x := by
    have pay := congrArg (δ*·) leftover
    nlinarith only [pay, spend]
  have start : Piece δ (j+8) 0 0 0 := by
    simpa only [Piece, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] using
      swap_last_two (empty_middle 10 (24*(j+8)+δ) 0 0 (215*(j+8)+9*δ) 0)
  have first := copy N start regular (by omega) (by omega) (by
    rw [Nat.zero_add, Nat.mul_comm N δ]; omega)
  have second := copy Q first big (by omega) (by omega) (by
    rw [Nat.zero_add, Nat.mul_comm N δ]; omega)
  have final := copy 1 second tail (by
    rw [Nat.mul_add Q (δ*L) j]
    omega) (by omega) (by
    simp only [Nat.zero_add,Nat.one_mul,Nat.mul_comm N δ]; omega)
  let v:=N*j+Q*j+V
  have extra : δ*N+Q*(δ*L)+δ*T=δ*U := by
    have pay:=congrArg (δ*·) leftover
    nlinarith only [pay]
  have amount : δ*v+8*(δ*U+x)=(j+8)*(δ*U) := by
    have pay:=congrArg (δ*·) leftover
    have vrow:=congrArg (δ*·) arith
    have factor := congrArg (·*a) divides
    have bigFactor : δ*j*L=δ*j+8*j := by rw [Lcalc]; nlinarith only [congrArg (·*j) divides]
    have bigAll:=congrArg (Q*·) bigFactor
    have unitsAll:=congrArg (j*·) pay
    dsimp only [v]
    nlinarith only [vrow,factor,bigAll,unitsAll,spend]
  refine ⟨v,amount,?_⟩
  simpa only [Nat.zero_add,Nat.one_mul,extra,Nat.mul_comm N δ,budgetEq, v] using final

end FriedlandFinitePacking

#print axioms FriedlandFinitePacking.full_of_piece
#print axioms FriedlandFinitePacking.packed_row
