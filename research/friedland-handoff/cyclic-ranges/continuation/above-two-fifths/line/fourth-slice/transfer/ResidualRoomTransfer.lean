import FourthResidualGeometry

/-! Dimension slack and a uniform construction for residual complex tangent blocks. -/

namespace FriedlandTransferRoom

open FriedlandFourthFraction (Block Witness join copies scalar_row)
open FriedlandRaisedResidual (Partial)

/-- The parameter-count surplus is unchanged by removing full blocks and subtracting a
common integer stride. Integer coordinates allow this bookkeeping at arbitrary dimensions. -/
theorem room_identity (a b c r q L : ℤ) :
    let S := a+b-2
    let D := a*b-r
    let h := D-S
    let J := c-q*S
    let M := r-q*D
    let u := M-J
    r*(S+c)-a*b*c = u*(S-L*h)-h*(J-L*u) := by
  dsimp
  ring

/-- Put the division remainder on a width-192 row that already carries ordinary
points. The pure tail then has all k surplus columns available. -/
theorem grid (k s h u n a f : ℕ) (positive : 0 < k) (sp : 0 < s)
    (small : s+a ≤ 1720) (depth : a ≤ 24*u) (height : h=8*n+f)
    (marks : n*s+a=25*u) (tail_room : s*(f ⌈/⌉ k) ≤ u) :
    Partial (192+k) h (24*u+s) (25*u+s) := by
  let j := 24*u+s
  let m := 25*u+s
  let unit : Block := ⟨192,1720,s⟩
  let loaded : Block := ⟨192,1720,s+a⟩
  let rest : Block := ⟨24*f+k,215*f+9*k,0⟩
  have total : n*s+(s+a)=m := by dsimp only [m]; omega
  have first : Witness j m unit := by
    have x:=scalar_row 192 j u s (by decide) (by dsimp only [j]; omega)
      (by omega) (by dsimp only [j]; omega)
    simpa only [Witness,j,m,unit,show 24*u+s+u=25*u+s by omega] using x
  have extra : Witness j m loaded := by
    have x:=scalar_row 192 j u (s+a) (by decide) (by dsimp only [j]; omega)
      (by omega) (by dsimp only [j]; omega)
    simpa only [Witness,j,m,loaded,show 24*u+s+u=25*u+s by omega] using x
  have tail : Witness j m rest := by
    simpa only [Witness,j,m,rest,Nat.sub_zero] using
      FriedlandRaisedDonors.positive_cross f k u s positive sp tail_room
  have front := copies n first (by change n*s ≤ m; omega)
  have extended := join front extra (by change n*s+(s+a) ≤ m; omega)
    (Nat.mul_le_mul_left n (show s ≤ 1720 by omega)) (by exact small)
  have all := join extended tail (by change n*s+(s+a)+0 ≤ m; omega)
    (by change n*s+(s+a) ≤ n*1720+1720; have := Nat.mul_le_mul_left n (show s ≤ 1720 by omega); omega)
    (Nat.zero_le _)
  have width : n*192+192+(24*f+k)=24*h+(192+k) := by omega
  have exterior : n*1720+1720+(215*f+9*k)=215*h+9*(192+k)-8 := by omega
  simpa only [Witness,Block.add,Block.copies,unit,loaded,rest,Nat.add_zero,total,
    Nat.sub_self,width,exterior,j,m,Partial,FriedlandRaisedResidual.B,
    FriedlandRaisedResidual.Z] using all

/-- The two rounding losses in this construction depend only on remainders modulo s. -/
theorem of_remainders (k s h u : ℕ) (kp : 0 < k) (sp : 0 < s)
    (size : s+(25*u)%s ≤ 1720) (depth : (25*u)%s ≤ 24*u)
    (height : 8*(25*u/s) ≤ h)
    (room : h*s + 8*((25*u)%s) + k*(u%s) ≤ (200+k)*u) :
    Partial (192+k) h (24*u+s) (25*u+s) := by
  let n:=25*u/s
  let a:=(25*u)%s
  let f:=h-8*n
  have points : n*s+a=25*u := Nat.div_add_mod' _ _
  have division : (u/s)*s+u%s=u := Nat.div_add_mod' _ _
  have split : h=8*n+f := by dsimp only [f,n]; omega
  have paid : f*s ≤ (k*(u/s))*s := by
    change h*s+8*a+k*(u%s) ≤ (200+k)*u at room
    nlinarith only [room, congrArg (fun x : ℕ => 8*x) points,
      congrArg (fun x : ℕ => k*x) division, congrArg (fun x : ℕ => x*s) split]
  have count : f ≤ k*(u/s) := Nat.le_of_mul_le_mul_right paid sp
  have fits := (ceilDiv_le_iff_le_mul kp).2 count
  have tail : s*(f ⌈/⌉ k) ≤ u := (Nat.mul_le_mul_left s fits).trans (Nat.mul_div_le u s)
  exact grid k s h u n a f kp sp size depth split points tail

/-- A fixed rounding reserve suffices, independently of the height. -/
theorem of_bounded_loss (k s h u : ℕ) (kp : 0 < k) (sp : 0 < s)
    (size : s ≤ 860) (wide : s ≤ u) (height : 8*(25*u/s) ≤ h)
    (room : h*s + (8+k)*(s-1) ≤ (200+k)*u) :
    Partial (192+k) h (24*u+s) (25*u+s) := by
  have a := Nat.mod_lt (25*u) sp
  have v := Nat.mod_lt u sp
  have less := Nat.mul_le_mul_left k (show u%s ≤ s-1 by omega)
  apply of_remainders k s h u kp sp (by omega) (by omega) height
  rw [Nat.add_mul] at room
  omega

/-- On affine progressions with slopes 5 and 3, any strictly positive
asymptotic global room suffices for this residual block in the stated range. -/
theorem eventually_partial (k s h₀ u₀ : ℕ) (kp : 0 < k) (lower : 120 < s)
    (upper : s ≤ 860) (growth : 5*s < 3*(200+k)) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Partial (192+k) (5*t+h₀) (24*(3*t+u₀)+s) (25*(3*t+u₀)+s) := by
  refine ⟨s+200*u₀+h₀*s+(8+k)*(s-1), ?_⟩
  intro t large
  have hs : 0<s := by omega
  have base : 200*u₀ ≤ t := by omega
  have reserve : h₀*s+(8+k)*(s-1) ≤ t := by omega
  have upSlope : 601*t ≤ (5*s)*t := Nat.mul_le_mul_right t (by omega)
  have downSlope : (5*s+1)*t ≤ (3*(200+k))*t := Nat.mul_le_mul_right t (by omega)
  have available : 200*(3*t+u₀) ≤ (5*t+h₀)*s := by
    nlinarith only [base,upSlope,Nat.zero_le (h₀*s)]
  have floored := Nat.div_mul_le_self (25*(3*t+u₀)) s
  have height : 8*(25*(3*t+u₀)/s) ≤ 5*t+h₀ := by
    apply Nat.le_of_mul_le_mul_right _ hs
    nlinarith only [available,Nat.mul_le_mul_left 8 floored]
  apply of_bounded_loss k s _ _ kp hs upper (by omega) height
  nlinarith only [reserve,downSlope,Nat.zero_le ((200+k)*u₀)]

end FriedlandTransferRoom

#print axioms FriedlandTransferRoom.room_identity
#print axioms FriedlandTransferRoom.grid
#print axioms FriedlandTransferRoom.of_remainders
#print axioms FriedlandTransferRoom.of_bounded_loss
#print axioms FriedlandTransferRoom.eventually_partial
