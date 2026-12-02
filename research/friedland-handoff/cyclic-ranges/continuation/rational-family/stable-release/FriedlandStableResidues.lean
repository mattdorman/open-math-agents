import FriedlandRationalLines

/-! Beyond an explicit cutoff, rounding on a rational-offset line depends on two residues alone. -/

namespace FriedlandStableResidues

/-- Freeze the sign of the affine gap in the ceiling price. -/
private theorem sign_rule {b n h d L p k D e : ℤ} (bp : 0<b) (hp : 0<h)
    (pp : 1 ≤ p) (kp : 1 ≤ k) (upper : k ≤ L) (rem : 0 ≤ e ∧ e<L)
    (positive : 1 ≤ n) (factor : h*d=L+1) (den : h*D+e=p*L*(b+n))
    (late : p*L*L*n<b) : d*b*e<k*D ↔ e<p*k := by
  have formula : h*(k*D-d*b*e)=b*(L*(p*k-e)-e)+k*(p*L*n-e) := by
    linear_combination k*den - (b*e)*factor
  have lp : 0<L := by omega
  have pl := mul_le_mul_of_nonneg_right pp lp.le
  have pn := mul_le_mul_of_nonneg_left positive (show 0 ≤ p*L by positivity)
  have base : 0 ≤ p*L*n-e := by nlinarith only [rem.2,pl,pn]
  constructor
  · intro hit
    by_contra! fall
    have pK := mul_le_mul_of_nonneg_right pp (by omega : 0≤k)
    have nonpos := mul_nonpos_of_nonneg_of_nonpos lp.le (sub_nonpos.mpr fall)
    have rate : L*(p*k-e)-e ≤ -1 := by nlinarith only [kp,pK,fall,nonpos]
    have main := mul_le_mul_of_nonneg_left rate bp.le
    have clipped := mul_le_mul_of_nonneg_right upper base
    have eb := mul_nonneg lp.le rem.1
    have loss := mul_pos hp (sub_pos.mpr hit)
    nlinarith only [main,clipped,eb,late,loss,formula]
  · intro high
    have rate := mul_le_mul_of_nonneg_left (show 1 ≤ p*k-e by omega) lp.le
    have gain : 0 < L*(p*k-e)-e := by nlinarith only [rate,rem.2]
    have main := mul_pos bp gain
    have spare := mul_nonneg (show 0≤k by omega) base
    by_contra! fail
    have bad:=mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr fail)
    linarith only [main,spare,bad,formula]

/-- For b beyond the cutoff, the exact ceiling is Z(b) unless the physical
rounding remainder is at least p times the distance to the next L period. -/
theorem eventual_count (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (late : p*(h*d-1)*(h*d-1)*(p*d-2)<b) :
    let a:=p*d
    let L:=h*d-1
    let q:=h*(a-1)-p
    let S:=a+b-2
    let c:=q*S/h
    let e:=q*S%h
    let Z:=(a-1)*b-b/L
    a*b*c ⌈/⌉ (S+c) = if e<p*(L-b%L) then Z else Z-1 := by
  intro a L q S c e Z
  let n:=a-2
  let k:=L-b%L
  let D:=S+c
  have big : 5*p ≤ a := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left p hd
  have ap : 5 ≤ a := by omega
  have hpos : 0<h := by omega
  have d3:=Nat.mul_le_mul_left h hd
  have period : L+1=h*d := Nat.sub_add_cancel (by omega)
  have lp : 0<L := by omega
  have bpos : 0<b := by omega
  have ep := Nat.mod_lt (q*S) hpos
  have bound : e<L := by dsimp only [e];omega
  have kpos : 1 ≤ k := Nat.sub_pos_of_lt (Nat.mod_lt b lp)
  have kbound : k ≤ L := Nat.sub_le _ _
  have height : 1 ≤ n := by dsimp only [n];omega
  have slope : q+p=h*(a-1) :=
    Nat.sub_add_cancel ((show p ≤ a-1 by omega).trans (Nat.le_mul_of_pos_left _ hpos))
  have area := congrArg (p*·) period
  have restore := congrArg (h*·) (Nat.sub_add_cancel (show 1≤a by omega))
  simp only [Nat.mul_add,Nat.mul_one] at area restore
  have cross : p*(h*d)=h*a := by dsimp only [a];ring
  have mass : p*L=h+q := by omega
  have rem := Nat.div_add_mod (q*S) h
  change h*c+e=q*S at rem
  have width : S=b+n := by dsimp only [S,n];omega
  have den : h*D+e=p*L*(b+n) := by
    change h*(S+c)+e=p*L*(b+n)
    rw [mass,←width,Nat.mul_add,Nat.add_mul]
    omega
  have count := FriedlandNeighborWidths.count p h d b hp hh hd bpos
  change a*b*c ⌈/⌉ (S+c) = if d*b*e<k*D then Z else Z-1 at count
  have same : d*b*e<k*D ↔ e<p*k := by
    apply_mod_cast sign_rule (b:=(b:ℤ)) (n:=(n:ℤ)) (h:=(h:ℤ)) (d:=(d:ℤ))
      (L:=(L:ℤ)) (p:=(p:ℤ)) (k:=(k:ℤ)) (D:=(D:ℤ)) (e:=(e:ℤ))
      (by exact_mod_cast bpos) (by exact_mod_cast hpos) (by exact_mod_cast hp)
      (by exact_mod_cast kpos) (by exact_mod_cast kbound) ⟨Int.natCast_nonneg _,by exact_mod_cast bound⟩
      (by exact_mod_cast height) (by exact_mod_cast period.symm) (by exact_mod_cast den) (by exact_mod_cast late)
  simpa only [same] using count

end FriedlandStableResidues

#print axioms FriedlandStableResidues.eventual_count
