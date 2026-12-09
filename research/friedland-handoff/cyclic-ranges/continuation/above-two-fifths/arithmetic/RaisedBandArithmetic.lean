import RaisedRayArithmetic

/-! A variable-displacement rank-budget test above the rounded 2/5 line. -/

namespace FriedlandRaised

open FriedlandTwoFifths (price third)

abbrev tangent (b : ℕ) := b+8+third b
abbrev slack (b : ℕ) := price b*tangent b-10*b*third b
abbrev codim (b : ℕ) := 10*b-price b

private theorem old_facts (b : ℕ) :
    0 < tangent b ∧ 10*b*third b ≤ price b*tangent b ∧ price b ≤ 10*b := by
  have den : 0 < tangent b := by dsimp only [tangent];omega
  have old : price b=10*b*third b ⌈/⌉ tangent b := by
    unfold price tangent
    rw [show 10+b+third b-2=b+8+third b by omega]
  have upper := (ceilDiv_le_iff_le_mul den).1 (show 10*b*third b ⌈/⌉ tangent b ≤ price b from old.ge)
  rw [Nat.mul_comm (tangent b)] at upper
  have sides : third b ≤ tangent b := by dsimp only [tangent];omega
  have cap := Nat.mul_le_mul_left (10*b) sides
  refine ⟨den,upper,?_⟩
  rwa [old,ceilDiv_le_iff_le_mul den,Nat.mul_comm (tangent b) (10*b)]

/-- Any number of extra rank-one summands adds precisely k copies of the enlarged
tangent dimension to the original rank budget. -/
theorem extra_budget (b d k : ℕ) :
    predicted b d ≤ price b+k ↔ codim b*d ≤ slack b+k*(tangent b+d) := by
  obtain ⟨Dpos,low,room⟩ := old_facts b
  have credit := Nat.sub_add_cancel low
  change slack b+10*b*third b=price b*tangent b at credit
  have side := congrArg (·*d) (Nat.sub_add_cancel room)
  change (codim b+price b)*d=10*b*d at side
  have account : 10*b*(third b+d)+slack b=price b*(tangent b+d)+codim b*d := by
    nlinarith only [side,credit]
  have axes : 10+b+(third b+d)-2=tangent b+d := by dsimp only [tangent];omega
  unfold predicted
  rw [axes,ceilDiv_le_iff_le_mul (by omega : 0 < tangent b+d),Nat.mul_add (tangent b+d) (price b) k,
    Nat.mul_comm (tangent b+d) (price b),Nat.mul_comm (tangent b+d) k]
  omega

theorem monotone_from_line (b d : ℕ) : price b ≤ predicted b d := by
  obtain ⟨den,_,room⟩ := old_facts b
  by_contra! small
  have rpos : 0 < price b := by omega
  have axes : 10+b+(third b+d)-2=tangent b+d := by dsimp only [tangent];omega
  have lower : tangent b*(price b-1) < 10*b*third b := by
    by_contra! h
    have c := (ceilDiv_le_iff_le_mul den).2 h
    have old : price b=10*b*third b ⌈/⌉ tangent b := by
      unfold price tangent;rw [show 10+b+third b-2=b+8+third b by omega]
    omega
  have low1 : predicted b d ≤ price b-1 := by omega
  unfold predicted at low1
  rw [axes,ceilDiv_le_iff_le_mul (by omega : 0 < tangent b+d),Nat.add_mul] at low1
  have dx := Nat.mul_le_mul_left d (show price b-1 ≤ 10*b by omega)
  rw [Nat.mul_comm d (10*b)] at dx
  rw [Nat.mul_add] at low1
  omega

/-- Exact rank-band endpoint test for arbitrary nonnegative displacement.
The rank count is unchanged iff the slice cost fits in the old unused volume. -/
theorem same_band (b d : ℕ) : predicted b d=price b ↔ codim b*d ≤ slack b := by
  have cond:=extra_budget b d 0
  simp only [Nat.add_zero,Nat.zero_mul] at cond
  have mono:=monotone_from_line b d
  omega

/-- A closed prediction at any displacement, including arbitrarily many extra slices. -/
theorem all_shifts (b d : ℕ) :
    predicted b d=price b + ((codim b*d-slack b) ⌈/⌉ (tangent b+d)) := by
  obtain ⟨den,_,_⟩ := old_facts b
  have pos : 0 < tangent b+d := by omega
  let loss:=codim b*d-slack b
  let extra:=loss ⌈/⌉ (tangent b+d)
  have sufficient := (ceilDiv_le_iff_le_mul pos).1 (show loss ⌈/⌉ (tangent b+d) ≤ extra from le_rfl)
  rw [Nat.mul_comm (tangent b+d) extra] at sufficient
  have high := (extra_budget b d extra).2 (by dsimp only [loss] at sufficient;omega)
  have mono:=monotone_from_line b d
  let gained:=predicted b d-price b
  have add : predicted b d=price b+gained := by dsimp only [gained];omega
  have least := (extra_budget b d gained).1 add.le
  have shrink : extra ≤ gained := (ceilDiv_le_iff_le_mul pos).2 (by
    rw [Nat.mul_comm (tangent b+d) gained]
    dsimp only [loss]
    omega)
  change predicted b d=price b+extra
  omega

/-- A residue-only linear comparison in the middle width. It evaluates any
positive shift without multiplying the lifted third and middle dimensions. -/
theorem linear_threshold (b d k : ℕ) (positive : 1 ≤ d) :
    let g:=5*d-(43*(b+8))%5
    let x:=b%24+24*k
    predicted b d ≤ baseline b+k ↔ (25*g-48*x)*b ≤ (384+g)*x := by
  intro g x
  let S:=b+8
  let c:=third b+d
  let L:=S+c
  let v:=baseline b
  have total : 10+b+(third b+d)-2=L := by dsimp only [L,c,S];omega
  have gdef : 5*c=43*S+g := by
    have div:=Nat.div_add_mod (43*S) 5
    have rlt:=Nat.mod_lt (43*S) (by decide : 0 < 5)
    dsimp only [c,g,third,S] at *
    rw [Nat.mul_add];omega
  have pdef : 24*v=215*b+b%24 := by
    have div:=Nat.div_add_mod b 24
    have db:=Nat.div_le_self b 24
    have decomp:=congrArg (24*·) (Nat.sub_add_cancel (show b/24 ≤ 9*b by omega))
    rw [Nat.mul_add] at decomp
    dsimp only [v,baseline]
    omega
  have vdef : 24*(v+k)=215*b+x := by rw [Nat.mul_add,pdef];dsimp only [x];omega
  have ldef : 5*L=48*S+g := by dsimp only [L];rw [Nat.mul_add,gdef];ring
  have id : 120*(L*(v+k))+25*g*b=120*(10*b*c)+x*(48*S+g) := calc
    _ = (24*(v+k))*(5*L)+25*g*b := by ring
    _ = (215*b+x)*(48*S+g)+25*g*b := by rw [vdef,ldef]
    _ = 240*b*(43*S+g)+x*(48*S+g) := by ring
    _ = _ := by rw [←gdef];ring
  have split : x*(48*S+g)=(48*x)*b+(384+g)*x := by dsimp only [S];ring
  have linear : 25*g*b ≤ x*(48*S+g) ↔ (25*g-48*x)*b ≤ (384+g)*x := by
    rw [split,Nat.sub_mul];omega
  unfold predicted
  rw [total,ceilDiv_le_iff_le_mul (show 0 < L by dsimp only [L,S];omega)]
  change 10*b*c ≤ L*(v+k) ↔ _
  rw [←linear];omega

end FriedlandRaised

#print axioms FriedlandRaised.extra_budget
#print axioms FriedlandRaised.same_band
#print axioms FriedlandRaised.all_shifts
#print axioms FriedlandRaised.linear_threshold
