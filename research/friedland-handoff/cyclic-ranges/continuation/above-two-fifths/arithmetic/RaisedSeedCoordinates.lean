import RaisedBandArithmetic

/-! A single finite set of packet coordinates works for all 120 affine tails. -/

namespace FriedlandRaised

open FriedlandTwoFifths (third)

abbrev origin (s : ℕ) := if s<75 then 240+s else 120+s
abbrev smallThird (b : ℕ) := 3*(b+8)/5+1
abbrev smallMarks (b : ℕ) := 15*normalHeight b+seedWidth (b%120)-72
abbrev smallRelations (b : ℕ) := smallMarks b-smallThird b

/-- The first critical period appears in the interval 195,...,314 in cyclic order. -/
private theorem origin_spec (s : ℕ) (hs : s<120) :
    195 ≤ origin s ∧ origin s≤314 ∧ origin s%120=s := by
  unfold origin;split <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem initial_partial : ∀ s : Fin 120,
    let b:=origin s.val
    smallThird b+1≤ smallMarks b ∧ smallMarks b-smallThird b≤normalHeight b+9 ∧
      normalHeight b≤4 := by decide

/-- Affine coordinates for a finite gluing test on one residue. A period adds
120 middle coordinates, 1032 third coordinates, 1075 total points, five normals,
72 partial third coordinates, and 75 partial marks. -/
theorem seed_data (s n : ℕ) (range : s<120) :
    let b₀:=origin s
    let b:=b₀+120*n
    predicted b 1=1075*n+predicted b₀ 1 ∧ third b+1=1032*n+(third b₀+1) ∧
      normalHeight b=5*n+normalHeight b₀ ∧
      smallThird b=72*n+smallThird b₀ ∧ smallMarks b=75*n+smallMarks b₀ ∧
      smallRelations b=3*n+smallRelations b₀ := by
  intro b₀ b
  obtain ⟨c₀,_,old⟩ := origin_spec s range
  change 195≤b₀ at c₀
  change b₀%120=s at old
  have val : b=b₀+120*n := rfl
  have crit : 195≤b := by omega
  have same : b%120=s := by omega
  have k₀ := coordinates b₀ c₀
  have k := coordinates b crit
  dsimp only at k k₀
  rw [old] at k₀
  rw [same] at k
  have height : normalHeight b=5*n+normalHeight b₀ := by omega
  have price : predicted b 1=1075*n+predicted b₀ 1 := by omega
  have thirdEq : third b+1=1032*n+(third b₀+1) := by dsimp only [third];omega
  have j : smallThird b=72*n+smallThird b₀ := by dsimp only [smallThird];omega
  have m : smallMarks b=75*n+smallMarks b₀ := by
    unfold smallMarks
    rw [same,old,height]
    omega
  have base := initial_partial ⟨s,range⟩
  change smallThird b₀+1≤ smallMarks b₀ ∧ _ at base
  exact ⟨price,thirdEq,height,j,m,by dsimp only [smallRelations];omega⟩

theorem from_seed (b : ℕ) (critical : 195≤b) :
    ∃ n, b=origin (b%120)+120*n := by
  let s:=b%120
  have qr:=Nat.div_add_mod b 120
  change 120*(b/120)+s=b at qr
  have hs : s<120 := Nat.mod_lt _ (by decide)
  by_cases small : s<75
  · refine ⟨b/120-2,?_⟩
    change b=origin s+120*(b/120-2)
    rw [origin,if_pos small];omega
  · refine ⟨b/120-1,?_⟩
    change b=origin s+120*(b/120-1)
    rw [origin,if_neg small];omega

/-- The full packets all have S=b+8 third coordinates and S+H marks. These
are the precise remaining width, mark count, and fractional-packet budget. -/
theorem partial_data (b : ℕ) (critical : 195≤b) :
    let h:=normalHeight b
    let S:=b+8
    let D:=S+h
    let J:=smallThird b
    let M:=smallMarks b
    let u:=smallRelations b
    third b+1=8*S+J ∧ predicted b 1=8*D+M ∧ u+J=M ∧ 0<u ∧ h*M≤u*D := by
  intro h S D J M u
  have coord := coordinates b critical
  dsimp only at coord
  obtain ⟨klo,khi,width,_,price,_⟩ := coord
  let s:=b%120
  obtain ⟨n,build⟩ := from_seed b critical
  have size : s<120 := Nat.mod_lt _ (by decide)
  have seed := seed_data s n size
  dsimp only at seed
  change b=origin s+120*n at build
  rw [←build] at seed
  have base := initial_partial ⟨s,size⟩
  dsimp only at base
  have active : J<M := by change smallThird b< smallMarks b;omega
  have useU : u+J=M := Nat.sub_add_cancel active.le
  have pos : 0<u := by omega
  have full : third b+1=8*S+J := by dsimp only [S,J,smallThird,third];omega
  have z : predicted b 1=8*D+M := by
    dsimp only [D,S,h,M,smallMarks];omega
  have dim : predicted b 1 + D = 10*b := by dsimp only [D,S,h];omega
  have cnt := (ceilDiv_le_iff_le_mul (show 0<10+b+(third b+1)-2 by omega)).mp
    (show 10*b*(third b+1) ⌈/⌉ (10+b+(third b+1)-2) ≤ predicted b 1 from le_rfl)
  rw [show 10+b+(third b+1)-2=S+(third b+1) by dsimp only [S];omega] at cnt
  have slots : predicted b 1= (third b+1) + (8*h+u) := by
    rw [full,z,←useU]
    dsimp only [D];ring
  have Ddef : D=S+h := rfl
  have germ := congrArg (·*(third b+1)) dim
  have sum := congrArg (·*D) slots
  have sep := congrArg (predicted b 1 * ·) Ddef
  have bound : h*predicted b 1≤(8*h+u)*D := by nlinarith only [cnt,germ,sum,sep]
  have rate:=congrArg (h*·) z
  exact ⟨full,z,useU,pos,by nlinarith only [bound,rate]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem tail_prefix : ∀ j : Fin 72,
    smallRelations (723+j.val)≤normalHeight (723+j.val) := by decide

/-- From b=723 on, the number of groups in the fractional packet also fits
the normal dimension. At b=722 it still exceeds that dimension. -/
theorem partial_tail (b : ℕ) (bound : 723≤b) : smallRelations b≤normalHeight b := by
  by_cases pre : b<795
  · simpa only [show 723+(b-723)=b by omega] using tail_prefix ⟨b-723,by omega⟩
  obtain ⟨n,build⟩ := from_seed b (by omega)
  let s:=b%120
  change b=origin s+120*n at build
  have size : s<120 := Nat.mod_lt _ (by decide)
  have top := (origin_spec s size).2.1
  have scale : 5≤n := by omega
  have seed:=seed_data s n size
  dsimp only at seed
  rw [←build] at seed
  have base:=initial_partial ⟨s,size⟩
  dsimp only at base
  have bound₀ : smallRelations (origin s) ≤ normalHeight (origin s)+9 := base.2.1
  omega

theorem last_bad_group_count : normalHeight 722 < smallRelations 722 := by decide

end FriedlandRaised

#print axioms FriedlandRaised.seed_data
#print axioms FriedlandRaised.from_seed
#print axioms FriedlandRaised.partial_data
#print axioms FriedlandRaised.partial_tail
#print axioms FriedlandRaised.last_bad_group_count
