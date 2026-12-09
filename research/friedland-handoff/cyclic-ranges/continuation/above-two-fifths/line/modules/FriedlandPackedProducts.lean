import FriedlandFixtureBlocks
import FriedlandPackedRows
import Batteries.Tactic.OpenPrivate

/-! Evaluate the parity of all common product rows at once by packing them
into adjacent power-of-two bit lanes. Each local basis vector is broadcast
to every row without a carry. -/

namespace FriedlandPacketProducts

open FriedlandPackedRows FriedlandPacketChart FriedlandSectorReflected
open private digit_next from FriedlandPackedRows

private theorem digit_repeat {s row : ℕ} (hs : 0<s) (small : row<2^s)
    (n : ℕ) (i : Fin n) : digit s i.val (geom s n * row)=row := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have split : geom s (n+1)*row=2^s*(geom s n*row)+row := by rw [geom_succ hs];ring
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,digit,Nat.mul_zero,Nat.shiftRight_zero,split,
        Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]
    · have strip : (geom s (n+1)*row)/(2^s)=geom s n*row := by
        rw [split,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt small,Nat.add_zero]
      rw [Fin.val_succ,digit_next,strip];exact ih k

private theorem digit_and (s i x y : ℕ) :
    digit s i (x &&& y)=digit s i x &&& digit s i y := by
  unfold digit
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

open private digit_xor from FriedlandPackedRows

private theorem lane_bit {s : ℕ} (i x j : ℕ) (inside : j<s) :
    (digit s i x).testBit j=x.testBit (s*i+j) := by
  simp [digit,Nat.testBit_mod_two_pow,inside,Nat.testBit_shiftRight,Nat.add_comm]

private theorem fold_match (depth x y : ℕ) (left right : ℕ)
    (bits : ∀ k, k<2^depth → x.testBit (left+k)=y.testBit (right+k)) :
    (fold depth x).testBit left=(fold depth y).testBit right := by
  induction depth generalizing left right with
  | zero => simpa only [fold,Nat.add_zero] using bits 0 (by decide)
  | succ n ih =>
    simp only [fold,Nat.testBit_xor,Nat.testBit_shiftRight]
    apply congrArg₂ Bool.xor
    · exact ih left right (fun k h => bits k (by rw [pow_succ];omega))
    · apply ih
      intro k hk
      have m := bits (2^n+k) (by rw [pow_succ];omega)
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using m

private theorem lane_dot {depth n r P : ℕ} (index : Fin n)
    (row : digit (2^depth) index.val P=r)
    (ok : fold depth P &&& geom (2^depth) n=0) :
    (fold depth r).testBit 0=false := by
  let s := 2^depth
  have power : 0<s := Nat.two_pow_pos _
  have top : 1<2^s := by
    have h:=Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s by omega)
    simpa only [Nat.pow_one] using (show 1 < 2^1 from by decide).trans_le h
  have unit : digit s index.val (geom s n)=1 := by
    simpa only [Nat.mul_one] using digit_repeat power top n index
  have one : (geom s n).testBit (s*index.val)=true := by
    have q:=congrArg (fun v : ℕ => v.testBit 0) unit
    simpa only [lane_bit index.val (geom s n) 0 power,Nat.add_zero,
      show (1:ℕ).testBit 0=true by decide] using q
  have zero := congrArg (fun v : ℕ => v.testBit (s*index.val)) ok
  change (fold depth P &&& geom s n).testBit (s*index.val) = (0:ℕ).testBit (s*index.val) at zero
  have atZero : (fold depth P).testBit (s*index.val)=false := by
    simpa only [Nat.testBit_and,one,Bool.and_true,Nat.zero_testBit] using zero
  have eq := fold_match depth P r (s*index.val) 0 (by
    intro j hj
    have q := congrArg (fun v : ℕ => v.testBit j) row
    simpa only [Nat.zero_add,lane_bit index.val P j hj] using q)
  exact eq.symm.trans atZero

/-- One lane per sampled product. The two packed tables contain the physical
eta coordinate words, and their products with the expanded left factors. -/
def rows (A : Data) (depth eta etaXi t : ℕ) :=
  etaXi ^^^ (eta &&& (geom (2^depth) A.S * (A.tagExpanded t % 2^A.b)))

def parallel (A : Data) (depth eta etaXi t l : ℕ) : Bool :=
  let rep := geom (2^depth) A.S
  let P := rows A depth eta etaXi t &&& (rep*(A.basis (A.position t l)%2^A.b))
  fold depth P &&& rep == 0

def tail (A : Data) (depth t l : ℕ) : Bool :=
  allBelow (A.numEq t-A.S) (fun k =>
    dotOk A.b depth (A.localRow t (A.S+k)) (A.basis (A.position t l)))

private theorem all_of_rows (n : ℕ) (p : ℕ → Bool)
    (ok : ∀ i : Fin n, p i.val=true) : allBelow n p=true :=
  List.all_eq_true.mpr fun k h => ok ⟨k,List.mem_range.mp h⟩

private theorem get_row {n : ℕ} {p : ℕ → Bool}
    (ok : allBelow n p=true) (i : Fin n) : p i.val=true :=
  (List.all_eq_true.mp ok) i.val (List.mem_range.mpr i.isLt)

/-- Each packed test certifies all S common product constraints on one basis
vector; at most nine final rows come from its ordinary tangent arm. -/
theorem local_dots (A : Data) (depth eta etaXi : ℕ) (fits : A.b≤2^depth)
    (words : ∀ i : Fin A.S, digit (2^depth) i.val eta=A.eta i.val%2^A.b ∧
      digit (2^depth) i.val etaXi=(A.eta i.val &&& A.sampleExpanded i.val)%2^A.b)
    (tested : ∀ t : Fin (A.o+A.e), ∀ l : Fin (A.dimension t.val),
       parallel A depth eta etaXi t.val l.val=true ∧ tail A depth t.val l.val=true) :
    ∀ t : Fin (A.o+A.e), localDots A depth t.val=true := by
  intro t
  apply all_of_rows
  intro l
  apply all_of_rows
  intro i
  obtain ⟨pass, rest⟩ := tested t l
  by_cases prod : i.val<A.S
  · let pick : Fin A.S := ⟨i.val,prod⟩
    let L:=2^depth
    let rep:=geom L A.S
    let data:=A.basis (A.position t.val l.val)
    let P:=rows A depth eta etaXi t.val &&& (rep*(data % 2^A.b))
    have positive : 0<L := Nat.two_pow_pos _
    have bound (w : ℕ) : w%2^A.b < 2^L :=
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) fits)
    have actual : digit L i.val P=(A.localRow t.val i.val &&& data)%2^A.b := by
      have x := (words pick).1
      have y := (words pick).2
      change digit L i.val eta = _ at x
      change digit L i.val etaXi = _ at y
      change digit L i.val ((etaXi ^^^ (eta &&& (rep*(A.tagExpanded t.val % 2^A.b)))) &&&
        (rep*(data % 2^A.b)))=_
      rw [digit_and,digit_xor,digit_and,
        show digit L i.val (rep*(data%2^A.b))=data%2^A.b from digit_repeat positive (bound _) _ pick,
        show digit L i.val (rep*(A.tagExpanded t.val%2^A.b))=A.tagExpanded t.val%2^A.b from
          digit_repeat positive (bound _) _ pick,x,y,Data.localRow,if_pos prod]
      simp only [Nat.and_mod_two_pow,Nat.xor_mod_two_pow,Nat.and_xor_distrib_left]
      rfl
    have h := lane_dot pick actual (show fold depth P &&& rep=0 from eq_of_beq pass)
    change (!(fold depth ((A.localRow t.val i.val &&& data)%2^A.b)).testBit 0)=true
    simp only [h,Bool.not_false]
  · have delta : i.val-A.S < A.numEq t.val-A.S := by omega
    have yes := get_row rest (⟨i.val-A.S,delta⟩)
    simpa only [show A.S+(i.val-A.S)=i.val by omega] using yes

end FriedlandPacketProducts

#print axioms FriedlandPacketProducts.local_dots
