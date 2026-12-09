import FriedlandSectorReflected

/-! Reuse a common physical star for arbitrary prefixes of its ordinary and beta marks.
Only relation weights change between fixtures after restricting the column bits. -/

namespace FriedlandPacketPrefix

open FriedlandBinaryRows FriedlandPacketChart

/-- Retain the first ordinary basis vectors and the first beta basis vectors. -/
def restrictWord (ordinary physical beta v : ℕ) : ℕ :=
  v % 2^ordinary ||| (((v >>> physical) % 2^beta) <<< ordinary)

def pick (a : Data) (o i : ℕ) : ℕ :=
  if i<o*a.hO then i else a.o*a.hO+(i-o*a.hO)

def take (a : Data) (o e w : ℕ) (ho : o≤a.o) (weights tagWeight : ℕ → ℕ) : Data :=
  { a with o := o, e := e, w := w, sample := (Fin.castLEEmb ho).trans a.sample,
           freePos := fun i => a.freePos (pick a o i), basis := fun i => a.basis (pick a o i),
           column := fun j => restrictWord (o*a.hO) (a.o*a.hO) (e*a.hE) (a.column j),
           charMask := fun k => restrictWord (o*a.hO) (a.o*a.hO) (e*a.hE) (a.charMask k),
           weights := weights, tagWeight := tagWeight }

theorem restricted_bit (a : Data) (o e i v : ℕ) (hi : i<o*a.hO+e*a.hE) :
    bit (restrictWord (o*a.hO) (a.o*a.hO) (e*a.hE) v) i = bit v (pick a o i) := by
  unfold bit restrictWord pick
  by_cases side : i<o*a.hO
  · simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,side,not_le.mpr side]
  · have lower : o*a.hO ≤ i := by omega
    have upper : i-o*a.hO<e*a.hE := by omega
    simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      side,lower,upper]

private theorem range_product {t n l h : ℕ} (small : t<n) (slot : l<h) : h*t+l < n*h := by
  have bound := Nat.mul_le_mul_left h (show t+1 ≤ n by omega)
  rw [Nat.mul_succ,Nat.mul_comm h n] at bound
  omega

theorem position_lt (a : Data) (t : Fin (a.o+a.e)) (l : Fin (a.dimension t.val)) :
    a.position t.val l.val < a.cols := by
  by_cases isOrd : t.val<a.o
  · have small : l.val<a.hO := by simpa [Data.dimension,isOrd] using l.isLt
    have lt:=range_product isOrd small
    simp only [Data.position,isOrd,if_true,Data.cols]
    omega
  · have small : l.val<a.hE := by simpa [Data.dimension,isOrd] using l.isLt
    have extra : t.val-a.o<a.e := by have z:=t.isLt;omega
    have lt:=range_product extra small
    simp only [Data.position,if_neg isOrd,Data.cols]
    omega

private def oldTag (a : Data) (o t : ℕ) : ℕ := if t<o then t else a.o+(t-o)

private theorem tag_range {a : Data} {o e t : ℕ} (ho : o≤a.o) (he : e≤a.e) (ht : t<o+e) :
    oldTag a o t < a.o+a.e := by
  unfold oldTag
  split <;> omega

private theorem pick_range {a : Data} {o e i : ℕ} (ho : o≤a.o) (he : e≤a.e)
    (hi : i<o*a.hO+e*a.hE) : pick a o i<a.cols := by
  have one:=Nat.mul_le_mul_right a.hO ho
  have two:=Nat.mul_le_mul_right a.hE he
  unfold pick Data.cols
  split <;> omega

section
variable (a : Data) (o e w : ℕ) (ho : o≤a.o) (weights tagWeight : ℕ → ℕ)
local notation "B" => take a o e w ho weights tagWeight

private theorem raw_eq (t : ℕ) : (B).rawIndex t = a.rawIndex (oldTag a o t) := by
  by_cases side : t<o
  · have small : t<a.o := side.trans_le ho
    simp [Data.rawIndex,take,oldTag,side,small,Fin.castLEEmb]
    rfl
  · have large : ¬a.o+(t-o)<a.o := by omega
    simp [Data.rawIndex,take,oldTag,side,large]

private theorem tag_geometry (t : ℕ) :
    (B).dimension t=a.dimension (oldTag a o t) ∧ (B).numEq t=a.numEq (oldTag a o t) ∧
    (B).tagXi t=a.tagXi (oldTag a o t) ∧ (B).tagExpanded t=a.tagExpanded (oldTag a o t) := by
  have raw:=raw_eq a o e w ho weights tagWeight t
  unfold Data.dimension Data.numEq Data.tagXi Data.tagExpanded
  by_cases side : t<o
  · have small : t<a.o := side.trans_le ho
    simp only [show (B).o=o from rfl,oldTag,side,if_true,small] at raw ⊢
    simp only [raw];exact ⟨rfl,rfl,rfl,rfl⟩
  · have large : ¬a.o+(t-o)<a.o := by omega
    simp only [show (B).o=o from rfl,oldTag,if_neg side,if_neg large,Nat.add_sub_cancel_left]
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem pick_position (t l : ℕ) (slot : l<(B).dimension t) :
    pick a o ((B).position t l)=a.position (oldTag a o t) l := by
  by_cases side : t<o
  · have small : t<a.o:=side.trans_le ho
    have localSize : l<a.hO := by simpa [Data.dimension,take,side] using slot
    have lt:=range_product side localSize
    simp [Data.position,take,oldTag,pick,side,small,lt]
  · have big : ¬a.o+(t-o)<a.o := by omega
    simp [Data.position,take,oldTag,pick,side,big,Nat.add_assoc]

private theorem row_agrees (t i : ℕ) (hi : i<(B).numEq t) :
    (B).localRow t i = a.localRow (oldTag a o t) i := by
  obtain ⟨_,eqs,_,expanded⟩ := tag_geometry a o e w ho weights tagWeight t
  have raw:=raw_eq a o e w ho weights tagWeight t
  have oldEq : i<a.numEq (oldTag a o t) := eqs ▸ hi
  by_cases product : i<a.S
  · simp only [Data.localRow,show (B).S=a.S from rfl,product,if_true,expanded]
    rfl
  · simp only [Data.localRow,show (B).S=a.S from rfl,if_neg product,hi,if_true,oldEq,raw]
    rfl

/-- Physical frame readbacks are inherited by both prefixes. The only
new inputs are the per-fixture packed binary relation weights. -/
theorem of_master (he : e≤a.e) (full : Readbacks a)
    (wt : ∀ t : Fin (o+e), FriedlandSectorReflected.tagWeights B t.val=true) : Readbacks B := by
  let T (t : Fin (o+e)) : Fin (a.o+a.e) := ⟨oldTag a o t.val,tag_range ho he t.isLt⟩
  have dim (t : Fin (o+e)) : (B).dimension t.val=a.dimension (T t).val :=
    (tag_geometry a o e w ho weights tagWeight t.val).1
  let L (t : Fin (o+e)) (l : Fin ((B).dimension t.val)) : Fin (a.dimension (T t).val) :=
    ⟨l.val,(dim t) ▸ l.isLt⟩
  have pos (t : Fin (o+e)) (l : Fin ((B).dimension t.val)) :
      pick a o ((B).position t.val l.val)=a.position (T t).val (L t l).val :=
    pick_position a o e w ho weights tagWeight _ _ l.isLt
  constructor
  · exact full.sampleBits
  · intro x j; exact full.extraBits ⟨x.val,x.isLt.trans_le he⟩ j
  · exact full.groupBits
  · intro t l
    change a.freePos (pick a o ((B).position t.val l.val))<a.b
    rw [pos t l]
    exact full.freeBound (T t) (L t l)
  · intro t l v
    change bit (a.basis (pick a o ((B).position t.val l.val))) (a.freePos (pick a o ((B).position t.val v.val)))=_
    rw [pos t l,pos t v]
    simpa only [Fin.ext_iff] using full.basisFree (T t) (L t l) (L t v)
  · intro t i l
    change (∑ j : Fin a.b,bit ((B).localRow t.val i.val) j.val*bit (a.basis (pick a o ((B).position t.val l.val))) j.val)=0
    have nEq : (B).numEq t.val=a.numEq (T t).val := (tag_geometry a o e w ho weights tagWeight t.val).2.1
    rw [row_agrees a o e w ho weights tagWeight t.val i.val i.isLt,pos t l]
    exact full.basisKills (T t) ⟨i.val,nEq ▸ i.isLt⟩ (L t l)
  · intro j i
    change bit (restrictWord (o*a.hO) (a.o*a.hO) (e*a.hE) (a.column j.val)) i.val=bit (a.basis (pick a o i.val)) j.val
    rw [restricted_bit a o e i.val _ i.isLt]
    exact full.columnBits j ⟨_,pick_range ho he i.isLt⟩
  · intro t l key
    have row := (List.all_eq_true.mp (wt t)) l.val (List.mem_range.mpr l.isLt)
    have test := (List.all_eq_true.mp row) key.val (List.mem_range.mpr key.isLt)
    change bit (weights key.val) ((B).position t.val l.val)=bit (tagWeight t.val) key.val
    exact congrArg (fun v : Bool => if v then (1:ZMod 2) else 0) (eq_of_beq test)
  · intro t l k
    change bit (restrictWord (o*a.hO) (a.o*a.hO) (e*a.hE) (a.charMask k.val)) ((B).position t.val l.val)=_
    rw [restricted_bit a o e _ _ (position_lt B t l),pos t l]
    have tx : (B).tagXi t.val=a.tagXi (T t).val := (tag_geometry a o e w ho weights tagWeight t.val).2.2.1
    rw [tx]
    exact full.charBits (T t) (L t l) k
  · exact full.commonBound

end
end FriedlandPacketPrefix

#print axioms FriedlandPacketPrefix.of_master
