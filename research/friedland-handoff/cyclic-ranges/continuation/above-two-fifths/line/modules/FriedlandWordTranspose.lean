import FriedlandSectorReflected

/-! Checked transposition of packed bit matrices by multiplying a short column
word into separated lanes. Each multiplication supplies one entire column chunk. -/

namespace FriedlandWordTranspose

open FriedlandPacketChart FriedlandSectorReflected

/-- A one in each of n base-2^s digits. -/
def ones (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^s*ones s n+1

private theorem repeated (s n x i j : ℕ) (room : x < 2^s) (lane : i < n) (offset : j< s) :
    (x*ones s n).testBit (s*i+j)=x.testBit j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have product : x*ones s (n+1)=2^s*(x*ones s n)+x := by rw [ones];ring
    rw [product,Nat.testBit_two_pow_mul_add _ room]
    cases i with
    | zero => simp only [Nat.mul_zero,Nat.zero_add,if_pos offset]
    | succ i =>
      have notLow : ¬s*(i+1)+j< s := by rw [Nat.mul_add,Nat.mul_one];omega
      have shifted : s*(i+1)+j-s=s*i+j := by rw [Nat.mul_add,Nat.mul_one];omega
      rw [if_neg notLow,shifted]
      exact ih i (by omega)

def slice (word start width : ℕ) : ℕ := (word >>> start)%2^width

private theorem slice_bit {word start width j : ℕ} (within : j < width) :
    (slice word start width).testBit j=word.testBit (start+j) := by
  simp [slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,within]

/-- Read one original row from the corresponding packed block. -/
def rowCheck (a : Data) (words : ℕ → ℕ) (m s i : ℕ) : Bool :=
  slice (words (i/m)) ((s+1)*(i%m)) (s+1) == a.basis i

/-- Compare m bits together by reading them from equally spaced positions. -/
def colCheck (a : Data) (words : ℕ → ℕ) (m mult mask j t : ℕ) : Bool :=
  ((words t >>> j) &&& mask) == ((slice (a.column j) (m*t) m * mult) &&& mask)

/-- Low padding and a partially used last block are permitted. -/
theorem columns (a : Data) (words : ℕ → ℕ) (m s blocks mult mask : ℕ)
    (pos : 0 < m) (room : m≤ s) (width : a.b≤ s+1) (length : a.cols ≤ m*blocks)
    (multiplier : mult=ones s m)
    (positions : ∀ k : Fin m, mask.testBit ((s+1)*k.val)=true)
    (rows : ∀ i : Fin a.cols, rowCheck a words m s i.val=true)
    (checks : ∀ j : Fin a.b, ∀ t : Fin blocks, colCheck a words m mult mask j.val t.val=true) :
    ∀ j : Fin a.b, FriedlandSectorReflected.column a j.val=true := by
  intro j
  apply List.all_eq_true.mpr
  intro i mem
  have ibound := List.mem_range.mp mem
  let t:=i/m
  let k:=i%m
  have kr : k < m := Nat.mod_lt i pos
  have tb : t < blocks := (Nat.div_lt_iff_lt_mul pos).2 (by
    rw [Nat.mul_comm blocks m];exact ibound.trans_le length)
  have jk : j.val< s+1 := j.isLt.trans_le width
  have row := eq_of_beq (rows ⟨i,ibound⟩)
  change slice (words t) ((s+1)*k) (s+1)=a.basis i at row
  have fromRow := congrArg (fun w : ℕ => w.testBit j.val) row
  change (slice (words t) ((s+1)*k) (s+1)).testBit j.val=(a.basis i).testBit j.val at fromRow
  rw [slice_bit jk] at fromRow
  have chk := eq_of_beq (checks j ⟨t,tb⟩)
  let z:=slice (a.column j.val) (m*t) m
  change ((words t >>> j.val) &&& mask)=((z*mult) &&& mask) at chk
  have col := congrArg (fun w : ℕ => w.testBit ((s+1)*k)) chk
  change (((words t >>> j.val) &&& mask).testBit ((s+1)*k))=((z*mult) &&& mask).testBit ((s+1)*k) at col
  have selected : mask.testBit ((s+1)*k)=true := positions ⟨k,kr⟩
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,selected,Bool.and_true] at col
  rw [Nat.add_comm j.val ((s+1)*k),fromRow] at col
  have small : z < 2^s := (Nat.mod_lt _ (Nat.two_pow_pos m)).trans_le (Nat.pow_le_pow_right (by decide) room)
  have rep := repeated s m z k k small kr (kr.trans_le room)
  rw [multiplier,show (s+1)*k=s*k+k by ring,rep] at col
  have back := Nat.div_add_mod i m
  change m*t+k=i at back
  change (a.basis i).testBit j.val=(slice (a.column j.val) (m*t) m).testBit k at col
  rw [slice_bit kr,back] at col
  exact beq_iff_eq.mpr col.symm

end FriedlandWordTranspose

#print axioms FriedlandWordTranspose.columns
