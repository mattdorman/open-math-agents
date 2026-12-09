import FriedlandBinaryRows

/-! Exact logarithmic parity of the 240 binary coordinates of a matrix row. -/

namespace FriedlandMixedReadbacks

open FriedlandBinaryRows

def foldWord : ℕ → ℕ → ℕ
  | 0,w => w
  | n+1,w => let short := foldWord n w; short ^^^ (short >>> (2^n))

private theorem xorRead (w v j : ℕ) :
    bit (w ^^^ v) j=bit w j+bit v j := by
  simp only [bit,Nat.testBit_xor]
  cases w.testBit j <;> cases v.testBit j <;> decide

private theorem andRead (w v j : ℕ) :
    bit (w &&& v) j=bit w j*bit v j := by
  simp only [bit,Nat.testBit_and]
  cases w.testBit j <;> cases v.testBit j <;> decide

private theorem shRead (w s j : ℕ) : bit (w >>> s) j=bit w (j+s) := by
  simp only [bit,Nat.testBit_shiftRight,Nat.add_comm s j]

private theorem foldRead (w n j : ℕ) :
    bit (foldWord n w) j=∑ i ∈ Finset.range (2^n),bit w (j+i) := by
  induction n generalizing j with
  | zero => simp [foldWord]
  | succ n ih =>
    rw [foldWord,xorRead,shRead,ih,ih,pow_succ,Nat.mul_two,Finset.sum_range_add]
    simp only [Nat.add_assoc]

def dotOk (w v : ℕ) : Bool :=
  !(foldWord 8 ((w &&& v) % 2^240)).testBit 0

theorem dot_sound {w v : ℕ} (ok : dotOk w v=true) :
    (∑ j : Fin 240,bit w j.val*bit v j.val)=0 := by
  let word := (w &&& v)%2^240
  have val := foldRead word 8 0
  have zero : bit (foldWord 8 word) 0=0 := by
    change (!(foldWord 8 word).testBit 0)=true at ok
    unfold bit
    cases h : (foldWord 8 word).testBit 0 <;> simp_all
  have sumZero : (∑ i ∈ Finset.range (240+16),bit word i)=0 := by
    rw [show (2:ℕ)^8=240+16 by decide] at val
    simpa only [Nat.zero_add] using val.symm.trans zero
  rw [Finset.sum_range_add] at sumZero
  have remainder : (∑ i ∈ Finset.range 16,bit word (240+i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have far : ¬240+i<240 := by omega
    have mask : word.testBit (240+i)=false := by
      change ((w &&& v)%2^240).testBit (240+i)=false
      rw [Nat.testBit_mod_two_pow]
      simp [far]
    simp only [bit,mask,Bool.false_eq_true,if_false]
  rw [remainder,add_zero] at sumZero
  rw [Fin.sum_univ_eq_sum_range (fun j => bit w j*bit v j)]
  apply Eq.trans _ sumZero
  apply Finset.sum_congr rfl
  intro i hi
  have within := Finset.mem_range.mp hi
  have mask : word.testBit i=(w &&& v).testBit i := by
    change ((w &&& v)%2^240).testBit i=(w &&& v).testBit i
    rw [Nat.testBit_mod_two_pow]
    simp [within]
  rw [←andRead]
  simp only [bit,mask]

end FriedlandMixedReadbacks

#print axioms FriedlandMixedReadbacks.dot_sound
