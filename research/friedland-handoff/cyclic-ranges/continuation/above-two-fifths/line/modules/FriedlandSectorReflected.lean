import FriedlandPacketData
import FriedlandBinaryRows

/-! Boolean table tests imply the scalar identities of any dimensioned mixed star.
The parity test uses one XOR shift per binary subdivision of the coordinate range. -/

namespace FriedlandSectorReflected
open FriedlandBinaryRows FriedlandPacketChart
def fold (depth w : ℕ) : ℕ := match depth with
  | 0 => w
  | n+1 => let x:=fold n w; x ^^^ (x >>> (2^n))

private theorem xorBit (w v j : ℕ) : bit (w ^^^ v) j=bit w j+bit v j := by
  simp only [bit,Nat.testBit_xor]
  cases w.testBit j <;> cases v.testBit j <;> decide
private theorem andBit (w v j : ℕ) : bit (w &&& v) j=bit w j*bit v j := by
  simp only [bit,Nat.testBit_and]
  cases w.testBit j <;> cases v.testBit j <;> decide
private theorem shiftBit (w s j : ℕ) : bit (w >>> s) j=bit w (j+s) := by
  simp only [bit,Nat.testBit_shiftRight,Nat.add_comm s j]

private theorem foldSum (depth w j : ℕ) :
    bit (fold depth w) j=∑ i ∈ Finset.range (2^depth),bit w (j+i) := by
  induction depth generalizing j with
  | zero => simp [fold]
  | succ d ih =>
    rw [fold,xorBit,shiftBit,ih,ih,pow_succ,Nat.mul_two,Finset.sum_range_add]
    simp only [Nat.add_assoc]

def dotOk (n depth x y : ℕ) : Bool := !(fold depth ((x &&& y)%2^n)).testBit 0

theorem dot_sound {n depth x y : ℕ} (fits : n ≤ 2^depth) (test : dotOk n depth x y=true) :
    (∑ i : Fin n,bit x i.val*bit y i.val)=0 := by
  let w:=(x &&& y)%2^n
  have eq:=foldSum depth w 0
  have zero : bit (fold depth w) 0=0 := by
    change (!(fold depth w).testBit 0)=true at test
    unfold bit
    cases h : (fold depth w).testBit 0 <;> simp_all
  have cl : (∑ i ∈ Finset.range (n+(2^depth-n)),bit w i)=0 := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le fits] using eq.symm.trans zero
  rw [Finset.sum_range_add] at cl
  have vanish : (∑ i ∈ Finset.range (2^depth-n),bit w (n+i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have m : w.testBit (n+i)=false := by
      change ((x &&& y)%2^n).testBit (n+i)=false
      rw [Nat.testBit_mod_two_pow]
      simp [show ¬ n+i<n by omega]
    simp only [bit,m,Bool.false_eq_true,if_false]
  rw [vanish,add_zero] at cl
  rw [Fin.sum_univ_eq_sum_range (fun i => bit x i*bit y i)]
  apply Eq.trans _ cl
  apply Finset.sum_congr rfl
  intro i hi
  have m : w.testBit i=(x &&& y).testBit i := by
    change ((x &&& y)%2^n).testBit i=_
    rw [Nat.testBit_mod_two_pow];simp [Finset.mem_range.mp hi]
  rw [←andBit];simp only [bit,m]

def allBelow (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p
private theorem get {n : ℕ} {p : ℕ → Bool} (ok : allBelow n p=true) (i : Fin n) : p i.val=true :=
  (List.all_eq_true.mp ok) _ (List.mem_range.mpr i.isLt)
private theorem readBit {w i z j : ℕ} (eq : w.testBit i=z.testBit j) : bit w i=bit z j := by simp only [bit,eq]
private theorem indicator {w i : ℕ} {P : Prop} [Decidable P] (eq : w.testBit i=decide P) :
    bit w i=if P then 1 else 0 := by by_cases h : P <;> simp [bit,eq,h]

def sample (a : Data) (s : ℕ) := allBelow a.b fun j =>
  (a.sampleExpanded s).testBit j == (a.xi s).testBit (j%9)
def extra (a : Data) (e : ℕ) := allBelow a.b fun j =>
  (a.extraExpanded e).testBit j == (a.betaXi e).testBit (j%9)
def group (a : Data) (k : ℕ) := allBelow a.b fun j =>
  (a.groups k).testBit j == decide (k=j%9)
def column (a : Data) (j : ℕ) := allBelow a.cols fun i =>
  (a.column j).testBit i == (a.basis i).testBit j
def bounds (a : Data) (t : ℕ) := allBelow (a.dimension t) fun l => decide (a.freePos (a.position t l)<a.b)
def localPivots (a : Data) (t : ℕ) := allBelow (a.dimension t) fun l =>
  allBelow (a.dimension t) fun v => (a.basis (a.position t l)).testBit (a.freePos (a.position t v)) == decide (l=v)
def localDots (a : Data) (depth t : ℕ) := allBelow (a.dimension t) fun l =>
  allBelow (a.numEq t) fun i => dotOk a.b depth (a.localRow t i) (a.basis (a.position t l))
def tagWeights (a : Data) (t : ℕ) := allBelow (a.dimension t) fun l =>
  allBelow a.w fun w => (a.weights w).testBit (a.position t l) == (a.tagWeight t).testBit w
def chars (a : Data) (t : ℕ) := allBelow (a.dimension t) fun l =>
  allBelow 9 fun k => (a.charMask k).testBit (a.position t l) == (a.tagXi t).testBit k

/-- Each premise is a finite test on words, split into independently checked batches if desired. -/
theorem of_checks (a : Data) (d : ℕ) (fit : a.b ≤ 2^d)
    (samp : ∀ s : Fin a.S,sample a s.val=true)
    (ex : ∀ e : Fin a.e,extra a e.val=true)
    (grp : ∀ k : Fin 9,group a k.val=true)
    (bd : ∀ t : Fin (a.o+a.e),bounds a t.val=true)
    (pv : ∀ t : Fin (a.o+a.e),localPivots a t.val=true)
    (ld : ∀ t : Fin (a.o+a.e),localDots a d t.val=true)
    (col : ∀ j : Fin a.b,column a j.val=true)
    (wt : ∀ t : Fin (a.o+a.e),tagWeights a t.val=true)
    (ch : ∀ t : Fin (a.o+a.e),chars a t.val=true)
    (cm : ∀ i : Fin a.D,a.commonFree i.val<2*a.b) : Readbacks a := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,cm⟩
  · intro s j; exact readBit (eq_of_beq (get (samp s) j))
  · intro e j; exact readBit (eq_of_beq (get (ex e) j))
  · intro k j; exact indicator (eq_of_beq (get (grp k) j))
  · intro t l; exact of_decide_eq_true (get (bd t) l)
  · intro t l v
    have val := indicator (eq_of_beq (get (get (pv t) l) v))
    simpa only [Fin.val_inj] using val
  · intro t i l; exact dot_sound fit (get (get (ld t) l) i)
  · intro j i; exact readBit (eq_of_beq (get (col j) i))
  · intro t l w; exact readBit (eq_of_beq (get (get (wt t) l) w))
  · intro t l k; exact readBit (eq_of_beq (get (get (ch t) l) k))

end FriedlandSectorReflected

#print axioms FriedlandSectorReflected.of_checks
