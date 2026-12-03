import FriedlandPacketData
import SectorStarCap

/-! A single mixed-star argument for binary packet witnesses.
Rows before the coordinate pins are the geometric constraints. The pinned
kernels reconstruct each marked local normal in its supplied basis; the
global kernel then eliminates all its coefficients. -/

namespace FriedlandPacketChart

open FriedlandBinaryRows FriedlandSectorStar

set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

abbrev Tagged (A : Data) := Tag A.o A.e

def groups (A : Data) (j : Fin A.b) : Fin 9 := ⟨j.val%9, Nat.mod_lt _ (by decide)⟩
def xFactors (A : Data) (s : Fin A.S) (k : Fin 9) := bit (A.xi s.val) k.val
def yFactors (A : Data) (s : Fin A.S) (j : Fin A.b) := bit (A.eta s.val) j.val
def extraFactors (A : Data) (e : Fin A.e) (k : Fin 9) := bit (A.betaXi e.val) k.val
def tid (A : Data) : Tagged A → Fin (A.o+A.e) := finSumFinEquiv
def weight (A : Data) (w : Fin A.w) (t : Tagged A) : ZMod 2 :=
  bit (A.tagWeight (tid A t).val) w.val
def degree (A : Data) : Tagged A → ℕ := Sum.elim (fun _ => A.hO) (fun _ => A.hE)

private theorem and_bit (x y j : ℕ) : bit (x &&& y) j = bit x j * bit y j := by
  simp only [bit,Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> decide

private theorem xor_sub (x y j : ℕ) : bit (x ^^^ y) j = bit x j - bit y j := by
  simp only [bit,Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

private theorem unit_bit (i j : ℕ) : bit (2^i) j = if i=j then 1 else 0 := by
  simp [bit,Nat.testBit_two_pow]

private theorem degree_eq (A : Data) (t : Tagged A) :
    A.dimension (tid A t).val = degree A t := by
  rcases t with o|e
  · change (if o.val<A.o then A.hO else A.hE)=A.hO
    rw [if_pos o.isLt]
  · change (if A.o+e.val<A.o then A.hO else A.hE)=A.hE
    rw [if_neg (by omega)]

private def slot (A : Data) (t : Tagged A) (l : Fin (degree A t)) :
    Fin (A.dimension (tid A t).val) := ⟨l.val, (degree_eq A t).symm ▸ l.isLt⟩

private def ungroup (A : Data) :
    (Σ t : Tagged A, Fin (degree A t)) ≃ ((Fin A.o × Fin A.hO) ⊕ (Fin A.e × Fin A.hE)) where
  toFun x := match x with | ⟨.inl o,k⟩ => .inl (o,k) | ⟨.inr e,k⟩ => .inr (e,k)
  invFun x := match x with | .inl (o,k) => ⟨.inl o,k⟩ | .inr (e,k) => ⟨.inr e,k⟩
  left_inv := by rintro ⟨o|e,k⟩ <;> rfl
  right_inv := by rintro (⟨o,k⟩|⟨e,k⟩) <;> rfl

private def coord (A : Data) : (Σ t : Tagged A, Fin (degree A t)) ≃ Fin A.cols :=
  (ungroup A).trans ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)

private theorem placed (A : Data) (t : Tagged A) (l : Fin (degree A t)) :
    (coord A ⟨t,l⟩).val = A.position (tid A t).val l.val := by
  rcases t with o|e
  · change l.val+A.hO*o.val=if o.val<A.o then A.hO*o.val+l.val else _
    rw [if_pos o.isLt,Nat.add_comm]
  · change A.o*A.hO+(l.val+A.hE*e.val)=if A.o+e.val<A.o then _ else
      A.o*A.hO+A.hE*(A.o+e.val-A.o)+l.val
    rw [if_neg (by omega),show A.o+e.val-A.o=e.val by omega]
    omega

private def basis (A : Data) (t : Tagged A) (l : Fin (degree A t)) (j : Fin A.b) :=
  bit (A.basis (A.position (tid A t).val l.val)) j.val

private def free {A : Data} (read : Readbacks A) (t : Tagged A) (l : Fin (degree A t)) : Fin A.b :=
  ⟨A.freePos (A.position (tid A t).val l.val), read.freeBound (tid A t) (slot A t l)⟩

private theorem rawIndex_ord (A : Data) (o : Fin A.o) : A.rawIndex o.val = (A.sample o).val := by
  simp [Data.rawIndex, o.isLt]

private theorem tag_chart {A : Data} (read : Readbacks A) (t : Tagged A) (j : Fin A.b) :
    bit (A.tagExpanded (tid A t).val) j.val =
      tXi A.sample (xFactors A) (extraFactors A) t (groups A j) := by
  rcases t with o|e
  · change bit (if o.val<A.o then A.sampleExpanded (A.rawIndex o.val) else _) j.val=_
    rw [if_pos o.isLt,rawIndex_ord]
    exact read.sampleBits (A.sample o) j
  · change bit (if A.o+e.val<A.o then _ else A.extraExpanded (A.o+e.val-A.o)) j.val=_
    rw [if_neg (by omega),show A.o+e.val-A.o=e.val by omega]
    exact read.extraBits e j

private theorem tag_field (A : Data) (t : Tagged A) (k : Fin 9) :
    bit (A.tagXi (tid A t).val) k.val = tXi A.sample (xFactors A) (extraFactors A) t k := by
  rcases t with o|e
  · change bit (if o.val<A.o then A.xi (A.rawIndex o.val) else _) k.val=_
    rw [if_pos o.isLt,rawIndex_ord]
    rfl
  · change bit (if A.o+e.val<A.o then _ else A.betaXi (A.o+e.val-A.o)) k.val=_
    rw [if_neg (by omega),show A.o+e.val-A.o=e.val by omega]
    rfl

private theorem equations {A : Data} (read : Readbacks A) (v : Tagged A → Fin A.b → ZMod 2)
    (outer : ∀ t s, (∑ j, yFactors A s j *
      (xFactors A s (groups A j)-tXi A.sample (xFactors A) (extraFactors A) t (groups A j))*v t j)=0)
    (left : ∀ o k,(∑ j, if k=groups A j then yFactors A (A.sample o) j*v (.inl o) j else 0)=0)
    (t : Tagged A) (i : Fin (A.numEq (tid A t).val)) :
    (∑ j : Fin A.b, bit (A.localRow (tid A t).val i.val) j.val * v t j)=0 := by
  by_cases small : i.val<A.S
  · convert outer t ⟨i.val,small⟩ using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Data.localRow,if_pos small,and_bit,xor_sub,read.sampleBits ⟨i.val,small⟩ j,tag_chart read]
    rfl
  · rcases t with o|e
    · have upper := i.isLt
      change i.val < (if o.val<A.o then A.S+9 else A.S) at upper
      rw [if_pos o.isLt] at upper
      let k : Fin 9 := ⟨i.val-A.S,by omega⟩
      convert left o k using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Data.localRow,if_neg small,if_pos i.isLt,and_bit,read.groupBits k j]
      change bit (A.eta (A.rawIndex o.val)) j.val *
        (if k.val = j.val%9 then 1 else 0) * v (.inl o) j = _
      rw [rawIndex_ord]
      by_cases same : k=groups A j
      · have val := congrArg Fin.val same
        change k.val=j.val%9 at val
        rw [if_pos same,if_pos val,mul_one]
        rfl
      · have val : k.val≠j.val%9 := fun z => same (Fin.ext z)
        rw [if_neg same,if_neg val,mul_zero,zero_mul]
    · have upper := i.isLt
      change i.val<(if A.o+e.val<A.o then A.S+9 else A.S) at upper
      rw [if_neg (by omega)] at upper
      omega

private theorem local_chart {A : Data} (read : Readbacks A) (localKernel : LocalKernel A)
    (v : Tagged A → Fin A.b → ZMod 2)
    (eq : ∀ t (i : Fin (A.numEq (tid A t).val)), (∑ j : Fin A.b,
      bit (A.localRow (tid A t).val i.val) j.val*v t j)=0)
    (t : Tagged A) (j : Fin A.b) : v t j=∑ l,basis A t l j*v t (free read t l) := by
  let recV (j : Fin A.b) := ∑ l,basis A t l j*v t (free read t l)
  have pin (l : Fin (degree A t)) : recV (free read t l)=v t (free read t l) := by
    have atPos (i : Fin (degree A t)) : basis A t i (free read t l) = if i=l then 1 else 0 := by
      have h := read.basisFree (tid A t) (slot A t i) (slot A t l)
      simpa only [basis,free,slot,Fin.mk.injEq,Fin.val_inj] using h
    dsimp only [recV]
    simp_rw [atPos]
    simp
  have killed : (fun j=>v t j-recV j)=0 := by
    apply localKernel (tid A t)
    intro i
    by_cases within : i.val<A.numEq (tid A t).val
    · rw [show (∑ j : Fin A.b,bit (A.localRow (tid A t).val i.val) j.val*(v t j-recV j))=
               (∑ j : Fin A.b,bit (A.localRow (tid A t).val i.val) j.val*v t j)-
               (∑ j : Fin A.b,bit (A.localRow (tid A t).val i.val) j.val*recV j) by
                simp only [mul_sub,Finset.sum_sub_distrib],eq t ⟨i.val,within⟩]
      have orth (l : Fin (degree A t)) :
          (∑ j : Fin A.b,bit (A.localRow (tid A t).val i.val) j.val*basis A t l j)=0 :=
        read.basisKills (tid A t) ⟨i.val,within⟩ (slot A t l)
      change 0-(∑ j : Fin A.b,bit (A.localRow (tid A t).val i.val) j.val*
          (∑ l,basis A t l j*v t (free read t l)))=0
      simp_rw [Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul,orth,zero_mul]
      simp
    · have notSample : ¬i.val<A.S := by
        have base : A.S≤A.numEq (tid A t).val := by unfold Data.numEq;split <;> omega
        omega
      by_cases indexed : i.val<A.numEq (tid A t).val+A.dimension (tid A t).val
      · let l : Fin (degree A t) := ⟨i.val-A.numEq (tid A t).val,by rw [←degree_eq];omega⟩
        have rowEq : A.localRow (tid A t).val i.val=2^(free read t l).val := by
          rw [Data.localRow,if_neg notSample,if_neg within,if_pos indexed]
          rfl
        simp only [rowEq,unit_bit,Fin.val_inj,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,if_true,pin,sub_self]
      · rw [Data.localRow,if_neg notSample,if_neg within,if_neg indexed]
        simp [bit]
  have atJ := congrFun killed j
  exact sub_eq_zero.mp atJ

/-- The rank and chart certificates force all scalar marks to vanish. -/
theorem verified (A : Data) (read : Readbacks A) (localKernel : LocalKernel A)
    (globalKernel : GlobalKernel A) :
    Reduced A.sample (weight A) (groups A) (xFactors A) (yFactors A) (extraFactors A) := by
  classical
  intro v outer left bottom upper
  have chart := local_chart read localKernel v (equations read v outer left)
  let valAt (p : Σ t : Tagged A,Fin (degree A t)) := v p.1 (free read p.1 p.2)
  let coeff (i : Fin A.cols) := valAt ((coord A).symm i)
  have atCoord (t : Tagged A) (l : Fin (degree A t)) :
      coeff (coord A ⟨t,l⟩)=v t (free read t l) :=
    congrArg valAt ((coord A).symm_apply_apply ⟨t,l⟩)
  have zero : coeff=0 := by
    apply globalKernel
    intro i
    let w : Fin A.w := ⟨i.val/A.D,(Nat.div_lt_iff_lt_mul A.Dpos).mpr i.isLt⟩
    let loc := A.commonFree (i.val%A.D)
    let j : Fin A.b := ⟨loc%A.b,Nat.mod_lt _ A.bpos⟩
    let scalar (t : Tagged A) := if loc<A.b then tXi A.sample (xFactors A) (extraFactors A) t (groups A j) else 1
    have entry (t : Tagged A) (l : Fin (degree A t)) :
        bit (A.globalRow i.val) (coord A ⟨t,l⟩).val=weight A w t*scalar t*basis A t l j := by
      have col := read.columnBits j (coord A ⟨t,l⟩)
      rw [placed] at col
      change bit (A.column j.val) (A.position (tid A t).val l.val)=basis A t l j at col
      have wt := read.weightBits (tid A t) (slot A t l) w
      change bit (A.weights w.val) (A.position (tid A t).val l.val)=weight A w t at wt
      have x := read.charBits (tid A t) (slot A t l) (groups A j)
      change bit (A.charMask (groups A j).val) (A.position (tid A t).val l.val)=
        bit (A.tagXi (tid A t).val) (groups A j).val at x
      rw [tag_field] at x
      rw [placed]
      change bit (if loc<A.b then (A.column j.val &&& A.weights w.val) &&& A.charMask (loc%9)
        else A.column j.val &&& A.weights w.val) _=_
      by_cases which : loc<A.b
      · have localIndex : loc%9=(groups A j).val := by
          change loc%9=(loc%A.b)%9
          rw [Nat.mod_eq_of_lt which]
        simp only [which,if_true,localIndex,and_bit,col,wt,x,scalar]
        ring
      · simp only [which,if_false,and_bit,col,wt,scalar,mul_one]
        ring
    have vals :
        (∑ k : Fin A.cols,bit (A.globalRow i.val) k.val*coeff k)=∑ t,weight A w t*(scalar t*v t j) := by
      rw [←(coord A).sum_comp (fun k : Fin A.cols => bit (A.globalRow i.val) k.val*coeff k),Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      rw [chart t j]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [entry,atCoord]
      ring
    rw [vals]
    by_cases which : loc<A.b
    · simpa only [scalar,if_pos which] using upper w j
    · simpa only [scalar,if_neg which,one_mul] using bottom w j
  funext t j
  rw [chart t j]
  have h (l : Fin (degree A t)) : v t (free read t l)=0 :=
    (atCoord t l).symm.trans (congrFun zero (coord A ⟨t,l⟩))
  simp only [h,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

/-- A verified mixed star gives the complex augmented tangent of the claimed
format. Every dependence on the finite field is discharged by the lift. -/
theorem cap (A : Data) (read : Readbacks A) (localKernel : LocalKernel A)
    (globalKernel : GlobalKernel A) {c γ : ℕ} (points : A.b*8+A.S=A.o+γ)
    (room : c+A.w≤A.o+A.e) :
    FriedlandPeriodCore.CriticalAugmented.Aug 10 A.b c A.o 0 A.e γ :=
  cap_of_reduced A.sample (weight A) (groups A) (xFactors A) (yFactors A) (extraFactors A)
    points room (verified A read localKernel globalKernel)

end FriedlandPacketChart

#print axioms FriedlandPacketChart.verified
#print axioms FriedlandPacketChart.cap
