import Sector71Data
import SectorStarGeometry
import FriedlandBinaryRows

/-! Reconstruction of the 194 marked binary normals and the global coupled scalar argument. -/
namespace FriedlandSector71Logic

open FriedlandBinaryRows FriedlandSectorStar


abbrev Tagged := FriedlandSectorStar.Tag 149 45

def sample : Fin 149 ↪ Fin 230 := Fin.castLEEmb (by decide : 149 ≤ 230)

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def groups (j : Fin 240) : Fin 9 := ⟨j.val%9,Nat.mod_lt _ (by decide)⟩
def xFactors (s : Fin 230) (k : Fin 9) := bit (FriedlandSector71Data.xi s.val) k.val
def yFactors (s : Fin 230) (j : Fin 240) := bit (FriedlandSector71Data.eta s.val) j.val
def extraFactors (e : Fin 45) (k : Fin 9) := bit (FriedlandSector71Data.betaXi e.val) k.val
def tid : Tagged → Fin 194 := finSumFinEquiv
def weight (w : Fin 3) (t : Tagged) : ZMod 2 := if w.val=FriedlandSector71Data.groupIndex (tid t).val then 1 else 0
def degree : Tagged → ℕ := Sum.elim (fun _ => 2) (fun _ => 10)

structure Readbacks : Prop where
  sampleBits (s : Fin 230) (j : Fin 240) :
    bit (FriedlandSector71Data.sampleExpanded s.val) j.val=bit (FriedlandSector71Data.xi s.val) (j.val%9)
  extraBits (e : Fin 45) (j : Fin 240) :
    bit (FriedlandSector71Data.extraExpanded e.val) j.val=bit (FriedlandSector71Data.betaXi e.val) (j.val%9)
  groupBits (k : Fin 9) (j : Fin 240) :
    bit (FriedlandSector71Data.groups k.val) j.val=if k.val=j.val%9 then 1 else 0
  freeBound (t : Fin 194) (l : Fin (FriedlandSector71Data.dimension t.val)) :
    FriedlandSector71Data.freePos (FriedlandSector71Data.position t.val l.val)<240
  basisFree (t : Fin 194) (l v : Fin (FriedlandSector71Data.dimension t.val)) :
    bit (FriedlandSector71Data.basis (FriedlandSector71Data.position t.val l.val)) (FriedlandSector71Data.freePos (FriedlandSector71Data.position t.val v.val))=if l=v then 1 else 0
  basisKills (t : Fin 194) (i : Fin (FriedlandSector71Data.numEq t.val)) (l : Fin (FriedlandSector71Data.dimension t.val)) :
    ∑ j : Fin 240,bit (FriedlandSector71Data.localRow t.val i.val) j.val*bit (FriedlandSector71Data.basis (FriedlandSector71Data.position t.val l.val)) j.val=0
  columnBits (j : Fin 240) (i : Fin 748) : bit (FriedlandSector71Data.column j.val) i.val=bit (FriedlandSector71Data.basis i.val) j.val
  weightBits (t : Fin 194) (l : Fin (FriedlandSector71Data.dimension t.val)) (w : Fin 3) :
    bit (FriedlandSector71Data.weights w.val) (FriedlandSector71Data.position t.val l.val)=if w.val=FriedlandSector71Data.groupIndex t.val then 1 else 0
  charBits (t : Fin 194) (l : Fin (FriedlandSector71Data.dimension t.val)) (k : Fin 9) :
    bit (FriedlandSector71Data.charMask k.val) (FriedlandSector71Data.position t.val l.val)=bit (FriedlandSector71Data.tagXi t.val) k.val
  commonBound (i : Fin 250) : FriedlandSector71Data.commonFree i.val<480

private theorem and_bit (a b j : ℕ) : bit (a &&& b) j=bit a j*bit b j := by
  simp only [bit,Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> decide

private theorem xor_sub (a b j : ℕ) : bit (a ^^^ b) j=bit a j-bit b j := by
  simp only [bit,Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private theorem unit_bit (i j : ℕ) : bit (2^i) j=if i=j then 1 else 0 := by
  simp [bit,Nat.testBit_two_pow]

private theorem degree_eq (t : Tagged) : FriedlandSector71Data.dimension (tid t).val=degree t := by
  rcases t with o|e
  · change (if o.val<149 then 2 else 10)=2
    rw [if_pos o.isLt]
  · change (if 149+e.val<149 then 2 else 10)=10
    rw [if_neg (by omega)]

def slot (t : Tagged) (k : Fin (degree t)) : Fin (FriedlandSector71Data.dimension (tid t).val) :=
  ⟨k.val, (degree_eq t).symm ▸ k.isLt⟩

private def ungroup : (Σ t : Tagged, Fin (degree t)) ≃ ((Fin 149 × Fin 2) ⊕ (Fin 45 × Fin 10)) where
  toFun x := match x with | ⟨.inl o,k⟩ => .inl (o,k) | ⟨.inr e,k⟩ => .inr (e,k)
  invFun x := match x with | .inl (o,k) => ⟨.inl o,k⟩ | .inr (e,k) => ⟨.inr e,k⟩
  left_inv := by rintro ⟨o|e,k⟩ <;> rfl
  right_inv := by rintro (⟨o,k⟩|⟨e,k⟩) <;> rfl

def coord : (Σ t : Tagged,Fin (degree t)) ≃ Fin 748 :=
  ungroup.trans ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)

private theorem placed (t : Tagged) (k : Fin (degree t)) : (coord ⟨t,k⟩).val = FriedlandSector71Data.position (tid t).val k.val := by
  rcases t with o|e
  · change k.val+2*o.val=if o.val<149 then 2*o.val+k.val else 298+10*(o.val-149)+k.val
    rw [if_pos o.isLt,Nat.add_comm]
  · change 298+(k.val+10*e.val)=if 149+e.val<149 then 2*(149+e.val)+k.val else 298+10*(149+e.val-149)+k.val
    rw [if_neg (by omega)];omega

def basis (t : Tagged) (l : Fin (degree t)) (j : Fin 240) := bit (FriedlandSector71Data.basis (FriedlandSector71Data.position (tid t).val l.val)) j.val

def free (read : Readbacks) (t : Tagged) (l : Fin (degree t)) : Fin 240 :=
  ⟨FriedlandSector71Data.freePos (FriedlandSector71Data.position (tid t).val l.val),read.freeBound (tid t) (slot t l)⟩

private theorem tag_chart (read : Readbacks) (t : Tagged) (j : Fin 240) :
    bit (FriedlandSector71Data.tagExpanded (tid t).val) j.val=tXi sample xFactors extraFactors t (groups j) := by
  rcases t with o|e
  · change bit (if o.val<149 then FriedlandSector71Data.sampleExpanded o.val else FriedlandSector71Data.extraExpanded (o.val-149)) j.val=_
    rw [if_pos o.isLt]
    exact read.sampleBits (sample o) j
  · change bit (if 149+e.val<149 then FriedlandSector71Data.sampleExpanded (149+e.val) else FriedlandSector71Data.extraExpanded (149+e.val-149)) j.val=_
    rw [if_neg (by omega),show 149+e.val-149=e.val by omega]
    exact read.extraBits e j

private theorem tag_field (t : Tagged) (k : Fin 9) :
    bit (FriedlandSector71Data.tagXi (tid t).val) k.val=tXi sample xFactors extraFactors t k := by
  rcases t with o|e
  · change bit (if o.val<149 then FriedlandSector71Data.xi o.val else FriedlandSector71Data.betaXi (o.val-149)) k.val=_
    rw [if_pos o.isLt];rfl
  · change bit (if 149+e.val<149 then FriedlandSector71Data.xi (149+e.val) else FriedlandSector71Data.betaXi (149+e.val-149)) k.val=_
    rw [if_neg (by omega),show 149+e.val-149=e.val by omega];rfl

private theorem equations (read : Readbacks) (v : Tagged → Fin 240 → ZMod 2)
    (outer : ∀ t s, (∑ j,yFactors s j*(xFactors s (groups j)-tXi sample xFactors extraFactors t (groups j))*v t j)=0)
    (left : ∀ o k, (∑ j,(if k=groups j then yFactors (sample o) j*v (.inl o) j else 0))=0)
    (t : Tagged) (i : Fin (FriedlandSector71Data.numEq (tid t).val)) :
    ∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*v t j=0 := by
  by_cases small : i.val<230
  · convert outer t ⟨i.val,small⟩ using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [FriedlandSector71Data.localRow,if_pos small,and_bit,xor_sub,read.sampleBits ⟨i.val,small⟩ j,tag_chart read]
    rfl
  · rcases t with o|e
    · have upper := i.isLt
      change i.val<(if o.val<149 then 239 else 230) at upper
      rw [if_pos o.isLt] at upper
      let k : Fin 9 := ⟨i.val-230,by omega⟩
      convert left o k using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [FriedlandSector71Data.localRow,if_neg small,if_pos i.isLt,and_bit,read.groupBits k j]
      by_cases same : k=groups j
      · have val := congrArg Fin.val same
        change k.val=j.val%9 at val
        rw [if_pos same,if_pos val,mul_one]
        rfl
      · have val : k.val≠j.val%9 := fun z=>same (Fin.ext z)
        rw [if_neg same,if_neg val,mul_zero,zero_mul]
    · have upper := i.isLt
      change i.val<(if 149+e.val<149 then 239 else 230) at upper
      rw [if_neg (by omega)] at upper
      omega

abbrev LocalKernel : Prop :=
  ∀ t : Fin 194, ∀ v : Fin 240 → ZMod 2,
    (∀ i : Fin 241, (∑ j : Fin 240,bit (FriedlandSector71Data.localRow t.val i.val) j.val*v j)=0) → v=0

abbrev GlobalKernel : Prop :=
  ∀ v : Fin 748 → ZMod 2,
    (∀ i : Fin 750, (∑ j : Fin 748,bit (FriedlandSector71Data.globalRow i.val) j.val*v j)=0) → v=0

private theorem local_chart (read : Readbacks)
    (localKernel : LocalKernel)
    (v : Tagged → Fin 240 → ZMod 2)
    (eq : ∀ t (i : Fin (FriedlandSector71Data.numEq (tid t).val)),∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*v t j=0)
    (t : Tagged) (j : Fin 240) : v t j=∑ l,basis t l j*v t (free read t l) := by
  let recV (j : Fin 240) := ∑ l,basis t l j*v t (free read t l)
  have pin (l : Fin (degree t)) : recV (free read t l)=v t (free read t l) := by
    have atPos (i : Fin (degree t)) : basis t i (free read t l) = if i=l then 1 else 0 := by
      have h := read.basisFree (tid t) (slot t i) (slot t l)
      simpa only [basis,free,slot,Fin.mk.injEq,Fin.val_inj] using h
    dsimp only [recV]
    simp_rw [atPos]
    simp
  have killed : (fun j=>v t j-recV j)=0 := by
    apply localKernel (tid t)
    intro i
    by_cases within : i.val<FriedlandSector71Data.numEq (tid t).val
    · rw [show (∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*(v t j-recV j))=
               (∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*v t j)-
               (∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*recV j) by
                simp only [mul_sub,Finset.sum_sub_distrib],eq t ⟨i.val,within⟩]
      have orth (l : Fin (degree t)) : (∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*basis t l j)=0 :=
        read.basisKills (tid t) ⟨i.val,within⟩ (slot t l)
      change 0-(∑ j : Fin 240,bit (FriedlandSector71Data.localRow (tid t).val i.val) j.val*
          (∑ l,basis t l j*v t (free read t l)))=0
      simp_rw [Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul,orth,zero_mul]
      simp
    · have notSample : ¬i.val<230 := by
        have base : 230≤FriedlandSector71Data.numEq (tid t).val := by unfold FriedlandSector71Data.numEq;split <;> omega
        omega
      by_cases indexed : i.val<FriedlandSector71Data.numEq (tid t).val+FriedlandSector71Data.dimension (tid t).val
      · let l : Fin (degree t) := ⟨i.val-FriedlandSector71Data.numEq (tid t).val,by rw [←degree_eq];omega⟩
        have rowEq : FriedlandSector71Data.localRow (tid t).val i.val=2^(free read t l).val := by
          rw [FriedlandSector71Data.localRow,if_neg notSample,if_neg within,if_pos indexed]
          rfl
        simp only [rowEq,unit_bit,Fin.val_inj,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,if_true,pin,sub_self]
      · rw [FriedlandSector71Data.localRow,if_neg notSample,if_neg within,if_neg indexed]
        simp [bit]
  have atJ := congrFun killed j
  exact sub_eq_zero.mp atJ

/-- All weighted scalar normal matrices vanish when the 194 local row tests
and the single global row test are injective. -/
theorem reduced (read : Readbacks) (localKernel : LocalKernel) (globalKernel : GlobalKernel) :
    Reduced sample weight groups xFactors yFactors extraFactors := by
  classical
  intro v outer left bottom upper
  have chart := local_chart read localKernel v (equations read v outer left)
  let valAt (p : Σ t : Tagged,Fin (degree t)) := v p.1 (free read p.1 p.2)
  let coeff (i : Fin 748) := valAt (coord.symm i)
  have atCoord (t : Tagged) (l : Fin (degree t)) :
      coeff (coord ⟨t,l⟩)=v t (free read t l) := by
    exact congrArg valAt (coord.symm_apply_apply ⟨t,l⟩)
  have zero : coeff=0 := by
    apply globalKernel
    intro i
    let w : Fin 3 := ⟨i.val/250,by have := i.isLt;omega⟩
    let loc := FriedlandSector71Data.commonFree (i.val%250)
    let j : Fin 240 := ⟨loc%240,Nat.mod_lt _ (by decide)⟩
    let scalar (t : Tagged) := if loc<240 then tXi sample xFactors extraFactors t (groups j) else 1
    have entry (t : Tagged) (l : Fin (degree t)) :
        bit (FriedlandSector71Data.globalRow i.val) (coord ⟨t,l⟩).val=weight w t*scalar t*basis t l j := by
      have col := read.columnBits j (coord ⟨t,l⟩)
      rw [placed] at col
      change bit (FriedlandSector71Data.column j.val) (FriedlandSector71Data.position (tid t).val l.val)=basis t l j at col
      have wt := read.weightBits (tid t) (slot t l) w
      change bit (FriedlandSector71Data.weights w.val) (FriedlandSector71Data.position (tid t).val l.val)=weight w t at wt
      have x := read.charBits (tid t) (slot t l) (groups j)
      change bit (FriedlandSector71Data.charMask (groups j).val) (FriedlandSector71Data.position (tid t).val l.val)=
        bit (FriedlandSector71Data.tagXi (tid t).val) (groups j).val at x
      rw [tag_field] at x
      rw [placed]
      change bit (if loc<240 then (FriedlandSector71Data.column j.val &&& FriedlandSector71Data.weights w.val) &&& FriedlandSector71Data.charMask (loc%9)
        else FriedlandSector71Data.column j.val &&& FriedlandSector71Data.weights w.val) _=_
      by_cases which : loc<240
      · have localIndex : loc%9=(groups j).val := by
          change loc%9=(loc%240)%9
          rw [Nat.mod_eq_of_lt which]
        simp only [which,if_true,localIndex,and_bit,col,wt,x,scalar]
        ring
      · simp only [which,if_false,and_bit,col,wt,scalar,mul_one]
        ring
    have vals :
        (∑ k : Fin 748,bit (FriedlandSector71Data.globalRow i.val) k.val*coeff k)=
        ∑ t,weight w t*(scalar t*v t j) := by
      rw [←coord.sum_comp (fun k : Fin 748=>bit (FriedlandSector71Data.globalRow i.val) k.val*coeff k),Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      rw [chart t j]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [entry,atCoord]
      ring
    rw [vals]
    by_cases which : loc<240
    · simpa only [scalar,if_pos which] using upper w j
    · simpa only [scalar,if_neg which,one_mul] using bottom w j
  funext t j
  rw [chart t j]
  have h (l : Fin (degree t)) : v t (free read t l)=0 :=
    (atCoord t l).symm.trans (congrFun zero (coord ⟨t,l⟩))
  simp only [h,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

end FriedlandSector71Logic

#print axioms FriedlandSector71Logic.reduced
