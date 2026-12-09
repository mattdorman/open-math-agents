import MixedCapKernel

/-! Elimination of the coordinate-star arms in the mixed cap. Each ordinary or
extra mark retains one scalar per middle coordinate. -/

namespace FriedlandMixedStar

set_option maxRecDepth 12000

abbrev Point := (Fin 240 × Fin 8) ⊕ Fin 230
abbrev Tag := Fin 148 ⊕ Fin 45

def sample (o : Fin 148) : Fin 230 := Fin.castLE (by decide) o
def mark : Fin 148 ↪ Point where
  toFun o := .inr (sample o)
  inj' := by
    intro i j same
    have eq : sample i = sample j := Sum.inr.inj same
    exact Fin.ext (congrArg (fun t : Fin 230 => t.val) eq)

def X {K : Type*} [Zero K] [One K] (g : Fin 240 → Fin 9) (xi : Fin 230 → Fin 9 → K) :
    Point → Fin 10 → K
  | .inl (j,v),i => if i=((g j).succAbove v).succ then 1 else 0
  | .inr s,i => Fin.cases 1 (xi s) i

def Y {K : Type*} [Zero K] [One K] (eta : Fin 230 → Fin 240 → K) : Point → Fin 240 → K
  | .inl (j,_),k => if k=j then 1 else 0
  | .inr s,j => eta s j

def extraX {K : Type*} [One K] (extraXi : Fin 45 → Fin 9 → K) (e : Fin 45) :
    Fin 10 → K := Fin.cases 1 (extraXi e)

def tXi {K : Type*} (xi : Fin 230 → Fin 9 → K) (extraXi : Fin 45 → Fin 9 → K) :
    Tag → Fin 9 → K := Sum.elim (fun o => xi (sample o)) extraXi

/-- The reduced scalar kernel. The two weighted sums recover the bottom
and top physical rows at each of the 240 independent middle coordinates. -/
def Reduced {K W : Type*} [Field K] (wt : Matrix W Tag K) (g : Fin 240 → Fin 9)
    (xi : Fin 230 → Fin 9 → K) (eta : Fin 230 → Fin 240 → K) (extraXi : Fin 45 → Fin 9 → K) : Prop :=
  ∀ v : Tag → Fin 240 → K,
    (∀ t s, (∑ j, eta s j*(xi s (g j)-tXi xi extraXi t (g j))*v t j)=0) →
    (∀ o k, (∑ j, (if k=g j then eta (sample o) j*v (.inl o) j else 0))=0) →
    (∀ w j, (∑ t, wt w t*v t j)=0) →
    (∀ w j, (∑ t, wt w t*(tXi xi extraXi t (g j)*v t j))=0) → v=0

/-- Reduction over an arbitrary field, including the binary certificate field. -/
theorem of_reduced {K W : Type*} [Field K] (wt : Matrix W Tag K) (g : Fin 240 → Fin 9)
    (xi : Fin 230 → Fin 9 → K) (eta : Fin 230 → Fin 240 → K) (extraXi : Fin 45 → Fin 9 → K)
    (good : Reduced wt g xi eta extraXi) :
    FriedlandMixedCap.Kernel mark wt (X g xi) (Y eta) (extraX extraXi) := by
  classical
  intro F outer left right extra sums
  let v (t : Tag) (j : Fin 240) := F t ((g j).succ,j)
  have pin (t : Tag) (j : Fin 240) (i : Fin 9) (diff : i≠g j) : F t (i.succ,j)=0 := by
    obtain ⟨l,eq⟩ := Fin.exists_succAbove_eq diff
    have h := outer t (Sum.inl (j,l))
    simpa [Fintype.sum_prod_type,X,Y,eq,ite_mul,mul_ite,Finset.sum_ite_eq'] using h
  have row (t : Tag) (j : Fin 240) (i : Fin 9) :
      F t (i.succ,j)=if i=g j then v t j else 0 := by
    split_ifs with hit
    · subst i;rfl
    · exact pin t j i hit
  have arm (t : Tag) (j : Fin 240) :
      (∑ i : Fin 10,Fin.cases (1:K) (tXi xi extraXi t) i*F t (i,j))=0 := by
    rcases t with o|e
    · exact right o j
    · exact extra e j
  have top (t : Tag) (j : Fin 240) : F t (0,j)=-(tXi xi extraXi t (g j)*v t j) := by
    have h := arm t j
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cases_zero,Fin.cases_succ,one_mul,row,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
    exact eq_neg_of_add_eq_zero_left h
  have eqs (t : Tag) (s : Fin 230) :
      (∑ j,eta s j*(xi s (g j)-tXi xi extraXi t (g j))*v t j)=0 := by
    have h := outer t (.inr s)
    rw [Fintype.sum_prod_type,Finset.sum_comm] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succ]
    simp only [X,Y,Fin.cases_zero,Fin.cases_succ,one_mul,row,top,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  have rows (o : Fin 148) (k : Fin 9) :
      (∑ j,(if k=g j then eta (sample o) j*v (.inl o) j else 0))=0 := by
    have equation := left o k.succ
    change (∑ j, eta (sample o) j * F (.inl o) (k.succ,j)) = 0 at equation
    simpa only [row,mul_ite,mul_zero] using equation
  have bottom (w : W) (j : Fin 240) : (∑ t,wt w t*v t j)=0 := by
    simpa only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun (sums w) ((g j).succ,j)
  have weighted (w : W) (j : Fin 240) :
      (∑ t,wt w t*(tXi xi extraXi t (g j)*v t j))=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,top,mul_neg,
      Finset.sum_neg_distrib,neg_eq_zero] using congrFun (sums w) (0,j)
  have zero := good v eqs rows bottom weighted
  funext t ⟨i,j⟩
  rcases Fin.eq_zero_or_eq_succ i with h|⟨k,h⟩
  · subst i;simp only [top,zero,Pi.zero_apply,mul_zero,neg_zero]
  · subst i;simp only [row,zero,Pi.zero_apply,ite_self]

end FriedlandMixedStar

#print axioms FriedlandMixedStar.of_reduced
