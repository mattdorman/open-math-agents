import MixedCapKernel

/-! The coordinate-star elimination for ten slices and arbitrary numbers of sample and fibre labels. -/

namespace FriedlandSectorStar

abbrev Point (b S : ℕ) := (Fin b × Fin 8) ⊕ Fin S
abbrev Tag (o e : ℕ) := Fin o ⊕ Fin e

variable {b S o e : ℕ}

/-- The ordinary points may be any injectively selected non-coordinate samples. -/
def mark (sample : Fin o ↪ Fin S) : Fin o ↪ Point b S := sample.trans Function.Embedding.inr

def X {K : Type*} [Zero K] [One K] (g : Fin b → Fin 9) (xi : Fin S → Fin 9 → K) :
    Point b S → Fin 10 → K
  | .inl (j,v), i => if i = ((g j).succAbove v).succ then 1 else 0
  | .inr s, i => Fin.cases 1 (xi s) i

def Y {K : Type*} [Zero K] [One K] (eta : Fin S → Fin b → K) : Point b S → Fin b → K
  | .inl (j,_), k => if k = j then 1 else 0
  | .inr s, j => eta s j

def extraX {K : Type*} [One K] (extraXi : Fin e → Fin 9 → K) (i : Fin e) : Fin 10 → K :=
  Fin.cases 1 (extraXi i)

def tXi {K : Type*} (sample : Fin o ↪ Fin S) (xi : Fin S → Fin 9 → K) (extraXi : Fin e → Fin 9 → K) :
    Tag o e → Fin 9 → K := Sum.elim (fun i => xi (sample i)) extraXi

/-- One scalar per middle coordinate and per ordinary or beta-only mark. -/
def Reduced {K W : Type*} [Field K] (sample : Fin o ↪ Fin S) (wt : Matrix W (Tag o e) K)
    (g : Fin b → Fin 9) (xi : Fin S → Fin 9 → K) (eta : Fin S → Fin b → K)
    (extraXi : Fin e → Fin 9 → K) : Prop :=
  ∀ v : Tag o e → Fin b → K,
    (∀ t s, (∑ j, eta s j * (xi s (g j) - tXi sample xi extraXi t (g j)) * v t j) = 0) →
    (∀ i k, (∑ j, (if k = g j then eta (sample i) j * v (.inl i) j else 0)) = 0) →
    (∀ w j, (∑ t, wt w t * v t j) = 0) →
    (∀ w j, (∑ t, wt w t * (tXi sample xi extraXi t (g j) * v t j)) = 0) → v = 0

/-- The eight coordinate samples at each column eliminate eight physical entries.
The right arm recovers the first entry, leaving the four scalar tests in `Reduced`. -/
theorem of_reduced {K W : Type*} [Field K] (sample : Fin o ↪ Fin S) (wt : Matrix W (Tag o e) K)
    (g : Fin b → Fin 9) (xi : Fin S → Fin 9 → K) (eta : Fin S → Fin b → K)
    (extraXi : Fin e → Fin 9 → K) (good : Reduced sample wt g xi eta extraXi) :
    FriedlandMixedCap.Kernel (mark (b := b) sample) wt (X g xi) (Y eta) (extraX extraXi) := by
  classical
  intro F outer left right extra sums
  let v (t : Tag o e) (j : Fin b) := F t ((g j).succ, j)
  have pin (t : Tag o e) (j : Fin b) (i : Fin 9) (diff : i ≠ g j) : F t (i.succ, j) = 0 := by
    obtain ⟨l, eq⟩ := Fin.exists_succAbove_eq diff
    have h := outer t (Sum.inl (j, l))
    simpa [Fintype.sum_prod_type, X, Y, eq, ite_mul, mul_ite, Finset.sum_ite_eq'] using h
  have row (t : Tag o e) (j : Fin b) (i : Fin 9) :
      F t (i.succ, j) = if i = g j then v t j else 0 := by
    split_ifs with hit
    · subst i; rfl
    · exact pin t j i hit
  have arm (t : Tag o e) (j : Fin b) :
      (∑ i : Fin 10, Fin.cases (1:K) (tXi sample xi extraXi t) i * F t (i,j)) = 0 := by
    rcases t with i | l
    · exact right i j
    · exact extra l j
  have top (t : Tag o e) (j : Fin b) : F t (0,j) = -(tXi sample xi extraXi t (g j) * v t j) := by
    have h := arm t j
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cases_zero, Fin.cases_succ, one_mul, row, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact eq_neg_of_add_eq_zero_left h
  have eqs (t : Tag o e) (s : Fin S) :
      (∑ j, eta s j * (xi s (g j) - tXi sample xi extraXi t (g j)) * v t j) = 0 := by
    have h := outer t (.inr s)
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succ]
    simp only [X, Y, Fin.cases_zero, Fin.cases_succ, one_mul, row, top, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have rows (i : Fin o) (k : Fin 9) :
      (∑ j, (if k = g j then eta (sample i) j * v (.inl i) j else 0)) = 0 := by
    have equation := left i k.succ
    change (∑ j, eta (sample i) j * F (.inl i) (k.succ,j)) = 0 at equation
    simpa only [row, mul_ite, mul_zero] using equation
  have bottom (w : W) (j : Fin b) : (∑ t, wt w t * v t j) = 0 := by
    simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun (sums w) ((g j).succ,j)
  have weighted (w : W) (j : Fin b) : (∑ t, wt w t * (tXi sample xi extraXi t (g j) * v t j)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, top, mul_neg,
      Finset.sum_neg_distrib, neg_eq_zero] using congrFun (sums w) (0,j)
  have zero := good v eqs rows bottom weighted
  funext t ⟨i,j⟩
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨k,h⟩
  · subst i
    simp only [top, zero, Pi.zero_apply, mul_zero, neg_zero]
  · subst i
    simp only [row, zero, Pi.zero_apply, ite_self]

end FriedlandSectorStar

#print axioms FriedlandSectorStar.of_reduced
