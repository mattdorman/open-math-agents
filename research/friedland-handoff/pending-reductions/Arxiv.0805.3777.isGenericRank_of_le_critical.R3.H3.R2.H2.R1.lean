import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2

/-! # Two local templates for tight Friedland normal systems

At an endpoint with fewer than one normal height of parameter slack, the reduced
fraction of the per-relation budget determines a repeated full template and a
single tail. Whenever the repeat denominator is smaller than the number of
relations, these ask for proper subsets of the global marked points. The
coordinate choices may differ for the two shapes. Simultaneous specialization
and a block-diagonal matrix reassemble them into the required global weighted
normal witness. All other residual endpoints remain in the second hypothesis. -/

namespace FriedlandProperTemplates

open MvPolynomial

theorem schedule (H D q r : ℕ) (height : 0 < H) (relations : 0 < q) (fit : q ≤ r)
    (budget : H * r ≤ q * D) (tight : q * D - H * r < H) :
    let m := D / H
    let s := D % H
    let g := H.gcd s
    let k := H / g
    let e := s / g
    let t := q / k
    let u := q % k
    let P := k * m + e
    let E := u * m + u * e / k
    0 < k ∧ e < k ∧ q = k * t + u ∧ u < k ∧ r - q * m = q * s / H ∧
      r = t * P + E ∧ r - q = t * (P - k) + (E - u) ∧
      H * P = k * D ∧ H * E ≤ u * D ∧ u * D - H * E = q * D - H * r := by
  intro m s g k e t u P E
  have gp : 0 < g := Nat.gcd_pos_of_pos_left s height
  have kp : 0 < k := Nat.div_gcd_pos_of_pos_left s height
  have hg : g * k = H := Nat.mul_div_cancel' (Nat.gcd_dvd_left H s)
  have sg : g * e = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right H s)
  have rem : s < H := Nat.mod_lt _ height
  have ek : e < k := Nat.lt_of_mul_lt_mul_left (show g * e < g * k by rw [sg, hg]; exact rem)
  have dimension : H * m + s = D := Nat.div_add_mod _ _
  have batches : k * t + u = q := Nat.div_add_mod _ _
  have tail : u < k := Nat.mod_lt _ kp
  have density : H ≤ D := by
    apply Nat.le_of_mul_le_mul_left (c := q) _ relations
    exact (Nat.mul_comm q H).le.trans ((Nat.mul_le_mul_left H fit).trans budget)
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le height).mpr (by simpa only [Nat.one_mul] using density)
  have atFloor : q * D / H = r := by
    apply Nat.div_eq_of_lt_le
    · simpa only [Nat.mul_comm r H] using budget
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r H]
      omega
  have raw : r = q * m + q * s / H := calc
    r = q * D / H := atFloor.symm
    _ = (H * (q * m) + q * s) / H := by rw [← dimension]; congr 1; ring
    _ = _ := Nat.mul_add_div height _ _
  have ratio : q * s / H = q * e / k := calc
    _ = g * (q * e) / (g * k) := by rw [hg, ← sg]; congr 1; ring
    _ = _ := Nat.mul_div_mul_left _ _ gp
  have shared : q * e / k = t * e + u * e / k := calc
    _ = (k * (t * e) + u * e) / k := by rw [← batches]; congr 1; ring
    _ = _ := Nat.mul_add_div kp _ _
  have marks : r = t * P + E := calc
    _ = q * m + (t * e + u * e / k) := by rw [raw, ratio, shared]
    _ = _ := by rw [← batches]; dsimp only [P, E]; ring
  have fullRoom : k ≤ P := (Nat.le_mul_of_pos_right k mp).trans (Nat.le_add_right _ _)
  have lastRoom : u ≤ E := (Nat.le_mul_of_pos_right u mp).trans (Nat.le_add_right _ _)
  have columns : t * (P - k) + (E - u) + q = r := calc
    _ = t * ((P - k) + k) + ((E - u) + u) := by rw [← batches]; ring
    _ = _ := by rw [Nat.sub_add_cancel fullRoom, Nat.sub_add_cancel lastRoom, ← marks]
  have align : H * e = k * s := calc
    _ = k * (g * e) := by rw [← hg]; ring
    _ = _ := by rw [sg]
  have perfect : H * P = k * D := calc
    _ = k * (H * m) + H * e := by dsimp only [P]; ring
    _ = k * (H * m + s) := by rw [align]; ring
    _ = _ := by rw [dimension]
  have capacity : q * D = t * (H * P) + u * D := by rw [← batches, perfect]; ring
  have used : H * r = t * (H * P) + H * E := by rw [marks]; ring
  have sharedMarks : r - q * m = q * s / H := by rw [raw, Nat.add_sub_cancel_left]
  exact ⟨kp, ek, batches.symm, tail, sharedMarks, marks, by omega, perfect, by omega, by omega⟩

private theorem sum_one_more (t x y : ℕ) :
    (∑ i : Fin (t + 1), Fin.cases y (fun _ : Fin t => x) i) = t * x + y := by
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

theorem weighted_stack_iff {K A B S G W : Type*} [Field K] [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (label : G → S) (weights : Matrix W G K) (x : S → A → K) (y : S → B → K)
    (M : Matrix ((G × (S ⊕ (A ⊕ B))) ⊕ (W × (A × B))) (G × (A × B)) K)
    (entry : ∀ row col, M row col = row.elim
      (fun ge => if col.1=ge.1 then ge.2.elim
        (fun s => x s col.2.1*y s col.2.2)
        (Sum.elim (fun i => if col.2.1=i then y (label ge.1) col.2.2 else 0)
          (fun j => if col.2.2=j then x (label ge.1) col.2.1 else 0)) else 0)
      (fun wij => if col.2=wij.2 then weights wij.1 col.1 else 0)) :
    Function.Injective M.mulVec ↔
      ∀ H : G → A × B → K, (∀ g s, ∑ ij : A × B, (x s ij.1*y s ij.2)*H g ij=0) →
        (∀ g i, ∑ j, y (label g) j*H g (i,j)=0) →
        (∀ g j, ∑ i, x (label g) i*H g (i,j)=0) → (∀ w, ∑ g, weights w g • H g=0) → H=0 := by
  classical
  have outer (H : G → A × B → K) (g : G) (s : S) :
      M.mulVec (Function.uncurry H) (.inl (g,.inl s)) = ∑ ij, (x s ij.1*y s ij.2)*H g ij := by
    change (∑ z : G × (A × B), M (.inl (g,.inl s)) z*H z.1 z.2) = _
    rw [Fintype.sum_prod_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
  have row₁ (H : G → A × B → K) (g : G) (i : A) :
      M.mulVec (Function.uncurry H) (.inl (g,.inr (.inl i))) = ∑ j, y (label g) j*H g (i,j) := by
    change (∑ z : G × (A × B), M (.inl (g,.inr (.inl i))) z*H z.1 z.2) = _
    simp [Fintype.sum_prod_type,entry,ite_mul,Finset.sum_ite_eq']
  have col₁ (H : G → A × B → K) (g : G) (j : B) :
      M.mulVec (Function.uncurry H) (.inl (g,.inr (.inr j))) = ∑ i, x (label g) i*H g (i,j) := by
    change (∑ z : G × (A × B), M (.inl (g,.inr (.inr j))) z*H z.1 z.2) = _
    simp [Fintype.sum_prod_type,entry,ite_mul,Finset.sum_ite_eq']
  have total (H : G → A × B → K) (w : W) (ij : A × B) :
      M.mulVec (Function.uncurry H) (.inr (w,ij)) = (∑ g, weights w g • H g) ij := by
    change (∑ z : G × (A × B), M (.inr (w,ij)) z*H z.1 z.2) = _
    rw [Fintype.sum_prod_type]
    simp [entry,ite_mul,Finset.sum_apply,Finset.sum_ite_eq',Pi.smul_apply,smul_eq_mul]
  constructor
  · intro inject H hp hx hy hz
    have ker : M.mulVec (Function.uncurry H)=0 := by
      funext z
      rcases z with ⟨g,s|i|j⟩|⟨w,ij⟩
      · exact (outer H g s).trans (hp g s)
      · exact (row₁ H g i).trans (hx g i)
      · exact (col₁ H g j).trans (hy g j)
      · exact (total H w ij).trans (congrFun (hz w) ij)
    have he := inject (ker.trans (Matrix.mulVec_zero M).symm)
    exact funext fun g => funext fun ij => congrFun he (g,ij)
  · intro hs
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H : G → A × B → K := Function.curry f
    have eq : M.mulVec (Function.uncurry H) = 0 := hf
    have van := hs H (fun g s => (outer H g s).symm.trans (congrFun eq _))
      (fun g i => (row₁ H g i).symm.trans (congrFun eq _))
      (fun g j => (col₁ H g j).symm.trans (congrFun eq _))
      (fun w => funext fun ij => (total H w ij).symm.trans (congrFun eq _))
    exact funext fun z => congrFun (congrFun van z.1) z.2

theorem common_weighted_shapes {A B P I : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype I]
    {J W : I → Type*} [∀ i,Fintype (J i)] [∀ i,Fintype (W i)]
    (weights : ∀ i,Matrix (W i) (J i) ℂ)
    (one : ∀ i, ∃ first : J i ↪ P, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ,
      (∀ F : J i → A × B → ℂ,
      (∀ t s, ∑ ij : A × B, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((first) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((first) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (weights i) rowIndex t • F t=0) → F=0)) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ i, ∀ e : J i ↪ P,
      (∀ F : J i → A × B → ℂ,
      (∀ t s, ∑ ij : A × B, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((e) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((e) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (weights i) rowIndex t • F t=0) → F=0) := by
  classical
  let V := P × (A ⊕ B)
  let G := (i : I) × (J i ↪ P)
  let Row (g : G) := (J g.1 × (P ⊕ (A ⊕ B))) ⊕ (W g.1 × (A × B))
  let Col (g : G) := J g.1 × (A × B)
  let M (g : G) : Matrix (Row g) (Col g) (MvPolynomial V ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (g.2 te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (g.2 te.1,.inl col.2.1) else 0)) else 0)
    (fun wij => if col.2=wij.2 then C (weights g.1 wij.1 col.1) else 0)
  have action (g : G) (p : V → ℂ) : Function.Injective ((M g).map (eval p)).mulVec ↔
      (∀ F : J g.1 → A × B → ℂ,
      (∀ t s, ∑ ij : A × B, ((fun (s : P) (i : A) => p (s,.inl i)) s ij.1 * (fun (s : P) (j : B) => p (s,.inr j)) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (fun (s : P) (j : B) => p (s,.inr j)) ((g.2) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (fun (s : P) (i : A) => p (s,.inl i)) ((g.2) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (weights g.1) rowIndex t • F t=0) → F=0) := by
    apply weighted_stack_iff g.2 (weights g.1)
      (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j))
    intro row col
    change eval p (M g row col) = _
    rcases row with ⟨t,s|i|j⟩|⟨w,ij⟩ <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [M,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [M,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [M,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [M,he]
  have each (g : G) : ∃ p : V → ℂ, Function.Injective ((M g).map (eval p)).mulVec := by
    obtain ⟨first,x,y,good⟩ := one g.1
    obtain ⟨σ,perm⟩ := LastSliceBatch.permutation_of_markings g.2 first
    let p (v : V) := v.2.elim (x (σ v.1)) (y (σ v.1))
    refine ⟨p,(action g p).mpr ?_⟩
    intro H outer row col
    apply good H
    · intro t s
      obtain ⟨s,rfl⟩ := σ.surjective s
      exact outer t s
    · simpa only [p,Sum.elim_inr,perm] using row
    · simpa only [p,Sum.elim_inl,perm] using col
  obtain ⟨p,all⟩ := LastSliceBatch.common_injective (U:=Row) (W:=Col) M each
  exact ⟨fun s i => p (s,.inl i),fun s j => p (s,.inr j),fun i e => (action ⟨i,e⟩ p).mp (all ⟨i,e⟩)⟩

theorem block_weighted_sum {K I E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] [DecidableEq I] {J W : I → Type*} [∀ i,Fintype (J i)]
    (A : ∀ i,Matrix (W i) (J i) K) (F : Sigma J → E) (i : I) (w : W i) :
    (∑ t : Sigma J,(Matrix.blockDiagonal' A) ⟨i,w⟩ t • F t) =
    ∑ j : J i,A i w j • F ⟨i,j⟩ := by
  classical
  rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Fintype.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j diff
    exact Finset.sum_eq_zero fun t _ => by rw [Matrix.blockDiagonal'_apply_ne _ _ _ diff.symm,zero_smul]

/-- Independently full-row-rank weights retain all their rows in the direct sum. -/
theorem block_surjective {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    {J W : I → Type*} [∀ i,Fintype (J i)] [∀ i,Fintype (W i)]
    (A : ∀ i,Matrix (W i) (J i) K) (onto : ∀ i,Function.Surjective (A i).mulVec) :
    Function.Surjective (Matrix.blockDiagonal' A).mulVec := by
  classical
  choose R right using fun i => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (onto i)
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨Matrix.blockDiagonal' R,?_⟩
  rw [← Matrix.blockDiagonal'_mul]
  simp_rw [right]
  exact Matrix.blockDiagonal'_one

private theorem combine {a b r q : ℕ} {I : Type*} [Fintype I] {J W : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, Fintype (W i)] (points : (∑ i, Fintype.card (J i))=r)
    (rows : (∑ i, Fintype.card (W i))=q)
    (one : ∀ i, ∃ A : Matrix (W i) (J i) ℂ, Function.Surjective A.mulVec ∧
    ∃ mark : (J i) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    (∀ F : J i → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((mark) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((mark) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0)) : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
  ∃ A : Matrix (Fin (q)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
    (∀ F : Fin r → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((fun i : Fin r => i) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((fun i : Fin r => i) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0) := by
  classical
  choose weights onto localCfg using one
  have cp : Fintype.card (Sigma J)=r := by simpa only [Fintype.card_sigma] using points
  have cw : Fintype.card (Sigma W)=q := by simpa only [Fintype.card_sigma] using rows
  let e : Sigma J ≃ Fin r := (Fintype.equivFin (Sigma J)).trans (finCongr cp)
  let f : Sigma W ≃ Fin q := (Fintype.equivFin (Sigma W)).trans (finCongr cw)
  let diagonal := Matrix.blockDiagonal' weights
  let A : Matrix (Fin q) (Fin r) ℂ := diagonal.submatrix f.symm e.symm
  obtain ⟨x,y,all⟩ := common_weighted_shapes weights localCfg
  have surj : Function.Surjective A.mulVec := by
    intro v
    obtain ⟨w,hit⟩ := block_surjective weights onto (v ∘ f)
    refine ⟨w ∘ e.symm,?_⟩
    funext g
    have eq := congrFun hit (f.symm g)
    change (∑ t, diagonal (f.symm g) t * w t) = v (f (f.symm g)) at eq
    change (∑ t : Fin r, diagonal (f.symm g) (e.symm t) * w (e.symm t)) = v g
    exact (e.symm.sum_comp (fun t => diagonal (f.symm g) t * w t)).trans
      (by simpa only [Equiv.apply_symm_apply] using eq)
  refine ⟨x,y,A,surj,?_⟩
  intro F outer row col total
  have cut (i : I) : (fun j : J i => F (e ⟨i,j⟩))=0 := by
    let mark := (Function.Embedding.sigmaMk i).trans e.toEmbedding
    apply all i mark
    · exact fun j s => outer (e ⟨i,j⟩) s
    · exact fun j l => row (e ⟨i,j⟩) l
    · exact fun j l => col (e ⟨i,j⟩) l
    · intro w
      have global := (e.sum_comp (fun j => A (f ⟨i,w⟩) j • F j)).trans (total _)
      have eq : (∑ j : Sigma J, diagonal ⟨i,w⟩ j • F (e j))=0 := by
        simpa only [A, Matrix.submatrix_apply, Equiv.symm_apply_apply] using global
      exact (block_weighted_sum weights (fun j => F (e j)) i w).symm.trans eq
  funext t
  obtain ⟨⟨i,j⟩,rfl⟩:=e.surjective t
  simpa only [Pi.zero_apply] using congrFun (cut i) j

private theorem smaller_templates {q t k u P E r : ℕ} (kp : 0 < k) (proper : k < q)
    (rows : q=k*t+u) (tailRows : u<k) (kpnt : k≤P) (upnt : u≤E)
    (marks : r=t*P+E) : P<r ∧ E<r := by
  have tp : 0<t := by
    by_contra! z
    rw [show t=0 by omega,Nat.mul_zero,Nat.zero_add] at rows
    omega
  have product := Nat.mul_pos tp (kp.trans_le kpnt)
  refine ⟨?_,by omega⟩
  by_cases singleton : t=1
  · subst t
    simp only [Nat.mul_one,Nat.one_mul] at rows marks
    omega
  · have bound:=Nat.mul_le_mul_right P (show 2≤t by omega)
    omega

private theorem two_shapes {a b r q t k u P E : ℕ}
    (points : r=t*P+E) (rows : q=k*t+u)
    (full : ∃ A : Matrix (Fin k) (Fin P) ℂ, Function.Surjective A.mulVec ∧
    ∃ mark : (Fin P) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    (∀ F : Fin P → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((mark) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((mark) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0)) (tail : ∃ A : Matrix (Fin u) (Fin E) ℂ, Function.Surjective A.mulVec ∧
    ∃ mark : (Fin E) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    (∀ F : Fin E → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((mark) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((mark) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0)) : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
  ∃ A : Matrix (Fin (q)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
    (∀ F : Fin r → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((fun i : Fin r => i) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((fun i : Fin r => i) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0) := by
  let n : Fin (t+1) → ℕ := Fin.cases E (fun _ : Fin t => P)
  let d : Fin (t+1) → ℕ := Fin.cases u (fun _ : Fin t => k)
  apply combine (I:=Fin (t+1)) (J:=fun i => Fin (n i)) (W:=fun i => Fin (d i))
  · simpa only [Fintype.card_fin,n,sum_one_more] using points.symm
  · simpa only [Fintype.card_fin,d,sum_one_more,Nat.mul_comm t k] using rows.symm
  · intro i
    exact Fin.cases (motive:=fun j => ∃ A : Matrix (Fin (d j)) (Fin (n j)) ℂ, Function.Surjective A.mulVec ∧
    ∃ mark : (Fin (n j)) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    (∀ F : Fin (n j) → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((mark) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((mark) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0)) tail (fun _ => full) i

theorem dimension_budget {a b n h r : ℕ} (ha : 2≤a) (hb : 2≤b) (hh : 0<h)
    (level : r+h=(a-1)*(b-1)+1) (count : a*b*n ⌈/⌉ (a+b+n-2)=r) :
    let D := a+b-2+h
    a*b=r+D ∧ n≤r ∧ h*r≤(r-n)*D := by
  intro D
  have eq : r+D=a*b := by
    obtain ⟨x,rfl⟩ : ∃ x,a=x+2 := ⟨a-2,by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y,b=y+2 := ⟨b-2,by omega⟩
    simp only [show x+2-1=x+1 by omega,show y+2-1=y+1 by omega] at level
    dsimp only [D]
    rw [show x+2+(y+2)-2=x+y+2 by omega]
    nlinarith only [level]
  have factor := congrArg (fun z : ℕ => z*n) eq
  have mass := (ceilDiv_le_iff_le_mul (by omega : 0<a+b+n-2)).mp count.le
  rw [show a+b+n-2=(a+b-2)+n by omega] at mass
  have weighted : n*D≤r*(a+b-2) := by nlinarith only [factor,mass]
  have nd : n≤r := Nat.le_of_mul_le_mul_right
    (weighted.trans (Nat.mul_le_mul_left r (show a+b-2≤D by dsimp only [D]; omega)))
    (by dsimp only [D]; omega : 0<D)
  refine ⟨eq.symm,nd,?_⟩
  have totals := congrArg (fun z : ℕ => z*D) (Nat.sub_add_cancel nd)
  have pieces : r*D = r*(a+b-2)+r*h := Nat.mul_add _ _ _
  nlinarith only [weighted,totals,pieces]

end FriedlandProperTemplates

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R1

/-- Tight endpoints with a proper repeated template. Only one full packet and
one remainder packet of matrix normals need local interpolation witnesses. -/
def H1 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let N:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let H:=(a-1)*(b-1)+1-r
    b ≤ N → a*b*N ⌈/⌉ (a+b+N-2)=r →
    let pencil (i j w : ℕ) := ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ i ∧ m ≤ j ∧ m ≤ r ∧ 2*(i*j-r) ≤ m*(i+j-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(3 ≤ H ∧ H+2 ≤ S ∧ r ≤ (r-N)*(1+S/H)) →
    let q:=r-N
    let D:=a*b-r
    let m:=D/H
    let s:=D%H
    let g:=H.gcd s
    let k:=H/g
    let e:=s/g
    q*D-H*r < H → k < q →
    let u:=q%k
    ∀ M K : ℕ, M < r → ((M=k*m+e ∧ K=k) ∨ (M=u*m+u*e/k ∧ K=u)) →
    ∃ A : Matrix (Fin K) (Fin M) ℂ, Function.Surjective A.mulVec ∧
    ∃ mark : (Fin M) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    (∀ F : Fin M → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((mark) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((mark) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0)

/-- Weighted interpolation outside the tight, genuinely decomposable regime. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let N:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let H:=(a-1)*(b-1)+1-r
    b ≤ N → a*b*N ⌈/⌉ (a+b+N-2)=r →
    let pencil (i j w : ℕ) := ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ i ∧ m ≤ j ∧ m ≤ r ∧ 2*(i*j-r) ≤ m*(i+j-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(3 ≤ H ∧ H+2 ≤ S ∧ r ≤ (r-N)*(1+S/H)) →
    let q:=r-N
    let D:=a*b-r
    let s:=D%H
    let g:=H.gcd s
    let k:=H/g
    H ≤ q*D-H*r ∨ q ≤ k →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
  ∃ A : Matrix (Fin (q)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
    (∀ F : Fin r → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, ((x) s ij.1 * (y) s ij.2) * F t ij=0) →
      (∀ t i, ∑ j, (y) ((fun i : Fin r => i) t) j * F t (i,j)=0) →
      (∀ t j, ∑ i, (x) ((fun i : Fin r => i) t) i * F t (i,j)=0) →
      (∀ rowIndex, ∑ t, (A) rowIndex t • F t=0) → F=0)

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2.H2 := by
  intro small other a b r first ab pos strict S N H bc count pencil excluded ordinary
  let q:=r-N
  let D:=a*b-r
  let m:=D/H
  let s:=D%H
  let g:=H.gcd s
  let k:=H/g
  let e:=s/g
  let t:=q/k
  let u:=q%k
  let P:=k*m+e
  let E:=u*m+u*e/k
  have hp : 0 < H := by dsimp only [H];omega
  have level : r+H=(a-1)*(b-1)+1 := by dsimp only [H];omega
  obtain ⟨abEq,nr,funds⟩ := FriedlandProperTemplates.dimension_budget (by omega : 2≤a)
    (by omega : 2≤b) hp level count
  change a*b=r+(S+H) at abEq
  have den : D=S+H := by dsimp only [D];omega
  have cap : H*r≤q*D := by rw [den];exact funds
  have qp : 0 < q := by
    by_contra! z;rw [show q=0 by omega,Nat.zero_mul] at cap
    have nz:=Nat.mul_pos hp pos
    omega
  by_cases proper : q*D-H*r < H ∧ k < q
  · obtain ⟨kp,_,rows,tailRows,_,pts,_⟩ := FriedlandProperTemplates.schedule H D q r hp qp (Nat.sub_le r N) cap proper.1
    change q=k*t+u at rows
    change r=t*P+E at pts
    have mp : 1 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by rw [den,Nat.one_mul];omega)
    have fullRoom : k≤P := (Nat.le_mul_of_pos_right k mp).trans (Nat.le_add_right _ _)
    have lastRoom : u≤E := (Nat.le_mul_of_pos_right u mp).trans (Nat.le_add_right _ _)
    have both := FriedlandProperTemplates.smaller_templates kp proper.2 rows tailRows fullRoom lastRoom pts
    have packet := small a b r first ab pos strict bc count excluded ordinary proper.1 proper.2
    exact FriedlandProperTemplates.two_shapes (a:=a) (b:=b) (q:=q) pts rows
      (packet P k both.1 (Or.inl ⟨rfl,rfl⟩)) (packet E u both.2 (Or.inr ⟨rfl,rfl⟩))
  · have outside : H ≤ q*D-H*r ∨ q ≤ k := by clear * - proper;omega
    exact other a b r first ab pos strict bc count excluded ordinary outside

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R1
