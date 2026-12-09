import RaisedSwitchedIncidence

/-! Perfect pure squares with up to five additional vertices.
The distinguished block has a cyclic set of exceptions of the prescribed size. -/

namespace FriedlandRaisedDonors.PositiveSurplus

open FriedlandPeriodCore.CriticalAugmented Polynomial
open scoped BigOperators

private abbrev Head (f e : ℕ) := Fin (f+e+1)
private abbrev Cell (l f e : ℕ) := (Fin l × Fin f) ⊕ (Head f e ⊕ Fin f)

private def shift {f e : ℕ} (u : Fin (e+1)) : Head f e := ⟨u.val,by omega⟩

private def forward {f e : ℕ} (i : Head f e) : Fin (e+1) ↪ Head f e :=
  ⟨fun k => i+shift k,fun u v eq => by
    have h : shift (f:=f) u=shift (f:=f) v := add_left_cancel eq
    exact Fin.ext (congrArg (Fin.val : Head f e → ℕ) h)⟩

private def backward {f e : ℕ} (i : Head f e) : Fin (e+1) ↪ Head f e :=
  ⟨fun k => i-shift k,fun u v eq => by
    have h : shift (f:=f) u=shift (f:=f) v := sub_right_inj.mp eq
    exact Fin.ext (congrArg (Fin.val : Head f e → ℕ) h)⟩

private def excluded {f e : ℕ} (i : Head f e) : Finset (Head f e) := Finset.univ.map (forward i)
private def excludedRow {f e : ℕ} (i : Head f e) : Finset (Head f e) := Finset.univ.map (backward i)

private theorem incidence {f e : ℕ} (i j : Head f e) : i∈excluded j ↔ j∈excludedRow i := by
  constructor
  · rintro h
    obtain ⟨u,_,val⟩:=Finset.mem_map.mp h
    refine Finset.mem_map.mpr ⟨u,Finset.mem_univ _,?_⟩
    change j+shift u=i at val
    change i-shift u=j
    rw [←val,add_sub_cancel_right]
  · rintro h
    obtain ⟨u,_,val⟩:=Finset.mem_map.mp h
    refine Finset.mem_map.mpr ⟨u,Finset.mem_univ _,?_⟩
    change i-shift u=j at val
    change j+shift u=i
    rw [←val,sub_add_cancel]

private def ordinary {l f e : ℕ} (g : Fin l) : Fin f ↪ Cell l f e :=
  ⟨fun j => .inl (g,j),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩
private def single {l f e : ℕ} : Head f e ↪ Cell l f e :=
  ⟨fun i => .inr (.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
private def bulk {l f e : ℕ} : Fin f ↪ Cell l f e :=
  ⟨fun i => .inr (.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩

@[simp] private theorem ordinary_apply {l f e : ℕ} (g : Fin l) (j : Fin f) :
    ordinary g j = (Sum.inl (g,j) : Cell l f e) := rfl
@[simp] private theorem single_apply {l f e : ℕ} (i : Head f e) :
    single i = (Sum.inr (.inl i) : Cell l f e) := rfl
@[simp] private theorem bulk_apply {l f e : ℕ} (i : Fin f) :
    bulk i = (Sum.inr (.inr i) : Cell l f e) := rfl

private def groupSet {l f e : ℕ} (g : Fin l) : Finset (Cell l f e) := Finset.univ.map (ordinary g)
private def others {l f e : ℕ} (i : Head f e) : Finset (Cell l f e) := (excluded i)ᶜ.map single
private def othersRow {l f e : ℕ} (i : Head f e) : Finset (Cell l f e) := (excludedRow i)ᶜ.map single
private def bulkSet (l f e : ℕ) : Finset (Cell l f e) := Finset.univ.map bulk

private def groupId {l f e : ℕ} : Cell l f e → ℂ
  | .inl (i,_) => (i.val:ℂ)+1
  | .inr _ => 0
private def spec {l f e : ℕ} : Cell l f e → ℂ
  | .inl _ => 0
  | .inr _ => 1
private def headFlag {l f e : ℕ} : Cell l f e → ℂ
  | .inr (.inl _) => 1
  | _ => 0
private def tailFlag {l f e : ℕ} : Cell l f e → ℂ
  | .inr (.inr _) => 1
  | _ => 0
private def node {f e : ℕ} (i : Head f e) : ℂ := (i.val:ℂ)+1
private def ix {l f e : ℕ} : Cell l f e → ℂ
  | .inr (.inl i) => node i
  | _ => 0

private noncomputable def rootPoly {f e : ℕ} (j : Head f e) : ℂ[X] :=
  ∏ u ∈ excluded j, (X-C (node u))
private noncomputable def columnPoly {f e : ℕ} (j : Head f e) : ℂ[X] :=
  X^(5-(e+1)) * rootPoly j

private theorem eval_root_iff {f e : ℕ} (i j : Head f e) :
    (columnPoly j).eval (node i)=0 ↔ i∈excluded j := by
  classical
  have pos : node i ≠ 0 := by dsimp [node]; exact_mod_cast (show i.val+1≠0 by omega)
  simp only [columnPoly,rootPoly,eval_mul,eval_pow,eval_X,eval_prod,eval_sub,eval_C,
    mul_eq_zero,pow_ne_zero _ pos,false_or,Finset.prod_eq_zero_iff,sub_eq_zero]
  constructor
  · rintro ⟨u,hu,eq⟩
    have same : i=u := Fin.ext (by exact_mod_cast (add_right_cancel eq : (i.val:ℂ)=u.val))
    rwa [same]
  · intro member
    exact ⟨i,member,rfl⟩

private theorem degree {f e : ℕ} (j : Head f e) (room : e+1≤5) : (columnPoly j).natDegree=5 := by
  have mon : (rootPoly j).Monic := monic_prod_X_sub_C _ _
  rw [columnPoly,natDegree_mul (pow_ne_zero _ X_ne_zero) mon.ne_zero,natDegree_X_pow]
  simp only [rootPoly,natDegree_finsetProd_X_sub_C_eq_card,excluded,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  omega

private noncomputable def coeff {l f e : ℕ} : Cell l f e → ℕ → ℂ
  | .inr (.inl j), n => (columnPoly j).coeff n
  | _, _ => 0
private noncomputable def value {l f e : ℕ} : Cell l f e → ℂ → ℂ
  | .inr (.inl j), x => (columnPoly j).eval x
  | _, _ => 0

private theorem value_sum {l f e : ℕ} (room : e+1≤5) (j : Cell l f e) (x : ℂ) :
    value j x=(spec j-tailFlag j)*x^5+coeff j 0+coeff j 1*x+coeff j 2*x^2+
      coeff j 3*x^3+coeff j 4*x^4 := by
  rcases j with ⟨w,v⟩ | (j|v)
  · simp [value,spec,tailFlag,coeff]
  · have mon : (columnPoly j).Monic := (monic_X.pow _).mul (monic_prod_X_sub_C _ _)
    have h := FriedlandShiftedSquare.eval_monic 5 (columnPoly j) (degree j room) mon x
    simp [Fin.sum_univ_succ] at h
    simp only [value,spec,tailFlag,coeff,sub_zero,one_mul]
    linear_combination h
  · simp [value,spec,tailFlag,coeff]

private def rowZ {l f e : ℕ} (i : Cell l f e) : Fin 8 → ℂ :=
  let h:=headFlag i
  let x:=ix i
  ![0,-spec i+h*x^5,tailFlag i-h*x^5,h,h*x,h*x^2,h*x^3,h*x^4]
private def rowG {l f e : ℕ} (i : Cell l f e) : Fin 8 → ℂ :=
  ![groupId i,spec i,0,0,0,0,0,0]
private noncomputable def col {l f e : ℕ} (j : Cell l f e) : Fin 8 → ℂ :=
  ![1,spec j,tailFlag j,coeff j 0,coeff j 1,coeff j 2,coeff j 3,coeff j 4]

/-- The cyclic head polynomial has degree at most five. Its leading
coefficient is supplied by the difference of the special and bulk flags. -/
theorem positive (l f e : ℕ) (room : e+1≤5) :
    let w:=(l+2)*f+(e+1)
    Aug 10 w w 0 0 (w+f) (9*w-f) := by
  intro w
  classical
  have size : Fintype.card (Cell l f e)=w := by
    simp only [Cell,Head,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [w];ring
  have fits : f≤Fintype.card (Cell l f e) := by
    simp only [Cell,Head,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega
  have countGroup (o : Fin l) : (groupSet (f:=f) (e:=e) o).card=f := by simp [groupSet]
  have countOther (i : Head f e) : (others (l:=l) i).card=f := by
    simp [others,Finset.card_compl,excluded,Head]
  have countRow (i : Head f e) : (othersRow (l:=l) i).card=f := by
    simp [othersRow,Finset.card_compl,excludedRow,Head]
  have countBulk : (bulkSet l f e).card=f := by simp [bulkSet]
  have pos (o : Fin l) : (o.val:ℂ)+1≠0 := by exact_mod_cast (show o.val+1≠0 by omega)
  have kill (z g : Cell l f e→Cell l f e→ℂ)
      (plane : ∀ i j, (1+∑ h, col j h*rowZ i h)*z i j+(-groupId j+∑ h, col j h*rowG i h)*g i j=0)
      (clearZ : ∀ (j : Cell l f e) (S : Finset (Cell l f e)), S.card≤Fintype.card (Cell l f e)-f →
          (∀ i,i∉S → z i j=0) → ∀ i,z i j=0)
      (clearG : ∀ (i : Cell l f e) (S : Finset (Cell l f e)), S.card≤f →
          (∀ j,j∉S → g i j=0) → ∀ j,g i j=0) :
      (∀ i j,z i j=0) ∧ (∀ i j,g i j=0) := by
    have rule (i j : Cell l f e) :
        (1-spec i*spec j+tailFlag i*tailFlag j+headFlag i*value j (ix i))*z i j+
        (groupId i-groupId j+spec i*spec j)*g i j=0 := by
      have v:=plane i j
      simp [col,rowZ,rowG,Fin.sum_univ_succ] at v
      rw [value_sum room]
      linear_combination v
    have ordinaryZ (o : Fin l) (t : Fin f) (i : Cell l f e) : z i (.inl (o,t))=0 := by
      apply clearZ (.inl (o,t)) (groupSet o)ᶜ (by rw [Finset.card_compl,countGroup]) _ i
      intro v h
      have inside : v∈groupSet o := by simpa only [Finset.mem_compl,not_not] using h
      obtain ⟨q,_,rfl⟩:=Finset.mem_map.mp inside
      simpa [spec,groupId,headFlag,tailFlag,value] using rule (.inl (o,q)) (.inl (o,t))
    have specialOrdinary (i : Head f e ⊕ Fin f) (o : Fin l) (t : Fin f) : g (.inr i) (.inl (o,t))=0 := by
      have v:=rule (.inr i) (.inl (o,t))
      rw [ordinaryZ] at v
      simp only [groupId,spec,mul_zero,add_zero,zero_sub,zero_add] at v
      exact (mul_eq_zero.mp v).resolve_left (neg_ne_zero.mpr (pos o))
    have singleG (i : Head f e) (j : Cell l f e) : g (.inr (.inl i)) j=0 := by
      apply clearG (.inr (.inl i)) (othersRow i) (countRow i).le _ j
      intro u outside
      rcases u with ⟨o,t⟩ | (u|u)
      · exact specialOrdinary (.inl i) o t
      · have mem : u∈excludedRow i := by
          by_contra absent
          exact outside (Finset.mem_map.mpr ⟨u,Finset.mem_compl.mpr absent,rfl⟩)
        have zero := (eval_root_iff i u).mpr ((incidence i u).mpr mem)
        simpa [groupId,spec,headFlag,tailFlag,ix,value,zero] using rule (.inr (.inl i)) (.inr (.inl u))
      · simpa [groupId,spec,headFlag,tailFlag,value] using rule (.inr (.inl i)) (.inr (.inr u))
    have bulkG (i : Fin f) (j : Cell l f e) : g (.inr (.inr i)) j=0 := by
      apply clearG (.inr (.inr i)) (bulkSet l f e) countBulk.le _ j
      intro u outside
      rcases u with ⟨o,t⟩ | (u|u)
      · exact specialOrdinary (.inr i) o t
      · simpa [groupId,spec,headFlag,tailFlag] using rule (.inr (.inr i)) (.inr (.inl u))
      · exact False.elim (outside (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩))
    have allZ (i j : Cell l f e) : z i j=0 := by
      rcases j with ⟨o,t⟩|(j|j)
      · exact ordinaryZ o t i
      · apply clearZ (.inr (.inl j)) (others j)ᶜ (by rw [Finset.card_compl,countOther]) _ i
        intro a outside
        have inside : a∈others j := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp inside
        have nz := (eval_root_iff u j).not.mpr (Finset.mem_compl.mp hu)
        have h:=rule (.inr (.inl u)) (.inr (.inl j))
        rw [singleG] at h
        simp only [groupId,spec,headFlag,tailFlag,ix,value,one_mul,mul_one,mul_zero,add_zero,
          sub_self,zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left nz
      · apply clearZ (.inr (.inr j)) (bulkSet l f e)ᶜ (by rw [Finset.card_compl,countBulk]) _ i
        intro a outside
        have inside : a∈bulkSet l f e := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp inside
        have eq:=rule (.inr (.inr u)) (.inr (.inr j))
        rw [bulkG] at eq
        simpa [groupId,spec,headFlag,tailFlag] using eq
    refine ⟨allZ,?_⟩
    rintro (⟨o,t⟩|(i|i)) j
    · apply clearG (.inl (o,t)) (groupSet o) (countGroup o).le _ j
      intro u outside
      rcases u with ⟨p,x⟩ | u
      · have diff : o≠p := by
          intro eq;subst p;exact outside (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩)
        have eq:=rule (.inl (o,t)) (.inl (p,x));rw [allZ] at eq
        have nz : (o.val:ℂ)+1-((p.val:ℂ)+1)≠0 := sub_ne_zero.mpr (by
          intro h; exact diff (Fin.ext (by exact_mod_cast add_right_cancel h)))
        simp only [groupId,spec,mul_zero,add_zero,zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left nz
      · have eq:=rule (.inl (o,t)) (.inr u);rw [allZ] at eq
        simp only [groupId,spec,mul_zero,zero_mul,sub_zero,add_zero,zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left (pos o)
    · exact singleG i j
    · exact bulkG i j
  have proof:=switched_span 8 f f fits rowZ rowG col (fun _=>1) (fun j=>-groupId j) kill
  rwa [size] at proof

end FriedlandRaisedDonors.PositiveSurplus

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented

/-- A perfect square with any positive surplus through five. -/
theorem positive_square_small (l f d : ℕ) (pos : 0<d) (room : d≤5) :
    let w:=(l+2)*f+d
    Aug 10 w w 0 0 (w+f) (9*w-f) := by
  cases d with
  | zero => omega
  | succ e => exact PositiveSurplus.positive l f e room

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.positive_square_small
