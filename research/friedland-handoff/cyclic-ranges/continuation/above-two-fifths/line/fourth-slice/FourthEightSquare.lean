import FourthHeadDesign
import FriedlandRaisedGrid

/-! Perfect surplus-eight squares from labelled exceptions in the distinguished block. -/

namespace FriedlandFourthSquare

open FriedlandPeriodCore.CriticalAugmented FriedlandEightLabels FriedlandRaisedDonors Polynomial
open scoped BigOperators

private abbrev Cell (l f : ℕ) (H : Type) := (Fin l × Fin f) ⊕ (H ⊕ Fin f)

private def ordinary {l f : ℕ} {H : Type} (g : Fin l) : Fin f ↪ Cell l f H :=
  ⟨fun j => .inl (g,j),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩
private def single {l f : ℕ} {H : Type} : H ↪ Cell l f H :=
  ⟨fun i => .inr (.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
private def bulk {l f : ℕ} {H : Type} : Fin f ↪ Cell l f H :=
  ⟨fun i => .inr (.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩

@[simp] private theorem ordinary_apply {l f : ℕ} {H : Type} (g : Fin l) (j : Fin f) :
    ordinary g j = (Sum.inl (g,j) : Cell l f H) := rfl
@[simp] private theorem single_apply {l f : ℕ} {H : Type} (i : H) :
    single i = (Sum.inr (.inl i) : Cell l f H) := rfl
@[simp] private theorem bulk_apply {l f : ℕ} {H : Type} (i : Fin f) :
    bulk i = (Sum.inr (.inr i) : Cell l f H) := rfl

private def groupSet {l f : ℕ} {H : Type} (g : Fin l) : Finset (Cell l f H) := Finset.univ.map (ordinary g)
private def others {l f : ℕ} {H L : Type} [Fintype H] [DecidableEq H]
    (d : Design H L) (i : H) : Finset (Cell l f H) := (d.excluded i)ᶜ.map single
private def othersRow {l f : ℕ} {H L : Type} [Fintype H] [DecidableEq H]
    (d : Design H L) (i : H) : Finset (Cell l f H) := (d.transpose i)ᶜ.map single
private def bulkSet (l f : ℕ) (H : Type) : Finset (Cell l f H) := Finset.univ.map bulk

private def groupId {l f : ℕ} {H : Type} : Cell l f H → ℂ
  | .inl (i,_) => (i.val:ℂ)+1
  | .inr _ => 0
private def spec {l f : ℕ} {H : Type} : Cell l f H → ℂ
  | .inl _ => 0
  | .inr _ => 1
private def headFlag {l f : ℕ} {H : Type} : Cell l f H → ℂ
  | .inr (.inl _) => 1
  | _ => 0
private def tailFlag {l f : ℕ} {H : Type} : Cell l f H → ℂ
  | .inr (.inr _) => 1
  | _ => 0
private noncomputable def label {L : Type} [Fintype L] (u : L) : ℂ :=
  ((Fintype.equivFin L u).val:ℂ)+1

private theorem label_injective {L : Type} [Fintype L] : Function.Injective (label (L:=L)) := by
  intro x y e
  apply (Fintype.equivFin L).injective
  apply Fin.ext
  dsimp only [label] at e
  exact_mod_cast add_right_cancel e

private noncomputable def ix {l f : ℕ} {H L : Type} [Fintype L] (d : Design H L) : Cell l f H → ℂ
  | .inr (.inl i) => label (d.node i)
  | _ => 0

private noncomputable def rootPoly {H L : Type} [Fintype L] (d : Design H L) (j : H) : ℂ[X] :=
  ∏ u ∈ d.roots j, (X-C (label u))
private noncomputable def columnPoly {H L : Type} [Fintype L] (d : Design H L) (j : H) : ℂ[X] :=
  X^(5-(d.roots j).card) * rootPoly d j

private theorem eval_root_iff {H L : Type} [Fintype L] (d : Design H L) (i j : H) :
    (columnPoly d j).eval (label (d.node i))=0 ↔ i∈d.excluded j := by
  classical
  have pos : label (d.node i) ≠ 0 := by
    dsimp [label]
    exact_mod_cast (show (Fintype.equivFin L (d.node i)).val+1≠0 by omega)
  simp only [columnPoly,rootPoly,eval_mul,eval_pow,eval_X,eval_prod,eval_sub,eval_C,
    mul_eq_zero,pow_ne_zero _ pos,false_or,Finset.prod_eq_zero_iff,sub_eq_zero,label_injective.eq_iff]
  rw [← d.classified]
  simp

private theorem degree {H L : Type} [Fintype L] (d : Design H L) (j : H) : (columnPoly d j).natDegree=5 := by
  have mon : (rootPoly d j).Monic := monic_prod_X_sub_C _ _
  rw [columnPoly,natDegree_mul (pow_ne_zero _ X_ne_zero) mon.ne_zero,natDegree_X_pow]
  simp only [rootPoly,natDegree_finsetProd_X_sub_C_eq_card]
  exact Nat.sub_add_cancel (d.degree j)

private noncomputable def coeff {l f : ℕ} {H L : Type} [Fintype L] (d : Design H L) : Cell l f H → ℕ → ℂ
  | .inr (.inl j), n => (columnPoly d j).coeff n
  | _, _ => 0
private noncomputable def value {l f : ℕ} {H L : Type} [Fintype L] (d : Design H L) : Cell l f H → ℂ → ℂ
  | .inr (.inl j), x => (columnPoly d j).eval x
  | _, _ => 0

private theorem value_sum {l f : ℕ} {H L : Type} [Fintype L] (d : Design H L) (j : Cell l f H) (x : ℂ) :
    value d j x=(spec j-tailFlag j)*x^5+coeff d j 0+coeff d j 1*x+coeff d j 2*x^2+
      coeff d j 3*x^3+coeff d j 4*x^4 := by
  rcases j with ⟨w,v⟩ | (j|v)
  · simp [value,spec,tailFlag,coeff]
  · have mon : (columnPoly d j).Monic := (monic_X.pow _).mul (monic_prod_X_sub_C _ _)
    have h := FriedlandShiftedSquare.eval_monic 5 (columnPoly d j) (degree d j) mon x
    simp [Fin.sum_univ_succ] at h
    simp only [value,spec,tailFlag,coeff,sub_zero,one_mul]
    linear_combination h
  · simp [value,spec,tailFlag,coeff]

private noncomputable def rowZ {l f : ℕ} {H L : Type} [Fintype L] (d : Design H L) (i : Cell l f H) : Fin 8 → ℂ :=
  let h:=headFlag i
  let x:=ix d i
  ![0,-spec i+h*x^5,tailFlag i-h*x^5,h,h*x,h*x^2,h*x^3,h*x^4]
private def rowG {l f : ℕ} {H : Type} (i : Cell l f H) : Fin 8 → ℂ :=
  ![groupId i,spec i,0,0,0,0,0,0]
private noncomputable def col {l f : ℕ} {H L : Type} [Fintype L] (d : Design H L) (j : Cell l f H) : Fin 8 → ℂ :=
  ![1,spec j,tailFlag j,coeff d j 0,coeff d j 1,coeff d j 2,coeff d j 3,coeff d j 4]

/-- A labelled regular exception family fits the five polynomial coordinates of the switched plane. -/
private theorem labelled_square {H L : Type} [Fintype H] [DecidableEq H] [Fintype L]
    (l f : ℕ) (d : Design H L) (hcard : Fintype.card H=f+8) :
    let w := (l+2)*f+8
    Aug 10 w w 0 0 (w+f) (9*w-f) := by
  intro w
  classical
  have size : Fintype.card (Cell l f H)=w := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hcard]
    dsimp only [w];ring
  have fits : f≤Fintype.card (Cell l f H) := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hcard];omega
  have countGroup (o : Fin l) : (groupSet (f:=f) (H:=H) o).card=f := by simp [groupSet]
  have countOther (i : H) : (others (l:=l) (f:=f) d i).card=f := by
    simp [others,Finset.card_compl,d.columns,hcard]
  have countRow (i : H) : (othersRow (l:=l) (f:=f) d i).card=f := by
    simp [othersRow,Finset.card_compl,d.rows,hcard]
  have countBulk : (bulkSet l f H).card=f := by simp [bulkSet]
  have pos (o : Fin l) : (o.val:ℂ)+1≠0 := by exact_mod_cast (show o.val+1≠0 by omega)
  have kill (z g : Cell l f H→Cell l f H→ℂ)
      (plane : ∀ i j, (1+∑ h, col d j h*rowZ d i h)*z i j+(-groupId j+∑ h, col d j h*rowG i h)*g i j=0)
      (clearZ : ∀ (j : Cell l f H) (S : Finset (Cell l f H)), S.card≤Fintype.card (Cell l f H)-f →
          (∀ i,i∉S → z i j=0) → ∀ i,z i j=0)
      (clearG : ∀ (i : Cell l f H) (S : Finset (Cell l f H)), S.card≤f →
          (∀ j,j∉S → g i j=0) → ∀ j,g i j=0) :
      (∀ i j,z i j=0) ∧ (∀ i j,g i j=0) := by
    have rule (i j : Cell l f H) :
        (1-spec i*spec j+tailFlag i*tailFlag j+headFlag i*value d j (ix d i))*z i j+
        (groupId i-groupId j+spec i*spec j)*g i j=0 := by
      have v:=plane i j
      simp [col,rowZ,rowG,Fin.sum_univ_succ] at v
      rw [value_sum d]
      linear_combination v
    have ordinaryZ (o : Fin l) (t : Fin f) (i : Cell l f H) : z i (.inl (o,t))=0 := by
      apply clearZ (.inl (o,t)) (groupSet o)ᶜ (by rw [Finset.card_compl,countGroup]) _ i
      intro v h
      have inside : v∈groupSet o := by simpa only [Finset.mem_compl,not_not] using h
      obtain ⟨q,_,rfl⟩:=Finset.mem_map.mp inside
      simpa [spec,groupId,headFlag,tailFlag,value] using rule (.inl (o,q)) (.inl (o,t))
    have specialOrdinary (i : H ⊕ Fin f) (o : Fin l) (t : Fin f) : g (.inr i) (.inl (o,t))=0 := by
      have v:=rule (.inr i) (.inl (o,t))
      rw [ordinaryZ] at v
      simp only [groupId,spec,mul_zero,add_zero,zero_sub,zero_add] at v
      exact (mul_eq_zero.mp v).resolve_left (neg_ne_zero.mpr (pos o))
    have singleG (i : H) (j : Cell l f H) : g (.inr (.inl i)) j=0 := by
      apply clearG (.inr (.inl i)) (othersRow d i) (countRow i).le _ j
      intro u outside
      rcases u with ⟨o,t⟩ | (u|u)
      · exact specialOrdinary (.inl i) o t
      · have mem : u∈d.transpose i := by
          by_contra absent
          exact outside (Finset.mem_map.mpr ⟨u,Finset.mem_compl.mpr absent,rfl⟩)
        have zero := (eval_root_iff d i u).mpr ((d.incidence i u).mpr mem)
        simpa [groupId,spec,headFlag,tailFlag,ix,value,zero] using rule (.inr (.inl i)) (.inr (.inl u))
      · simpa [groupId,spec,headFlag,tailFlag,value] using rule (.inr (.inl i)) (.inr (.inr u))
    have bulkG (i : Fin f) (j : Cell l f H) : g (.inr (.inr i)) j=0 := by
      apply clearG (.inr (.inr i)) (bulkSet l f H) countBulk.le _ j
      intro u outside
      rcases u with ⟨o,t⟩ | (u|u)
      · exact specialOrdinary (.inr i) o t
      · simpa [groupId,spec,headFlag,tailFlag] using rule (.inr (.inr i)) (.inr (.inl u))
      · exact False.elim (outside (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩))
    have allZ (i j : Cell l f H) : z i j=0 := by
      rcases j with ⟨o,t⟩|(j|j)
      · exact ordinaryZ o t i
      · apply clearZ (.inr (.inl j)) (others d j)ᶜ (by rw [Finset.card_compl,countOther]) _ i
        intro a outside
        have inside : a∈others d j := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp inside
        have nz := (eval_root_iff d u j).not.mpr (Finset.mem_compl.mp hu)
        have h:=rule (.inr (.inl u)) (.inr (.inl j))
        rw [singleG] at h
        simp only [groupId,spec,headFlag,tailFlag,ix,value,one_mul,mul_one,mul_zero,add_zero,
          sub_self,zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left nz
      · apply clearZ (.inr (.inr j)) (bulkSet l f H)ᶜ (by rw [Finset.card_compl,countBulk]) _ i
        intro a outside
        have inside : a∈bulkSet l f H := by simpa only [Finset.mem_compl,not_not] using outside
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
  have proof:=switched_span 8 f f fits (rowZ d) rowG (col d) (fun _=>1) (fun j=>-groupId j) kill
  rwa [size] at proof

/-- A perfect pure square with eight surplus coordinates works at every odd saving at least nine. -/
theorem odd_square (f : ℕ) (big : 9≤f) (odd : f%2=1) :
    Aug 10 (24*f+8) (24*f+8) 0 0 (25*f+8) (215*f+72) := by
  let q := (f-9)/8
  let t : Fin 4 := ⟨((f-9)%8)/2,by omega⟩
  have size : Fintype.card ((Fin q × Fin 8) ⊕ Fin (17+2*t.val))=f+8 := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [q,t]
    omega
  have cert := labelled_square 22 f (head q t) size
  dsimp only at cert
  simpa only [show (22+2)*f+8+f=25*f+8 by omega,
    show 9*((22+2)*f+8)-f=215*f+72 by omega] using cert

end FriedlandFourthSquare

#print axioms FriedlandFourthSquare.odd_square
