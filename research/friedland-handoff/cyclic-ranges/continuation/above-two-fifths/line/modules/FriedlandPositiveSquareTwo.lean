import RaisedSwitchedIncidence
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Perfect pure squares with two excess vertices and a quadratic incidence. -/

namespace FriedlandRaisedDonors

namespace TwoSurplus

open FriedlandPeriodCore.CriticalAugmented

private abbrev Cell (l f : ℕ) := (Fin l × Fin f) ⊕ (Fin (f+2) ⊕ Fin f)

private def ordinary {l f : ℕ} (g : Fin l) : Fin f ↪ Cell l f :=
  ⟨fun j => .inl (g,j),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩
private def single {l f : ℕ} : Fin (f+2) ↪ Cell l f :=
  ⟨fun i => .inr (.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
private def bulk {l f : ℕ} : Fin f ↪ Cell l f :=
  ⟨fun i => .inr (.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩

@[simp] private theorem ordinary_apply {l f : ℕ} (g : Fin l) (j : Fin f) :
    ordinary g j = (Sum.inl (g,j) : Cell l f) := rfl
@[simp] private theorem single_apply {l f : ℕ} (i : Fin (f+2)) :
    single i = (Sum.inr (.inl i) : Cell l f) := rfl
@[simp] private theorem bulk_apply {l f : ℕ} (i : Fin f) :
    bulk i = (Sum.inr (.inr i) : Cell l f) := rfl

private def groupSet {l f : ℕ} (g : Fin l) : Finset (Cell l f) := Finset.univ.map (ordinary g)
private def others {l f : ℕ} (i j : Fin (f+2)) : Finset (Cell l f) :=
  ((Finset.univ.erase i).erase j).map single

private theorem rotate_ne {f : ℕ} (i : Fin (f+2)) : finRotate (f+2) i ≠ i := by
  rw [finRotate_apply]
  exact fun h => (one_ne_zero : (1:Fin (f+2))≠0) (add_left_cancel (h.trans (add_zero i).symm))

private theorem previous_ne {f : ℕ} (i : Fin (f+2)) : (finRotate (f+2)).symm i ≠ i := by
  intro eq
  have w := congrArg (finRotate (f+2)) eq
  exact rotate_ne i (by simpa using w.symm)

private def bulkSet (l f : ℕ) : Finset (Cell l f) := Finset.univ.map bulk

private def groupId {l f : ℕ} : Cell l f → ℂ
  | .inl (i,_) => (i.val:ℂ)+1
  | .inr _ => 0
private def spec {l f : ℕ} : Cell l f → ℂ
  | .inl _ => 0
  | .inr _ => 1
private def headFlag {l f : ℕ} : Cell l f → ℂ
  | .inr (.inl _) => 1
  | _ => 0
private def tailFlag {l f : ℕ} : Cell l f → ℂ
  | .inr (.inr _) => 1
  | _ => 0
private def ix {l f : ℕ} : Cell l f → ℂ
  | .inr (.inl i) => (i.val:ℂ)
  | _ => 0

private def nx {l f : ℕ} : Cell l f → ℂ
  | .inr (.inl i) => ((finRotate (f+2) i).val:ℂ)
  | _ => 0

private def rowZ {l f : ℕ} (i : Cell l f) : Fin 8 → ℂ :=
  ![0,-spec i,tailFlag i,(ix i)^2,-ix i,headFlag i,0,0]
private def rowG {l f : ℕ} (i : Cell l f) : Fin 8 → ℂ :=
  ![groupId i,spec i,0,0,0,0,0,0]
private def col {l f : ℕ} (j : Cell l f) : Fin 8 → ℂ :=
  ![1,spec j,tailFlag j,headFlag j,ix j+nx j,ix j*nx j,0,0]

/-- On the distinguished head, column j vanishes at j and its cyclic successor.
Each row and column has exactly f other heads, so Cauchy elimination is exact. -/
theorem square (l f : ℕ) :
    let K:=(l+2)*f+2
    Aug 10 K K 0 0 (K+f) (9*K-f) := by
  intro K
  classical
  have size : Fintype.card (Cell l f)=K := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [K];ring
  have fits : f≤Fintype.card (Cell l f) := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega
  have countGroup (o : Fin l) : (groupSet (f:=f) o).card=f := by simp [groupSet]
  have countOther (i j : Fin (f+2)) (diff : j≠i) : (others (l:=l) i j).card=f := by
    unfold others
    rw [Finset.card_map,Finset.card_erase_of_mem (by simp [diff]),Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    omega
  have countBulk : (bulkSet l f).card=f := by simp [bulkSet]
  have pos (o : Fin l) : (o.val:ℂ)+1≠0 := by exact_mod_cast (show o.val+1≠0 by omega)
  have kill (z g : Cell l f→Cell l f→ℂ)
      (plane : ∀ i j, (1+∑ h, col j h*rowZ i h)*z i j+(-groupId j+∑ h, col j h*rowG i h)*g i j=0)
      (clearZ : ∀ (j : Cell l f) (S : Finset (Cell l f)), S.card≤Fintype.card (Cell l f)-f →
          (∀ i,i∉S → z i j=0) → ∀ i,z i j=0)
      (clearG : ∀ (i : Cell l f) (S : Finset (Cell l f)), S.card≤f →
          (∀ j,j∉S → g i j=0) → ∀ j,g i j=0) :
      (∀ i j,z i j=0) ∧ (∀ i j,g i j=0) := by
    have rule (i j : Cell l f) :
        (1-spec i*spec j+tailFlag i*tailFlag j+(ix i)^2*headFlag j-ix i*(ix j+nx j)+headFlag i*(ix j*nx j))*z i j+
        (groupId i-groupId j+spec i*spec j)*g i j=0 := by
      have v:=plane i j
      simp [col,rowZ,rowG,Fin.sum_univ_succ] at v
      linear_combination v
    have head_rule (i j : Fin (f+2)) :
        ((i.val:ℂ)-j.val)*((i.val:ℂ)-(finRotate (f+2) j).val)*z (.inr (.inl i)) (.inr (.inl j))+
          g (.inr (.inl i)) (.inr (.inl j))=0 := by
      have eq := rule (.inr (.inl i)) (.inr (.inl j))
      simp only [spec,tailFlag,ix,nx,headFlag,groupId] at eq
      linear_combination eq
    have ordinaryZ (o : Fin l) (t : Fin f) (i : Cell l f) : z i (.inl (o,t))=0 := by
      apply clearZ (.inl (o,t)) (groupSet o)ᶜ (by rw [Finset.card_compl,countGroup]) _ i
      intro v h
      have inside : v∈groupSet o := by simpa only [Finset.mem_compl,not_not] using h
      obtain ⟨q,_,rfl⟩:=Finset.mem_map.mp inside
      simpa [spec,groupId,headFlag,tailFlag,ix,nx] using rule (.inl (o,q)) (.inl (o,t))
    have specialOrdinary (i : Fin (f+2) ⊕ Fin f) (o : Fin l) (t : Fin f) : g (.inr i) (.inl (o,t))=0 := by
      have v:=rule (.inr i) (.inl (o,t))
      rw [ordinaryZ] at v
      simp only [groupId,spec,mul_zero,add_zero,zero_sub,zero_add] at v
      exact (mul_eq_zero.mp v).resolve_left (neg_ne_zero.mpr (pos o))
    have singleG (i : Fin (f+2)) (j : Cell l f) : g (.inr (.inl i)) j=0 := by
      apply clearG (.inr (.inl i)) (others i ((finRotate (f+2)).symm i)) (countOther _ _ (previous_ne i)).le _ j
      intro u outside
      rcases u with ⟨o,t⟩| (u|u)
      · exact specialOrdinary (.inl i) o t
      · have same : u=i ∨ u=(finRotate (f+2)).symm i := by
          by_contra! diff
          exact outside (Finset.mem_map.mpr ⟨u,Finset.mem_erase.mpr
            ⟨diff.2,Finset.mem_erase.mpr ⟨diff.1,Finset.mem_univ _⟩⟩,rfl⟩)
        rcases same with same|same
        · subst u; simpa using head_rule i i
        · have step : finRotate (f+2) u=i := by rw [same,Equiv.apply_symm_apply]
          simpa [step] using head_rule i u
      · simpa [groupId,spec,headFlag,tailFlag,ix,nx] using rule (.inr (.inl i)) (.inr (.inr u))
    have bulkG (i : Fin f) (j : Cell l f) : g (.inr (.inr i)) j=0 := by
      apply clearG (.inr (.inr i)) (bulkSet l f) countBulk.le _ j
      intro u outside
      rcases u with ⟨o,t⟩| (u|u)
      · exact specialOrdinary (.inr i) o t
      · simpa [groupId,spec,headFlag,tailFlag,ix,nx] using rule (.inr (.inr i)) (.inr (.inl u))
      · exact False.elim (outside (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩))
    have allZ (i j : Cell l f) : z i j=0 := by
      rcases j with ⟨o,t⟩| (j|j)
      · exact ordinaryZ o t i
      · apply clearZ (.inr (.inl j)) (others j (finRotate (f+2) j))ᶜ (by rw [Finset.card_compl,countOther _ _ (rotate_ne j)]) _ i
        intro a outside
        have inside : a∈others j (finRotate (f+2) j) := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,mem,rfl⟩:=Finset.mem_map.mp inside
        have n1 : u≠j := (Finset.mem_erase.mp (Finset.mem_erase.mp mem).2).1
        have n2 : u≠finRotate (f+2) j := (Finset.mem_erase.mp mem).1
        have n3 : (u.val:ℂ)-(j.val:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (fun eq=>n1 (Fin.ext eq) : u.val≠j.val))
        have n4 : (u.val:ℂ)-((finRotate (f+2) j).val:ℂ)≠0 := sub_ne_zero.mpr
          (by exact_mod_cast (fun eq=>n2 (Fin.ext eq) : u.val≠(finRotate (f+2) j).val))
        have eq:=head_rule u j
        rw [singleG,add_zero] at eq
        exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero n3 n4)
      · apply clearZ (.inr (.inr j)) (bulkSet l f)ᶜ (by rw [Finset.card_compl,countBulk]) _ i
        intro a outside
        have inside : a∈bulkSet l f := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp inside
        have eq:=rule (.inr (.inr u)) (.inr (.inr j))
        rw [bulkG] at eq
        simpa [groupId,spec,headFlag,tailFlag,ix,nx] using eq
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
  have w:=switched_span 8 f f fits rowZ rowG col (fun _=>1) (fun j=>-groupId j) kill
  rwa [size] at w

end TwoSurplus

open FriedlandPeriodCore.CriticalAugmented

/-- A perfect pure square with two surplus coordinates in the middle and third factors. -/
theorem positive_square2 (l f : ℕ) :
    let w := (l+2)*f+2
    Aug 10 w w 0 0 (w+f) (9*w-f) := TwoSurplus.square l f

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.positive_square2
