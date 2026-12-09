import RaisedSwitchedIncidence

/-! Positive-surplus perfect squares at fixed first dimension. -/

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented

private abbrev Cell (l f : ℕ) := (Fin l × Fin f) ⊕ (Fin (f+1) ⊕ Fin f)

private def ordinary {l f : ℕ} (g : Fin l) : Fin f ↪ Cell l f :=
  ⟨fun j => .inl (g,j),fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)⟩
private def single {l f : ℕ} : Fin (f+1) ↪ Cell l f :=
  ⟨fun i => .inr (.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
private def bulk {l f : ℕ} : Fin f ↪ Cell l f :=
  ⟨fun i => .inr (.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩

@[simp] private theorem ordinary_apply {l f : ℕ} (g : Fin l) (j : Fin f) :
    ordinary g j = (Sum.inl (g,j) : Cell l f) := rfl
@[simp] private theorem single_apply {l f : ℕ} (i : Fin (f+1)) :
    single i = (Sum.inr (.inl i) : Cell l f) := rfl
@[simp] private theorem bulk_apply {l f : ℕ} (i : Fin f) :
    bulk i = (Sum.inr (.inr i) : Cell l f) := rfl

private def groupSet {l f : ℕ} (g : Fin l) : Finset (Cell l f) := Finset.univ.map (ordinary g)
private def others {l f : ℕ} (i : Fin (f+1)) : Finset (Cell l f) := (Finset.univ.erase i).map single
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

private def rowZ {l f : ℕ} (i : Cell l f) : Fin 8 → ℂ :=
  ![0,-spec i,tailFlag i,ix i,-headFlag i,0,0,0]
private def rowG {l f : ℕ} (i : Cell l f) : Fin 8 → ℂ :=
  ![groupId i,spec i,0,0,0,0,0,0]
private def col {l f : ℕ} (j : Cell l f) : Fin 8 → ℂ :=
  ![1,spec j,tailFlag j,headFlag j,ix j,0,0,0]

/-- A square of any side (l+2)f+1 attains the perfect pure budget at
saving f. The f+1 distinguished and f repeated vertices in its special
block reverse the order in which the two scalar coordinates are eliminated. -/
theorem positive_square (l f : ℕ) :
    let K:=(l+2)*f+1
    Aug 10 K K 0 0 (K+f) (9*K-f) := by
  intro K
  classical
  have size : Fintype.card (Cell l f)=K := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [K];ring
  have fits : f≤Fintype.card (Cell l f) := by
    simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega
  have countGroup (o : Fin l) : (groupSet (f:=f) o).card=f := by simp [groupSet]
  have countOther (i : Fin (f+1)) : (others (l:=l) i).card=f := by simp [others]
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
        (1-spec i*spec j+tailFlag i*tailFlag j+ix i*headFlag j-headFlag i*ix j)*z i j+
        (groupId i-groupId j+spec i*spec j)*g i j=0 := by
      have v:=plane i j
      simp [col,rowZ,rowG,Fin.sum_univ_succ] at v
      linear_combination v
    have ordinaryZ (o : Fin l) (t : Fin f) (i : Cell l f) : z i (.inl (o,t))=0 := by
      apply clearZ (.inl (o,t)) (groupSet o)ᶜ (by rw [Finset.card_compl,countGroup]) _ i
      intro v h
      have inside : v∈groupSet o := by simpa only [Finset.mem_compl,not_not] using h
      obtain ⟨q,_,rfl⟩:=Finset.mem_map.mp inside
      simpa [spec,groupId,headFlag,tailFlag,ix] using rule (.inl (o,q)) (.inl (o,t))
    have specialOrdinary (i : Fin (f+1) ⊕ Fin f) (o : Fin l) (t : Fin f) : g (.inr i) (.inl (o,t))=0 := by
      have v:=rule (.inr i) (.inl (o,t))
      rw [ordinaryZ] at v
      simp only [groupId,spec,mul_zero,add_zero,zero_sub,zero_add] at v
      exact (mul_eq_zero.mp v).resolve_left (neg_ne_zero.mpr (pos o))
    have singleG (i : Fin (f+1)) (j : Cell l f) : g (.inr (.inl i)) j=0 := by
      apply clearG (.inr (.inl i)) (others i) (countOther i).le _ j
      intro u outside
      rcases u with ⟨o,t⟩| (u|u)
      · exact specialOrdinary (.inl i) o t
      · have same : u=i := by
          by_contra diff
          exact outside (Finset.mem_map.mpr ⟨u,by simp [diff],rfl⟩)
        subst u
        simpa [groupId,spec,headFlag,tailFlag,ix] using rule (.inr (.inl i)) (.inr (.inl i))
      · simpa [groupId,spec,headFlag,tailFlag,ix] using rule (.inr (.inl i)) (.inr (.inr u))
    have bulkG (i : Fin f) (j : Cell l f) : g (.inr (.inr i)) j=0 := by
      apply clearG (.inr (.inr i)) (bulkSet l f) countBulk.le _ j
      intro u outside
      rcases u with ⟨o,t⟩| (u|u)
      · exact specialOrdinary (.inr i) o t
      · simpa [groupId,spec,headFlag,tailFlag,ix] using rule (.inr (.inr i)) (.inr (.inl u))
      · exact False.elim (outside (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩))
    have allZ (i j : Cell l f) : z i j=0 := by
      rcases j with ⟨o,t⟩| (j|j)
      · exact ordinaryZ o t i
      · apply clearZ (.inr (.inl j)) (others j)ᶜ (by rw [Finset.card_compl,countOther]) _ i
        intro a outside
        have inside : a∈others j := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,mem,rfl⟩:=Finset.mem_map.mp inside
        have diff : u≠j := (Finset.mem_erase.mp mem).1
        have nz : (u.val:ℂ)-(j.val:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (fun eq=>diff (Fin.ext eq) : u.val≠j.val))
        have eq:=rule (.inr (.inl u)) (.inr (.inl j))
        rw [singleG] at eq
        simp only [groupId,spec,headFlag,tailFlag,ix,mul_one,mul_zero,one_mul,sub_self,zero_add,add_zero] at eq
        exact (mul_eq_zero.mp eq).resolve_left nz
      · apply clearZ (.inr (.inr j)) (bulkSet l f)ᶜ (by rw [Finset.card_compl,countBulk]) _ i
        intro a outside
        have inside : a∈bulkSet l f := by simpa only [Finset.mem_compl,not_not] using outside
        obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp inside
        have eq:=rule (.inr (.inr u)) (.inr (.inr j))
        rw [bulkG] at eq
        simpa [groupId,spec,headFlag,tailFlag,ix] using eq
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

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.positive_square
