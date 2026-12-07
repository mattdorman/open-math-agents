import SplitInheritance

/-! # Finite tests for forbidden signed split suborders

A partial test accepts a leaf list when its first d levels of homogeneous
cuts are possible. Every consistent tree passes, even when it is deeper
than the number of tested levels.
-/
namespace E107SplitPermutationAudit
open Finset E107SignedSplit
abbrev Word (α : Type*) := α → α → α → Bool

private def accepts {α : Type*} (D : Word α) (s : Bool) (l r : List α) : Bool :=
  decide (l.Pairwise fun a b=>r.all (fun c=>D a b c == s)=true)
private def eitherSign {α : Type*} (D : Word α) (l r : List α) :=
  accepts D false l r || accepts D true l r

def possible {α : Type*} (D : Word α) : ℕ → List α → Bool
  | 0,_ => true
  | d+1,xs => decide (xs.length ≤ 1) || (List.range xs.length).any fun i=>
    0 < i && (let l:=xs.take i;let r:=xs.drop i
              eitherSign D l r && eitherSign (fun x y z=>D z x y) r l && possible D d l && possible D d r)

private theorem accepted {α : Type*} {D : Word α} {tag : ℕ→α} {s : Bool} {l r : List ℕ}
    (inc : l.Pairwise (·<·)) (mix : ∀a∈l,∀b∈l,∀c∈r,a < b → D (tag a) (tag b) (tag c)=s) :
    eitherSign D (l.map tag) (r.map tag)=true := by
  have test : accepts D s (l.map tag) (r.map tag)=true := by
    apply decide_eq_true;rw [List.pairwise_map]
    apply inc.imp_of_mem
    intro a b ha hb ab
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hy
    exact beq_iff_eq.mpr (mix _ ha _ hb _ hk ab)
  cases s <;> simp [eitherSign,test]

private theorem span_of_mem {start n i : ℕ} (h : i∈List.range' start n) :
    i∈Ico start (start+n) := by
  obtain ⟨k,hk,eq⟩:=List.mem_range'.mp h
  apply mem_Ico.mpr
  omega

theorem tree_passes {α : Type*} (D : Word α) (tag : ℕ→α) (d : ℕ) (T : Tree) (z : ℕ)
    (tree : T.Consistent (fun i j k=>D (tag i) (tag j) (tag k)) z) :
    possible D d ((List.range' z T.size).map tag)=true := by
  induction d generalizing T z with
  | zero => rfl
  | succ d ih =>
    cases T with
    | leaf => simp [possible,Tree.size]
    | cut s t L R =>
      obtain ⟨mixed,left,right⟩:=tree
      let l:=List.range' z L.size
      let r:=List.range' (z+L.size) R.size
      have a : eitherSign D (l.map tag) (r.map tag)=true :=
        accepted (s:=s) (List.pairwise_lt_range' ..)
          (fun x hx y hy k hk xy=>mixed.1 _ (span_of_mem hx) _ (span_of_mem hy) _ (span_of_mem hk) xy)
      have b : eitherSign (fun x y k=>D k x y) (r.map tag) (l.map tag)=true :=
        accepted (s:=t) (List.pairwise_lt_range' ..)
          (fun x hx y hy k hk xy=>mixed.2 _ (span_of_mem hk) _ (span_of_mem hx) _ (span_of_mem hy) xy)
      have total : (List.range' z (Tree.cut s t L R).size).map tag = l.map tag ++ r.map tag := by
        rw [←List.map_append];exact congrArg _ List.range'_append_1.symm
      rw [total]
      apply Bool.or_eq_true_iff.mpr;apply Or.inr;apply List.any_eq_true.mpr
      refine ⟨(l.map tag).length,List.mem_range.mpr (by simp [l,r,R.size_pos]),?_⟩
      simp only [List.take_append_length,List.drop_append_length]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa [l] using L.size_pos),
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,
        ih _ _ left⟩,ih _ _ right⟩⟩

/-- Every nonempty suborder of a signed split host passes at some
permutation of its labels. -/
theorem some_order {n d : ℕ} (nonempty : 0 < n) {T : Tree} {C : Color} {start : ℕ}
    (fit : T.Consistent C start) (D : Word (Fin n)) (h : Fin n ↪ ℕ) (mem : ∀i,h i∈T.span start)
    (eq : ∀ i j k,C (h i) (h j) (h k)=D i j k) :
    ∃ xs∈(List.finRange n).permutations',possible D d xs=true := by
  obtain ⟨U,e,sz,ok⟩:=E107SplitInheritance.ordered_selection nonempty T C start fit D h mem eq
  let tag (i : ℕ) := e ⟨i%n,Nat.mod_lt _ nonempty⟩
  have yes:=tree_passes D tag d U 0 ok
  rw [sz] at yes
  have same : (List.range' 0 n).map tag = (List.finRange n).map e := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have bound : i<n := by simpa using hi
    simp [tag,Nat.mod_eq_of_lt bound]
  exact ⟨_,List.mem_permutations'.mpr e.map_finRange_perm,same ▸ yes⟩

#print axioms some_order
end E107SplitPermutationAudit
