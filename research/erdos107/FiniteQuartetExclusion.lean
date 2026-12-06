import QuartetNecessity
import OldChainCriterion

/-! # Excluding convex sevens by masked quartet completions

A mask for three chosen labels may discard any fourth label which
makes their real determinant product negative. The search keeps every
extension of a convex set and verifies a finite exclusion when it closes.
-/
namespace E107FiniteQuartetExclusion
open Finset
open E107MutationSaturation (Point orient)
open scoped Classical

abbrev Masks (n : ℕ) := Fin n → Fin n → Fin n → ℕ

private def blocked {n} (bad : Masks n) (chosen : List (Fin n)) (a : Fin n) :=
  (chosen.flatMap fun i=>chosen.map fun j=>if i<j ∧ j<a then bad i j a else 0).foldr (· ||| ·) 0

private theorem allowed {rows : List Nat} {k : Nat} (clear : ∀m∈rows, m.testBit k=false) :
    (rows.foldr (· ||| ·) 0).testBit k=false := by
  induction rows with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or,clear a (.head _),ih (fun b h=>clear b (.tail _ h))]

def search {n} (bad : Masks n) : ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, _, _ => true
  | k+1, chosen, todo => if k+1 ≤ todo.length then todo.any fun a=>
      let excluded:=blocked bad chosen a
      search bad k (a::chosen) (todo.filter (fun b=>decide (a<b) && !excluded.testBit b.val))
    else false

private theorem possible {n} {bad : Masks n} {T : Finset (Fin n)}
    (accepts : ∀i∈T,∀j∈T,∀k∈T,∀l∈T,i<j → j<k → k<l → (bad i j k).testBit l.val=false) :
    ∀ (rest : List (Fin n)),rest.Pairwise (·<·) → (∀a∈rest,a∈T) →
      ∀ chosen todo : List (Fin n),(∀a∈chosen,a∈T) → (∀a∈rest,a∈todo) →
      search bad rest.length chosen todo=true := by
  intro rest;induction rest with
  | nil => intros;rfl
  | cons a rest ih =>
    intro sorted belongs chosen todo chosenOK keep
    have nd := sorted.imp (fun h=>ne_of_lt h)
    have enough : rest.length+1 ≤ todo.length :=
      (show (a::rest).Nodup from nd).length_le_of_subset (fun _ h=>keep _ h)
    rw [List.length_cons,search,if_pos enough]
    refine List.any_eq_true.mpr ⟨a,keep _ (.head _),ih (List.pairwise_cons.mp sorted).2
      (fun j hj=>belongs _ (.tail _ hj)) (a::chosen) _ ?_ ?_⟩
    · intro v hv
      exact (List.mem_cons.mp hv).elim (fun eq=>eq ▸ belongs _ (.head _)) (chosenOK v)
    · intro v hv
      have av := (List.pairwise_cons.mp sorted).1 _ hv
      refine List.mem_filter.mpr ⟨keep _ (.tail _ hv),?_⟩
      simp only [av,decide_true,Bool.true_and,Bool.not_eq_true']
      apply allowed
      intro row mem
      obtain ⟨i,hi,mem⟩:=List.mem_flatMap.mp mem
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mem
      by_cases ij : i<j ∧ j<a
      · rw [if_pos ij]
        exact accepts _ (chosenOK _ hi) _ (chosenOK _ hj) _ (belongs _ (.head _)) _ (belongs _ (.tail _ hv))
          ij.1 ij.2 av
      · simp [ij]

/-- The search uses the supplied initial labels as fixed members and
enumerates an increasing selection of additional labels from `todo`. -/
theorem excludes {n k} {p : Fin n→Point} {bad : Masks n} {H : Finset Point}
    (valid : ∀ i j a b, i<j → j<a → a<b → (bad i j a).testBit b.val=true →
      E107QuartetNecessity.four (p i) (p j) (p a) (p b)<0)
    (chosen todo : List (Fin n)) (stop : search bad k chosen todo=false)
    (rest : Finset (Fin n)) (count : rest.card=k)
    (start : ∀i∈chosen, p i∈H) (extend : ∀i∈rest, p i∈H) (inList : ∀i∈rest,i∈todo) :
    ¬ConvexIndependent ℝ ((↑):↥(H : Set Point)→Point) := by
  classical
  intro ind
  let T:=univ.filter (fun i=>p i∈H)
  have accepts : ∀i∈T,∀j∈T,∀a∈T,∀b∈T,i<j → j<a → a<b → (bad i j a).testBit b.val=false := by
    intro i hi j hj a ha b hb ij ja ab
    apply Bool.eq_false_iff.mpr
    intro hit
    exact (E107QuartetNecessity.nonnegative ind (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (mem_filter.mp ha).2 (mem_filter.mp hb).2).not_gt (valid _ _ _ _ ij ja ab hit)
  let l:=rest.sort (·≤·)
  have len : l.length=k := by simp [l,count]
  have found:=possible accepts l rest.sortedLT_sort.pairwise
    (fun i hi=>mem_filter.mpr ⟨mem_univ _,extend _ ((mem_sort (·≤·)).mp hi)⟩) chosen todo
    (fun i hi=>mem_filter.mpr ⟨mem_univ _,start i hi⟩) (fun i hi=>inList _ ((mem_sort (·≤·)).mp hi))
  rw [len,stop] at found
  contradiction

/-- Specialization to any seven positions in a finite point set. -/
theorem no_seven {n} {p : Fin n→Point} (inj : Function.Injective p) {bad : Masks n}
    (valid : ∀i j a b, i<j → j<a → a<b → (bad i j a).testBit b.val=true →
      E107QuartetNecessity.four (p i) (p j) (p a) (p b)<0)
    (stop : search bad 7 [] (List.finRange n)=false) : ¬E107OldChainCriterion.HasSeven (univ.image p) := by
  classical
  rintro ⟨H,sub,sz,ind⟩
  let T:=univ.filter (fun i=>p i∈H)
  have eq : T.image p=H := by
    ext v
    constructor
    · rintro hv;obtain ⟨i,hi,rfl⟩:=mem_image.mp hv;exact (mem_filter.mp hi).2
    · intro hv;obtain ⟨i,_,rfl⟩:=mem_image.mp (sub hv)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have count : T.card=7 := by rw [←card_image_of_injective T inj,eq,sz]
  exact excludes valid [] (List.finRange n) stop T count (by simp) (fun _ h=>(mem_filter.mp h).2)
    (fun i _=>List.mem_finRange i) ind

/-- Pair ranks strictly increasing at each positive turn rule out long cups. -/
theorem no_cup_of_rank {n} (seed : Fin n → Point) {B : Finset (Fin n)} {k : ℕ} (len : Fin n→Fin n→ℕ)
    (bounds : ∀i∈B,∀j∈B,i < j → 2 ≤ len i j ∧ len i j < k+2)
    (increase : ∀i∈B,∀j∈B,∀l∈B,i < j → j < l → 0 < orient (seed i) (seed j) (seed l) → len i j < len j l) :
    ¬E107ThinObserverCut.HasCup seed B (k+2) := by
  rintro ⟨T,subset,size,cup⟩
  let f := T.orderEmbOfFin size
  have mem (i : Fin (k+2)) : f i ∈ T := T.orderEmbOfFin_mem size i
  have pair (i : Fin (k+1)) : 2 ≤ len (f i.castSucc) (f i.succ) ∧ len (f i.castSucc) (f i.succ) < k+2 := bounds _ (subset (mem i.castSucc)) _ (subset (mem i.succ))
    (f.strictMono (Fin.castSucc_lt_succ (i:=i)))
  let g (i : Fin (k+1)) : Fin k := ⟨len (f i.castSucc) (f i.succ)-2, by have := pair i;omega⟩
  have mono : StrictMono g := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    have first := f.strictMono (Fin.castSucc_lt_succ (i:=i.castSucc))
    have second := f.strictMono (Fin.castSucc_lt_succ (i:=i.succ))
    have turn:=cup _ (mem i.castSucc.castSucc) _ (mem i.castSucc.succ) _ (mem i.succ.succ) first second
    have gt:=increase _ (subset (mem _)) _ (subset (mem _)) _ (subset (mem _)) first second turn
    change len (f i.castSucc.castSucc) (f i.castSucc.succ)-2 < len (f i.succ.castSucc) (f i.succ.succ)-2
    have lo := (pair i.castSucc).1
    simp only [Fin.succ_castSucc] at *
    omega)
  have h:=Fintype.card_le_of_injective g mono.injective
  simp at h

#print axioms no_cup_of_rank
#print axioms excludes
#print axioms no_seven
end E107FiniteQuartetExclusion
