import BlockLift

/-! # The first gaining wall in the ordered lift

The original prefix below the wall is intact. Every triple ending past the
wall is positive. A newly gained polygon meeting the processed suffix uses
every suffix label and has just one negative triple before the move. -/

namespace E107MonotoneLift
open Finset
open scoped Classical
noncomputable section

private theorem first_wall_time {I : Type*} [Fintype I] (τ : I→ℝ) (nz : ∀q,τ q≠0)
    (P : (I→Prop)→Prop) (start : ¬P (fun q=>τ q<0)) (finish : P (fun _=>True)) :
    ∃s, 0<τ s ∧ ¬P (fun q=>τ q<τ s) ∧ P (fun q=>τ q≤τ s) ∧
      ∀t, 0<τ t → τ t<τ s → ¬P (fun q=>τ q≤τ t) := by
  classical
  let U := (univ : Finset I).filter (fun q=>0<τ q)
  have mem {q} : q∈U ↔ 0<τ q := by simp [U]
  have nonempty : U.Nonempty := by
    by_contra empty
    apply start
    have same : (fun q=>τ q<0)=fun _=>True := by
      funext q
      apply propext
      exact iff_true_intro ((lt_or_gt_of_ne (nz q)).resolve_right (fun h=>empty ⟨q,mem.mpr h⟩))
    rwa [same]
  obtain ⟨r,rm,last⟩:=U.exists_max_image τ nonempty
  have top : (fun q=>τ q≤τ r)=fun _=>True := by
    funext q
    apply propext
    rcases lt_or_gt_of_ne (nz q) with neg|pos
    · exact iff_true_intro (neg.trans (mem.mp rm)).le
    · exact iff_true_intro (last q (mem.mpr pos))
  let F := U.filter (fun q=>P (fun t=>τ t≤τ q))
  have fm : r∈F := mem_filter.mpr ⟨rm,top.symm ▸ finish⟩
  obtain ⟨s,sm,first⟩:=F.exists_min_image τ ⟨r,fm⟩
  obtain ⟨us,gain⟩:=mem_filter.mp sm
  have sp := mem.mp us
  have earlier (t : I) (positive : 0<τ t) (before : τ t<τ s) : ¬P (fun q=>τ q≤τ t) :=
    fun yes=>before.not_ge (first t (mem_filter.mpr ⟨mem.mpr positive,yes⟩))
  refine ⟨s,sp,?_,gain,earlier⟩
  let L := U.filter (fun q=>τ q<τ s)
  by_cases existsEarlier : L.Nonempty
  · obtain ⟨t,tm,latest⟩:=L.exists_max_image τ existsEarlier
    obtain ⟨ut,ts⟩:=mem_filter.mp tm
    have equal : (fun q=>τ q<τ s)=fun q=>τ q≤τ t := by
      funext q
      apply propext
      constructor
      · intro lt
        rcases lt_or_gt_of_ne (nz q) with neg|pos
        · exact (neg.trans (mem.mp ut)).le
        · exact latest q (mem_filter.mpr ⟨mem.mpr pos,lt⟩)
      · exact fun le=>le.trans_lt ts
    rw [equal]
    exact earlier t (mem.mp ut) ts
  · have equal : (fun q=>τ q<τ s)=fun q=>τ q<0 := by
      funext q
      apply propext
      refine ⟨fun lt=>(lt_or_gt_of_ne (nz q)).resolve_right ?_,fun negative=>negative.trans sp⟩
      exact fun h=>existsEarlier ⟨q,mem_filter.mpr ⟨mem.mpr h,lt⟩⟩
    rwa [equal]

def Cup {n} (w : Word n) (U : Finset (Fin n)) := ∀q : Triple n, q.val⊆U → w q

private theorem below_last {n} (t : Triple n) {r : Fin n} (mem : r∈t.val) : r≤lab t 2 := by
  have hit : r∈Set.range (t.val.orderEmbOfFin t.property) := by
    rw [range_orderEmbOfFin]
    exact mem
  obtain ⟨i,rfl⟩:=hit
  exact (t.val.orderEmbOfFin t.property).monotone (Fin.le_last i)

/-- Any gaining cup must absorb every label past the wall. If an unused
suffix label could be added, deleting a crossing label would make an old
cup of forbidden size. -/
theorem full_suffix_of_cup {n h} {x : Fin n→ℝ} {s : Triple n} {w z : Word n}
    (move : WallMove x s w z) (none : ¬HasPolygon w h)
    (later : ∀q : Triple n, lab s 2<lab q 2 → z q)
    (U : Finset (Fin n)) (sz : U.card=h) (inside : s.val⊆U) (cup : Cup z U) :
    ∀r : Fin n, lab s 2<r → r∈U := by
  classical
  intro r greater
  by_contra missing
  let V := insert r U
  have larger : Cup z V := by
    intro q inc
    by_cases hit:r∈q.val
    · exact later q (greater.trans_le (below_last q hit))
    · apply cup q
      intro v vm
      exact (mem_insert.mp (inc vm)).resolve_left (fun eq=>hit (eq ▸ vm))
  let j:=lab s 1
  have jmem : j∈V := mem_insert_of_mem (inside (label_mem s 1))
  have count : (V.erase j).card=h := by
    rw [card_erase_of_mem jmem,show V.card=U.card+1 from card_insert_of_notMem missing,sz]
    omega
  have old : Cup w (V.erase j) := by
    intro q inc
    have ne:q≠s := fun eq=>notMem_erase j V (inc (eq ▸ label_mem s 1))
    exact (move.2.2.1 q ne).mpr (larger q (inc.trans (erase_subset _ _)))
  exact none ⟨V.erase j,count,fun _ _=>Or.inl (fun q inc _=>old q inc)⟩

/-- The first acquiring wall in a fixed-abscissa lift, with all strictly
smaller rightmost-label triples unchanged from the initial physical drawing.
For every newly convex h-set meeting the completed suffix, all old triples
except the unique wall are positive, and every suffix label belongs to it. -/
theorem block_boundary {n h} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q,det x y q≠0)
    (fit : h≤n) (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ Independent x y U) :
    ∃ (B : ℕ) (τ : Triple n→ℝ) (s : Triple n) (w z : Word n), 1<B ∧
      (∀q t,det x (lift y B t) q=det x (powers (B:ℝ)) q*(t-τ q)) ∧
      (∀q,0<det x (powers (B:ℝ)) q) ∧ Function.Injective τ ∧ 0<τ s ∧
      w=(fun q=>τ q<τ s) ∧ z=(fun q=>τ q≤τ s) ∧ WallMove x s w z ∧
      ¬HasPolygon w h ∧ HasPolygon z h ∧
      (∀t, 0<τ t → τ t<τ s → ¬HasPolygon (fun q=>τ q≤τ t) h) ∧
      (∀q, lab q 2<lab s 2 → (w q↔word x y q)) ∧
      (∀q, lab s 2<lab q 2 → w q) ∧
      ∀U : Finset (Fin n), U.card=h → Polygon z U → (∃r∈U, lab s 2<r) →
        Cup z U ∧ (∀r : Fin n, lab s 2<r → r∈U) ∧
        ∀q : Triple n, q.val⊆U → (w q↔q≠s) := by
  classical
  obtain ⟨B,τ,big,inj,pv,nz,factor,on,block⟩ := block_lift x y hx gp
  have beginEq : (fun q=>τ q<0)=word x y := by
    funext q
    apply propext
    change τ q<0 ↔ 0<det x y q
    rcases lt_or_gt_of_ne (nz q) with neg|pos
    · exact iff_of_true neg (lt_of_le_of_ne (not_lt.mp (fun h=>neg.not_gt ((on q).mpr h))) (gp q).symm)
    · exact iff_of_false pos.not_gt ((on q).mp pos).not_gt
  have no : ¬HasPolygon (fun q=>τ q<0) h := by
    rw [beginEq]
    exact fun ⟨T,sz,p⟩=>avoid ⟨T,sz,(polygon_iff x y hx gp T).mp p⟩
  have full : HasPolygon (fun _ : Triple n=>True) h := by
    obtain ⟨T,_,sz⟩:=(univ : Finset (Fin n)).exists_subset_card_eq (show h≤univ.card by simpa using fit)
    exact ⟨T,sz,fun _ _=>Or.inl (fun _ _ _=>True.intro)⟩
  obtain ⟨s,future,old,gain,first⟩ := first_wall_time τ nz (fun q=>HasPolygon q h) no full
  let w := fun q=>τ q<τ s
  let z := fun q=>τ q≤τ s
  have move : WallMove x s w z := realize_wall x y B τ inj pv factor s
  have left (q : Triple n) (smaller : lab q 2<lab s 2) : w q↔word x y q := by
    have start := congrFun beginEq q
    change (τ q<0)=word x y q at start
    rw [←start]
    rcases lt_or_gt_of_ne (nz q) with neg|pos
    · exact iff_of_true (neg.trans future) neg
    · exact iff_of_false (block q s pos future smaller).not_gt pos.not_gt
  have tail (q : Triple n) (greater : lab s 2<lab q 2) : w q := by
    rcases lt_or_gt_of_ne (nz q) with neg|pos
    · exact neg.trans future
    · exact block s q future pos greater
  have tailNew (q : Triple n) (greater : lab s 2<lab q 2) : z q := (tail q greater).le
  refine ⟨B,τ,s,w,z,big,factor,pv,inj,future,rfl,rfl,move,old,gain,first,left,tail,?_⟩
  intro U size poly meets
  have cup := polygon_in_suffix tailNew U poly meets
  have sub := (gained_set move U (fun h=>old ⟨U,size,h⟩) poly).1
  exact ⟨cup,full_suffix_of_cup move old tailNew U size sub cup,
    fun q inc=>⟨fun yes eq=>move.1 (eq ▸ yes),fun ne=>(move.2.2.1 q ne).mpr (cup q inc)⟩⟩

#print axioms full_suffix_of_cup
#print axioms block_boundary
end
end E107MonotoneLift
