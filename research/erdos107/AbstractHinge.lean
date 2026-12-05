import IndexedHinge

/-! # Cut normalization for abstract one-change words

The positive join preserves the eight permitted increasing four-triple words.
Thus the cut clauses are available even for the relaxed source that allows
every one-change word. No stretchability of its witnesses is needed. -/

namespace E107MonotoneLift
open Finset
open scoped Classical
noncomputable section

def OneChange4 (A B C D : Prop) := ((A↔B) ∧ (B↔C)) ∨ ((A↔B) ∧ (C↔D)) ∨ ((B↔C) ∧ (C↔D))
def Legal {n} (w : Word n) := ∀(a b c d : Fin n) (ab:a<b) (bc:b<c) (cd:c<d),
  OneChange4 (w (trip ab bc)) (w (trip ab (bc.trans cd))) (w (trip (ab.trans bc) cd)) (w (trip bc cd))

/-- The usual ordered quadruple test used by the finite source. -/
def FourPolygon {n} (w : Word n) (U : Finset (Fin n)) := ∀a∈U, ∀b∈U, ∀c∈U, ∀d∈U,
  ∀(ab:a<b) (bc:b<c) (cd:c<d), (w (trip ab bc) ↔ w (trip ab (bc.trans cd))) ∧
    (w (trip (ab.trans bc) cd) ↔ w (trip bc cd))

private theorem canonical_trip {n} (q : Triple n) :
    trip (ordered q).1 (ordered q).2=q := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le (trip_in _ _ (label_mem q 0) (label_mem q 1) (label_mem q 2))
  simp only [q.property,(trip (ordered q).1 (ordered q).2).property,le_rfl]

theorem polygon_iff_four {n} (w : Word n) (U : Finset (Fin n)) : Polygon w U ↔ FourPolygon w U := by
  classical
  constructor
  · intro poly a am b bm c cm d dm ab bc cd
    have same {q r : Triple n} {i : Fin n} (im : i∈U) (qs:q.val⊆U) (rs:r.val⊆U)
        (qm:lab q 1=i) (rm:lab r 1=i) : w q ↔ w r := by
      rcases poly i im with low|high
      · exact iff_of_true (low q qs qm) (low r rs rm)
      · exact iff_of_false (high q qs qm) (high r rs rm)
    exact ⟨same bm (trip_in ab bc am bm cm) (trip_in ab (bc.trans cd) am bm dm)
      (trip_labels ab bc).2.1 (trip_labels ab (bc.trans cd)).2.1,
      same cm (trip_in (ab.trans bc) cd am cm dm) (trip_in bc cd bm cm dm)
      (trip_labels (ab.trans bc) cd).2.1 (trip_labels bc cd).2.1⟩
  · intro four i im
    have left_fixed {a b c : Fin n} (am:a∈U) (bm:b∈U) (cm:c∈U) (ai:a < i) (ib:i<b) (ic:i<c) :
        w (trip ai ib) ↔ w (trip ai ic) := by
      rcases lt_trichotomy b c with bc|same|cb
      · exact (four a am i im b bm c cm ai ib bc).1
      · subst c; rfl
      · exact (four a am i im c cm b bm ai ic cb).1.symm
    have right_fixed {a b c : Fin n} (am:a∈U) (bm:b∈U) (cm:c∈U) (ai:a < i) (bi:b < i) (ic:i<c) :
        w (trip ai ic) ↔ w (trip bi ic) := by
      rcases lt_trichotomy a b with ab|same|ba
      · exact (four a am b bm i im c cm ab bi ic).2
      · subst b; rfl
      · exact (four b bm a am i im c cm ba ai ic).2.symm
    have match_mid {q r : Triple n} (qs:q.val⊆U) (rs:r.val⊆U) (qm:lab q 1=i) (rm:lab r 1=i) :
        w q↔w r := by
      have qa : lab q 0 < i := qm ▸ (ordered q).1
      have qc : i < lab q 2 := qm ▸ (ordered q).2
      have ra : lab r 0 < i := rm ▸ (ordered r).1
      have rc : i < lab r 2 := rm ▸ (ordered r).2
      have same := (right_fixed (qs (label_mem q 0)) (rs (label_mem r 0))
        (qs (label_mem q 2)) qa ra qc).trans (left_fixed (rs (label_mem r 0))
          (qs (label_mem q 2)) (rs (label_mem r 2)) ra qc rc)
      have eqQ : trip qa qc=q := by
        cases qm
        exact canonical_trip q
      have eqR : trip ra rc=r := by
        cases rm
        exact canonical_trip r
      rwa [eqQ,eqR] at same
    by_cases low : Lower w U i
    · exact Or.inl low
    right
    obtain ⟨q,qs,qm,bad⟩ : ∃q : Triple n, q.val⊆U ∧ lab q 1=i ∧ ¬w q := by
      simpa only [Lower,not_forall,Classical.not_imp,exists_prop] using low
    exact fun r rs rm yes=>bad ((match_mid qs rs qm rm).mpr yes)

private theorem complete_four {A B C D l m n o : Prop}
    (order : OneChange4 A B C D) (lm : m → l) (mn : n → m) (no : o → n) :
    OneChange4 (A ∨ l ∧ ¬n) (B ∨ l ∧ ¬o) (C ∨ l ∧ ¬o) (D ∨ m ∧ ¬o) := by
  by_cases hl : l <;> by_cases hm : m <;> by_cases hn : n <;> by_cases ho : o <;>
    simp_all [OneChange4]

/-- Every crossing triple becomes positive. A mixed quadruple has at most
one triple that stays on one side of the gap. -/
theorem legal_completion {n} {x : Fin n→ℝ} (hx : StrictMono x) {w : Word n} (law : Legal w)
    (c : ℝ) (gap : ∀i,x i≠c) : Legal (completion x c w) := by
  intro a b d e ab bd de
  have term {i j k : Fin n} (ij:i<j) (jk:j<k) : completion x c w (trip ij jk) ↔
      w (trip ij jk) ∨ (x i<c ∧ ¬x k<c) := by
    obtain ⟨lo,_,hi⟩:=trip_labels ij jk
    have side : c<x k ↔ ¬x k<c := ⟨fun h=>h.not_gt,fun h=>lt_of_le_of_ne (not_lt.mp h) (gap k).symm⟩
    simp only [completion,Across,lo,hi,side]
  simp only [term]
  exact complete_four (law a b d e ab bd de)
    (fun h => (hx ab).trans h) (fun h => (hx bd).trans h) (fun h => (hx de).trans h)

/-- Existence of a relaxed abstract source model implies existence of another
model of the same size meeting all indexed cut bounds. Every initially
positive triple remains positive in this choice of model. -/
theorem abstract_mixed_cut {n h k} (start : Word n) (law : Legal start) (kh:k≤h)
    (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ FourPolygon start U) (small : ¬HasCup start k) :
    ∃w : Word n, (∀q,start q → w q) ∧ Legal w ∧
      (¬∃U : Finset (Fin n), U.card=h ∧ FourPolygon w U) ∧ ¬HasCup w k ∧ CutBound w k := by
  classical
  let x := fun i : Fin n=>(i.val:ℝ)
  have hx : StrictMono x := by
    intro a b ab
    change (a.val : ℝ) < (b.val : ℝ)
    exact_mod_cast (show a.val < b.val from ab)
  let fit := fun w : Word n=>(∀q,start q→w q) ∧ Legal w ∧ ¬HasPolygon w h ∧ ¬HasCup w k
  let feasible := fun m : ℕ=>∃w : Word n, fit w ∧ (negatives w).card=m
  have initial : fit start := ⟨fun _ h=>h,law,
    fun ⟨U,sz,p⟩=>avoid ⟨U,sz,(polygon_iff_four start U).mp p⟩,small⟩
  have existsSize : ∃m,feasible m := ⟨_,start,initial,rfl⟩
  obtain ⟨w,⟨above,lw,old,short⟩,count⟩:=Nat.find_spec existsSize
  refine ⟨w,above,lw,fun ⟨U,sz,p⟩=>old ⟨U,sz,(polygon_iff_four w U).mpr p⟩,short,indexed_cuts hx ?_⟩
  intro c gap
  by_cases done : ∀q, Across x c q → w q
  · exact Or.inl done
  right
  push Not at done
  obtain ⟨s,spans,bad⟩:=done
  apply mixed_completion_gives_cups hx gap kh old short
  intro survives
  have newFit : fit (completion x c w) := ⟨fun q yes=>Or.inl (above q yes),legal_completion hx lw c gap,survives⟩
  have minimal := Nat.find_min' existsSize (show feasible (negatives (completion x c w)).card from ⟨_,newFit,rfl⟩)
  rw [←count] at minimal
  have less : negatives (completion x c w) ⊂ negatives w := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun q inc=>mem_filter.mpr ⟨mem_univ _,fun yes=>(mem_filter.mp inc).2 (Or.inl yes)⟩,?_⟩
    intro eq
    have originally : s∈negatives w := mem_filter.mpr ⟨mem_univ _,bad⟩
    have now : s∈negatives (completion x c w) := eq.symm ▸ originally
    exact (mem_filter.mp now).2 (Or.inr spans)
  exact (card_lt_card less).not_ge minimal

theorem abstract_normalized_32 (v : Word 32) (legal : Legal v)
    (avoid : ¬∃U : Finset (Fin 32), U.card=7 ∧ FourPolygon v U) (small : ¬HasCup v 6) :
    ∃w : Word 32, (∀q,v q→w q) ∧ Legal w ∧
      (¬∃U : Finset (Fin 32), U.card=7 ∧ FourPolygon w U) ∧ ¬HasCup w 6 ∧ CutBound w 6 :=
  abstract_mixed_cut v legal (by decide) avoid small

#print axioms polygon_iff_four
#print axioms legal_completion
#print axioms abstract_mixed_cut
#print axioms abstract_normalized_32
end
end E107MonotoneLift
