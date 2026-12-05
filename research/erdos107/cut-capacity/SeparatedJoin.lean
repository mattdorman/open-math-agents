import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1

/-!
Choose a longest chain of the compatible sign in each block. On their
union, the sign of any ordered triple depends only on the block of its
middle vertex. Thus the two chains form a polygon, and equal signs give
a single chain. Adjoining one vertex from the other block also extends
each individual chain, giving the strict child bounds.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1.H2 := by
  intro m col poly chain h L R s t cap hL hR before twoL twoR polygons caps
  classical
  have singleton_chain (z : Bool) (p : Fin m) : chain z {p} := by
    intro a ha b hb c hc ab bc
    simp only [mem_singleton] at ha hb
    exact (ab.ne (ha.trans hb.symm)).elim
  have best (B : Finset (Fin m)) (z : Bool) (nonempty : B.Nonempty) :
      ∃ U ⊆ B, chain z U ∧ 0 < U.card ∧ ∀ V ⊆ B, chain z V → V.card ≤ U.card := by
    let family := B.powerset.filter (chain z)
    have member {V : Finset (Fin m)} : V ∈ family ↔ V ⊆ B ∧ chain z V := by simp [family]
    obtain ⟨p, hp⟩ := nonempty
    have one := member.mpr ⟨singleton_subset_iff.mpr hp, singleton_chain z p⟩
    obtain ⟨U, hU, maxU⟩ := exists_mem_eq_sup family ⟨_, one⟩ card
    have upper (V : Finset (Fin m)) (sub : V ⊆ B) (cV : chain z V) : V.card ≤ U.card :=
      (show V.card ≤ family.sup card from Finset.le_sup (member.mpr ⟨sub, cV⟩)).trans maxU.le
    refine ⟨U, (member.mp hU).1, (member.mp hU).2, ?_, upper⟩
    have positive := upper {p} (singleton_subset_iff.mpr hp) (singleton_chain z p)
    simp only [card_singleton] at positive
    omega
  obtain ⟨U, subU, cU, posU, upperU⟩ := best L s hL
  obtain ⟨V, subV, cV, posV, upperV⟩ := best R t hR
  have disj : Disjoint U V := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (lt_irrefl _) (before a (subU ha) a (subV hb))
  have size := card_union_of_disjoint disj
  have inside : U ∪ V ⊆ L ∪ R := union_subset_union subU subV
  have middle {a b c : Fin m} (ha : a ∈ U ∪ V) (hb : b ∈ U ∪ V) (hc : c ∈ U ∪ V)
      (ab : a < b) (bc : b < c) : col a b c = if b ∈ U then s else t := by
    by_cases bu : b ∈ U
    · rw [if_pos bu]
      have au := (mem_union.mp ha).resolve_right
        (fun av => (not_lt_of_gt ab) (before b (subU bu) a (subV av)))
      rcases mem_union.mp hc with cu | cv
      · exact cU _ au _ bu _ cu ab bc
      · exact twoL _ (subU au) _ (subU bu) _ (subV cv) ab
    · rw [if_neg bu]
      have bv := (mem_union.mp hb).resolve_left bu
      have cv := (mem_union.mp hc).resolve_left
        (fun cu => (not_lt_of_gt bc) (before c (subU cu) b (subV bv)))
      rcases mem_union.mp ha with au | av
      · exact twoR _ (subU au) _ (subV bv) _ (subV cv) bc
      · exact cV _ av _ bv _ cv ab bc
  have joined : poly (U ∪ V) := by
    intro a ha b hb c hc d hd ab bc cd
    exact ⟨(middle ha hb hc ab bc).trans (middle ha hb hd ab (bc.trans cd)).symm,
      (middle ha hc hd (ab.trans bc) cd).trans (middle hb hc hd bc cd).symm⟩
  obtain ⟨p, hp⟩ := hL
  obtain ⟨q, hq⟩ := hR
  have pq := before p hp q hq
  have pair_sub : ({p, q} : Finset (Fin m)) ⊆ L ∪ R :=
    insert_subset (mem_union_left _ hp) (singleton_subset_iff.mpr (mem_union_right _ hq))
  have pair_chain (z : Bool) : chain z {p, q} := by
    intro a ha b hb c hc ab bc
    simp only [mem_insert, mem_singleton] at ha hb hc
    grind
  have two (z : Bool) : 2 ≤ cap z := by
    simpa only [card_pair pq.ne] using caps z {p, q} pair_sub (pair_chain z)
  have uq : chain s (insert q U) := by
    intro a ha b hb c hc ab bc
    have bound {w : Fin m} (hw : w ∈ insert q U) : w ≤ q :=
      (mem_insert.mp hw).elim Eq.le (fun old => (before w (subU old) q hq).le)
    have aU := (mem_insert.mp ha).resolve_left (ab.trans_le (bound hb)).ne
    have bU := (mem_insert.mp hb).resolve_left (bc.trans_le (bound hc)).ne
    rcases mem_insert.mp hc with rfl | cU'
    · exact twoL _ (subU aU) _ (subU bU) _ hq ab
    · exact cU _ aU _ bU _ cU' ab bc
  have pv : chain t (insert p V) := by
    intro a ha b hb c hc ab bc
    have bound {w : Fin m} (hw : w ∈ insert p V) : p ≤ w :=
      (mem_insert.mp hw).elim (fun e => e.ge) (fun old => (before p hp w (subV old)).le)
    have bV := (mem_insert.mp hb).resolve_left ((bound ha).trans_lt ab).ne'
    have cV' := (mem_insert.mp hc).resolve_left ((bound hb).trans_lt bc).ne'
    rcases mem_insert.mp ha with rfl | aV
    · exact twoR _ hp _ (subV bV) _ (subV cV') bc
    · exact cV _ aV _ bV _ cV' ab bc
  have qU : q ∉ U := fun old => (lt_irrefl _) (before q (subU old) q hq)
  have pV : p ∉ V := fun old => (lt_irrefl _) (before p hp p (subV old))
  have left_bound := caps s _ (insert_subset (mem_union_right _ hq) (subU.trans subset_union_left)) uq
  have right_bound := caps t _ (insert_subset (mem_union_left _ hp) (subV.trans subset_union_right)) pv
  rw [card_insert_of_notMem qU] at left_bound
  rw [card_insert_of_notMem pV] at right_bound
  refine ⟨two, U.card, V.card, posU, posV, by omega, by omega,
    size ▸ polygons _ inside joined, ?_, upperU, upperV⟩
  intro same
  have common : chain s (U ∪ V) := by
    intro a ha b hb c hc ab bc
    simpa only [← same, ite_self] using middle ha hb hc ab bc
  exact size ▸ caps s _ inside common
