import CrossWallChains

/-! # A sharp six-point example for the two-sided gluing test -/

namespace E107CrossWallExample

open Finset E107AdjacentHull E107EdgeChainChart

def a : Point := (0,0)
def c : Point := (7,0)
def u : Point := (-1,33)
def v : Point := (-1,34)
def q : Point := (0,-48)
def roots : Finset Point := {a,c,u,v}
def old : Finset Point := {u,v}

def z : Fin 6 → Point := ![(1,-32),(2,-33),(3,-36),(4,-41),(5,-48),(6,-57)]
def lower : Finset Point := points z
def small : Finset Point := roots ∪ lower
def big : Finset Point := insert q small

private instance (S : Finset Point) : Decidable (E107AdjacentHull.Poly S) :=
  inferInstanceAs (Decidable (∀ p ∈ S, ∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ S, 0 ≤ four p r s t))
private instance (S : Finset Point) : Decidable (GP S) :=
  inferInstanceAs (Decidable (∀ p ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ r → p ≠ s → r ≠ s → area p r s ≠ 0))

set_option maxRecDepth 20000 in
theorem geometry :
    GP big ∧ roots.card = 4 ∧ lower.card = 6 ∧ small.card = 10 ∧ big.card = 11 ∧
    E107AdjacentHull.Poly roots ∧
    (∀ p ∈ old, 0 < area a c p) ∧ (∀ i, area a c (z i) < 0) ∧
    E107ChainForcing.Angular a z ∧ E107ChainForcing.Angular c z ∧
    (∀ p ∈ old, ∀ i, 0 < four a c p (z i)) ∧ 0 < area c (z 0) q ∧ 0 < area c q (z 5) ∧
    0 < area a q (z 0) ∧ (∀ p ∈ old, four a c p q < 0) := by decide +kernel

set_option maxRecDepth 20000 in
private theorem mixed_triples :
    ∀ p ∈ roots, ∀ r ∈ lower, ∀ s ∈ lower, ∀ t ∈ lower,
     r ≠ s → r ≠ t → s ≠ t → four p r s t < 0 := by decide +kernel

set_option maxRecDepth 20000 in
theorem added_heptagon : (insert q lower).card = 7 ∧ E107AdjacentHull.Poly (insert q lower) := by
  decide +kernel

#print axioms geometry
#print axioms added_heptagon

private theorem two_lower_of_mixed {S : Finset Point} (polygon : E107AdjacentHull.Poly S)
    (meets : (S ∩ roots).Nonempty) : (S ∩ lower).card ≤ 2 := by
  by_contra! many
  obtain ⟨x,hx⟩ := meets
  obtain ⟨T,sub,three⟩ := (S ∩ lower).exists_subset_card_eq (show 3 ≤ (S ∩ lower).card by omega)
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp three
  have hi := mem_inter.mp (sub (mem_insert_self i _))
  have hj := mem_inter.mp (sub (mem_insert_of_mem (mem_insert_self j _)))
  have hk := mem_inter.mp (sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self k))))
  exact (mixed_triples x (mem_inter.mp hx).2 i hi.2 j hj.2 k hk.2 ij ik jk).not_ge
    (polygon x (mem_inter.mp hx).1 i hi.1 j hj.1 k hk.1)

/-- The only heptagon after inserting the discordant candidate consists of
the six aligned points and that candidate. -/
theorem unique_added {S : Finset Point} (inside : S ⊆ big) (size : S.card = 7) (poly : E107AdjacentHull.Poly S) :
    S = insert q lower := by
  by_cases meets : (S ∩ roots).Nonempty
  · have two := two_lower_of_mixed poly meets
    let B := (S ∩ roots) ∪ (S ∩ lower)
    have bound := card_union_le (S ∩ roots) (S ∩ lower)
    have cover : S ⊆ insert q B := by
      intro x hx
      have h : x = q ∨ x ∈ roots ∨ x ∈ lower := by
        simpa only [big,small,mem_insert,mem_union] using inside hx
      rcases h with rfl|r|l
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hx,r⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx,l⟩))
    have cap := (card_le_card cover).trans (card_insert_le q B)
    have rootsSize : roots.card = 4 := by decide +kernel
    have rootBound := card_le_card (show S ∩ roots ⊆ roots from inter_subset_right)
    have capB : B.card ≤ (S ∩ roots).card + (S ∩ lower).card := bound
    have eq : S ∩ roots = roots := eq_of_subset_of_card_le inter_subset_right (by omega)
    have all : roots ⊆ S := fun x hx => (mem_inter.mp (eq.symm ▸ hx : x ∈ S ∩ roots)).1
    have qS : q ∈ S := by
      by_contra out
      have cover' : S ⊆ B := fun x hx => (mem_insert.mp (cover hx)).resolve_left (fun e => out (e ▸ hx))
      have bd := card_le_card cover'
      omega
    have bad : four a c u q < 0 := by decide +kernel
    exact (bad.not_ge (poly a (all (by decide)) c (all (by decide)) u (all (by decide)) q qS)).elim
  · apply eq_of_subset_of_card_le _ (added_heptagon.1.trans size.symm).le
    intro x hx
    have h : x = q ∨ x ∈ roots ∨ x ∈ lower := by
      simpa only [big,small,mem_insert,mem_union] using inside hx
    rcases h with rfl|r|l
    · exact mem_insert_self ..
    · exact (meets ⟨x,mem_inter.mpr ⟨hx,r⟩⟩).elim
    · exact mem_insert_of_mem l

/-- Six aligned candidates wholly compatible with two old vertices can
occur in a ten-point configuration avoiding every heptagon. -/
theorem six_can_fail {S : Finset Point} (inside : S ⊆ small) (size : S.card = 7) :
    ¬E107AdjacentHull.Poly S := by
  intro poly
  have eq := unique_added (inside.trans (subset_insert q small)) size poly
  have fresh : q ∉ small := by decide +kernel
  exact fresh (inside (eq ▸ mem_insert_self q lower))

#print axioms unique_added
#print axioms six_can_fail
end E107CrossWallExample
