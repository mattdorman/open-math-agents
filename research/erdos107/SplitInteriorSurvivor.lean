import MarkedPresence
import MarkedSplitAudit

/-! # The stationary 32 points in the recursively separated case

The interior swap supplies seven types. An extremal tree must split at an
attaining pair of cup and cap budgets. The finite cut audit rules out every
such transition at a forbidden marked state. Thus a recursively separated
stationary drawing with this pattern already has a seven-point polygon.
-/

namespace E107SplitInteriorSurvivor
open Finset E107SignedSplit E107SplitBudget E107MarkedCut E107MarkedPresence E107SplitAudit
open E107InteriorPattern (pos)

private theorem occ_pos (n : Counts) (i : Mark) : 0 < occ (mask n) i ↔ 0 < n i := by
  by_cases h : 0 < n i <;> simp [occ,mask_bit,h]

private theorem size_fits (n : Counts) (single : Singles n) :
    badSize (∑ i, n i) (mask n) = false := by
  have one (i : Mark) : occ (mask n) i ≤ n i := by
    unfold occ
    rw [mask_bit]
    split <;> simp_all
    omega
  have bound : pop (mask n) ≤ ∑ i, n i := sum_le_sum (fun i _ => one i)
  apply decide_eq_false
  rintro (bad | ⟨few,ne⟩)
  · exact bound.not_gt bad
  · apply ne
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val<4
    · have low := single i hi
      by_cases h : 0<n i
      · have eq : n i=1 := by omega
        simp [occ,mask_bit,eq]
      · have eq : n i=0 := by omega
        simp [occ,mask_bit,eq]
    · have b : (mask n).testBit i.val = false := Nat.testBit_lt_two_pow
        (few.trans_le (show 2^4 ≤ 2^i.val from Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 4 ≤ i.val by omega)))
      have eq : n i=0 := Nat.eq_zero_of_not_pos (of_decide_eq_false ((mask_bit n i).symm.trans b))
      simp [occ,b,eq]

private theorem child_edges (st : State) (l r : Counts) (s : Bool) :
    edge (child st (mask l) (mask r) s) = childRel pos (edge st) l r s := by
  rw [edge_child st (mask l) (mask r) s (mask_lt r)]
  funext i j
  simp only [childRel,occ_pos]

private theorem admissible
    {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] (p : ℕ → F × F)
    (T : Tree) (z u d : ℕ) (st : State) (tag : ℕ → Mark) (n : Counts)
    (hu : u≤6) (hd : d≤6) (up : T.capacities.up ≤ u) (down : T.capacities.down ≤ d)
    (poly : T.capacities.poly ≤ 6) (full : T.size = limit u d) (sg : T.Consistent (turnColor p) z)
    (ok : Coloring p (T.span z) tag pos (edge st) n) (mEq : st.mask = mask n) (sing : Singles n) :
    impossible u d st = false := by
  induction T generalizing u d z st n with
  | leaf =>
    have count : (∑ i, n i) = 1 := by
      calc
        _ = ∑ i, freq (Tree.leaf.span z) tag i := sum_congr rfl (fun i _ => (ok.counts i).symm)
        _ = 1 := by simp [sum_freq,Tree.span,Tree.size]
    have fits := size_fits n sing
    rw [count, ←mEq] at fits
    change 1 = limit u d at full
    rw [full] at fits
    cases h : impossible u d st
    · rfl
    · have := large_of_bad h fits
      omega
  | cut s t L R ihL ihR =>
    have count : (∑ i, n i) = (Tree.cut s t L R).size := by
      calc
        _ = ∑ i, freq ((Tree.cut s t L R).span z) tag i := sum_congr rfl (fun i _ => (ok.counts i).symm)
        _ = _ := by simp [sum_freq,Tree.span]
    have fits := size_fits n sing
    rw [count,full,←mEq] at fits
    obtain ⟨member,fullL,fullR⟩ := optimal_cut hu hd up down poly full
    obtain ⟨lp,rp,_⟩ := cut_budgets poly
    let lc := freq (L.span z) tag
    let rc := freq (R.span (z+L.size)) tag
    obtain ⟨add,lsz,rsz,back,cl,cr⟩ := ok.cut sg
    have lcpos : 0 < mask lc := mask_pos (lsz ▸ L.size_pos)
    have rcpos : 0 < mask rc := mask_pos (rsz ▸ R.size_pos)
    have lOne : Singles lc := fun i h => (Nat.le_add_right _ _).trans ((add i).symm ▸ sing i h)
    have rOne : Singles rc := fun i h => (Nat.le_add_left _ _).trans ((add i).symm ▸ sing i h)
    have left : Coloring p (L.span z) tag pos (edge (child st (mask lc) (mask rc) s)) lc :=
      (child_edges st lc rc s).symm ▸ cl
    have right : Coloring p (R.span (z+L.size)) tag pos (edge (child st (mask rc) (mask lc) t)) rc :=
      (child_edges st rc lc t).symm ▸ cr
    have noL := ihL z L.capacities.up L.capacities.down _ lc
      (L.chains_le_poly.1.trans lp) (L.chains_le_poly.2.trans lp) le_rfl le_rfl lp fullL sg.2.1 left rfl lOne
    have noR := ihR (z+L.size) R.capacities.up R.capacities.down _ rc
      (R.chains_le_poly.1.trans rp) (R.chains_le_poly.2.trans rp) le_rfl le_rfl rp fullR sg.2.2 right rfl rOne
    cases h : impossible u d st
    · rfl
    · have contradiction := E107SplitAudit.step h fits member lcpos (mask_lt lc) rcpos (mask_lt rc)
        ((combine_masks add).trans mEq.symm) (exclusive add sing)
        (by simpa only [backEdge,occ_pos] using back)
        (by simpa only [mutualEdge,occ_pos] using left.no_mutual)
        (by simpa only [mutualEdge,occ_pos] using right.no_mutual)
      rcases contradiction with l|r
      · exact Bool.noConfusion (noL.symm.trans l)
      · exact Bool.noConfusion (noR.symm.trans r)

/-- A fully occupied marked root cannot be extremal. The four singleton
colors are the two endpoints and the two witnesses to their disagreement. -/
theorem marked_survivor {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : ℕ → F × F) (T : Tree) (z : ℕ) (drawn : Realizes p T z) (size : T.size=32)
    (tag : ℕ → Mark) (n : Counts) (present : ∀ i, 0 < n i) (single : Singles n)
    (given : Coloring p (T.span z) tag pos (fun _ _ => false) n) :
    ∃ H ⊆ (T.span z).image p, H.card=7 ∧ GeometricPolygon H := by
  by_contra missing
  have cap := T.poly_le_six_of_drawing z drawn missing
  have all : mask n = 127 := by
    unfold mask
    simp only [present,decide_true]
    rfl
  have empty : edge root = (fun _ _ => false) := by
    funext i j; fin_cases i <;> fin_cases j <;> decide
  have allowed := admissible p T z 6 6 root tag n (by decide) (by decide)
    (T.chains_le_poly.1.trans cap) (T.chains_le_poly.2.trans cap) cap size drawn.1
    (empty.symm ▸ given) all.symm single
  exact Bool.noConfusion (root_bad.symm.trans allowed)

/-- If the 32 stationary points admit recursive homogeneous cuts, a
17-point side with a single interior adjacent interchange already has a
heptagon in the stationary drawing. No assumption is made about the
angular orders of the thirteen points on the other side. -/
theorem interior_swap_survivor {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : ℕ → F × F) (T : Tree) (z : ℕ) (drawn : Realizes p T z) (size : T.size=32)
    {a c : ℕ} (am : a∈T.span z) (cm : c∈T.span z) (R : Fin 17 → ℕ) (rm : ∀ i, R i∈T.span z)
    (u v : Fin 17) (adj : v.val=u.val+1) (interior : 2 ≤ u.val ∧ u.val ≤ 13)
    (above : ∀ i, 0 < area (p a) (p c) (p (R i)))
    (below : ∀ x∈T.span z, x≠a → x≠c → (∀ i, R i≠x) → area (p a) (p c) (p x)<0)
    (atA : ∀ i j : Fin 17, i<j → 0 < area (p a) (p (R i)) (p (R j)))
    (reversal : 0 < area (p c) (p (R v)) (p (R u)))
    (atC : ∀ i j : Fin 17, i<j → (i≠u ∨ j≠v) → 0 < area (p c) (p (R i)) (p (R j))) :
    ∃ H ⊆ (T.span z).image p, H.card=7 ∧ GeometricPolygon H := by
  obtain ⟨tag,coloring⟩ := E107InteriorPattern.root_coloring p
    (by simpa only [Tree.span,Nat.card_Ico] using (show z+T.size-z=32 by omega)) am cm
    R rm u v adj interior above below atA reversal atC
  apply marked_survivor p T z drawn size tag _ _ (root_singles u.val) coloring
  intro i; fin_cases i <;> simp [E107InteriorPattern.counts] <;> omega

#print axioms marked_survivor
#print axioms interior_swap_survivor
end E107SplitInteriorSurvivor
