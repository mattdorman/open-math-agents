import SixWedgeSurvival
import WedgeTenGeometry

/-! # A ray-order description of the five-observer pattern

The old labels see the nineteen seed points in one order. The two
anchors and seed label four see the old labels forward and the sixteen
other seed points see them backward. In the forward order, the first
four old vertices form a cup. The fifth lies to the right of each
directed chord of that cup.
-/
namespace E107FiveWedgeSignature
open E107MutationSaturation (Point orient)
open E107SixWedgeSurvival (original original_data)
abbrev Label := Fin 31

/-- Rank of a seed label as viewed by each fixed old vertex. -/
def rayRank (i : Label) : ℕ := match i.val with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 2 | n => n

private def seedLabel (i : Label) : E107WedgeTen.I := Fin.castLE (by decide) i

/-- The four cases correspond to zero, one, two and three old labels. -/
def turnsLeft (i j k : Label) : Bool :=
  if k.val < 19 then decide (0 < E107WedgeTen.turn (seedLabel i) (seedLabel j) (seedLabel k))
  else if j.val < 19 then decide (rayRank i < rayRank j)
  else if i.val < 19 then decide (i.val=0 ∨ i.val=1 ∨ i.val=4)
  else decide (k.val<23)

/-- Only the nineteen seed labels and five wedge observers occur in this test. -/
def Views (p : Label → Point) : Prop :=
  ∀ i j k, i<j → j<k → k.val<24 →
    if turnsLeft i j k then 0<orient (p i) (p j) (p k) else orient (p i) (p j) (p k)<0

set_option maxHeartbeats 0 in
private theorem reference_bits : ∀ i j k : Label, i<j → j<k → k.val<24 →
    if turnsLeft i j k then 0<E107WedgeTen.turn (original i) (original j) (original k)
    else E107WedgeTen.turn (original i) (original j) (original k)<0 := by decide +kernel

def capIndex (i : Fin 6) : Label := ⟨13+i.val, by omega⟩
def observerIndex (i : Fin 5) : Label := ⟨19+i.val, by omega⟩

private theorem wedge_bits (i : Fin 5) :
    turnsLeft 16 17 (observerIndex i) = true ∧ turnsLeft 17 18 (observerIndex i) = true ∧
    turnsLeft 0 1 (observerIndex i) = false := by revert i; decide +kernel

/-- Each of the five occupies the same two-edge wedge of the shared cap. -/
theorem in_wedge (p : Label → Point) (profile : Views p) (i : Fin 5) :
    E107CommonSixCap.InWedge (p ∘ capIndex) 5 0 (p (observerIndex i)) ∧
    orient (p 0) (p 1) (p (observerIndex i))<0 := by
  have low : (observerIndex i).val<24 := by change 19+i.val<24; omega
  have beyond : (18:Label)<observerIndex i := by change 18<19+i.val; omega
  have first := profile 16 17 _ (by decide) (lt_trans (by decide : (17:Label)<18) beyond) low
  have second := profile 17 18 _ (by decide) beyond low
  have side := profile 0 1 _ (by decide) (lt_trans (by decide : (1:Label)<18) beyond) low
  obtain ⟨u,v,w⟩ := wedge_bits i
  simp only [u,if_true] at first
  simp only [v,if_true] at second
  simp only [w,Bool.false_eq_true,if_false] at side
  exact ⟨⟨first,second⟩,side⟩

private theorem all_orders (q p : Label → Point)
    (inc : ∀ i j k, i<j → j<k → k.val<24 →
      0<orient (q i) (q j) (q k)*orient (p i) (p j) (p k)) (i j k : Label)
    (hi : i.val<24) (hj : j.val<24) (hk : k.val<24) (nonzero : orient (q i) (q j) (q k)≠0) :
    0<orient (q i) (q j) (q k)*orient (p i) (p j) (p k) := by
  let w (u v t : Label) := orient (q u) (q v) (q t)*orient (p u) (p v) (p t)
  have swap₁ (u v t) : w u v t = w v u t := by dsimp [w,orient]; ring
  have swap₂ (u v t) : w u v t = w u t v := by dsimp [w,orient]; ring
  have ij : i≠j := by rintro rfl; exact nonzero (by simp [orient])
  have ik : i≠k := by rintro rfl; exact nonzero (by simp [orient])
  have jk : j≠k := by rintro rfl; exact nonzero (by unfold orient; ring)
  change 0<w i j k
  rcases lt_or_gt_of_ne ij with a|a
  · rcases lt_or_gt_of_ne jk with b|b
    · exact inc i j k a b hk
    · rw [swap₂ i j k]
      rcases lt_or_gt_of_ne ik with c|c
      · exact inc i k j c b hj
      · rw [swap₁ i k j]
        exact inc k i j c a hj
  · rw [swap₁ i j k]
    rcases lt_or_gt_of_ne ik with b|b
    · exact inc j i k a b hk
    · rw [swap₂ j i k]
      rcases lt_or_gt_of_ne jk with c|c
      · exact inc j k i c b hi
      · rw [swap₁ j k i]
        exact inc k j i c a hi

theorem reference_agreement (p : Label → Point) (profile : Views p)
    (i j k : Label) (hi : i.val<24) (hj : j.val<24) (hk : k.val<24)
    (nonzero : E107WedgeTen.turn (original i) (original j) (original k)≠0) :
    0<(E107WedgeTen.turn (original i) (original j) (original k) : ℝ)*orient (p i) (p j) (p k) := by
  let q (l : Label) := E107WedgeTen.pt (original l)
  have atTurn (u v t : Label) : orient (q u) (q v) (q t) =
      (E107WedgeTen.turn (original u) (original v) (original t) : ℝ) := E107WedgeTen.cast_turn _ _ _
  rw [←atTurn]
  apply all_orders q p _ i j k hi hj hk
  · rw [atTurn];exact_mod_cast nonzero
  · intro u v t uv vt endLabel
    rw [atTurn]
    have old := reference_bits u v t uv vt endLabel
    have now := profile u v t uv vt endLabel
    cases sign : turnsLeft u v t <;> simp only [sign,Bool.false_eq_true,if_false,if_true] at old now
    · exact mul_pos_of_neg_of_neg (by exact_mod_cast old) now
    · exact mul_pos (by exact_mod_cast old) now

/-- These ray orders suffice for every stationary comparison of the
six-insertion theorem. The six additional points have no prescribed
ray order in the resulting wall statement. -/
theorem matches_stationary (p : Label → Point) (profile : Views p) :
    E107ManyWedgeWall.MatchesStationary 0 1 24 25 E107SixWedgeCertificate.rules p := by
  apply E107ManyWedgeWall.matches_stationary_of_type E107SixWedgeSurvival.checked
  intro i j k hi hj hk nonzero
  have reference : E107ManyWedgeCertificate.referenceTurn E107SixWedgeCertificate.coords i j k =
      E107WedgeTen.turn (original i) (original j) (original k) := by
    unfold E107ManyWedgeCertificate.referenceTurn
    rw [original_data.1 i (by change i.val<25; omega), original_data.1 j (by change j.val<25; omega),
      original_data.1 k (by change k.val<25; omega)]
    rfl
  rw [reference] at nonzero ⊢
  exact reference_agreement p profile i j k hi hj hk nonzero

/-- On exactly these five observers the legal flip destroys a witnessed
heptagon and leaves no convex seven. -/
theorem fixed_five_control :
    E107OppositeWallEdge.VerticalFlip (E107WedgeTen.placement false) (E107WedgeTen.placement true)
      E107SixWedgeSurvival.fixedLabels 1 32 0 ∧
    (∀ i, E107WedgeTen.beforeSeven i ∈ E107SixWedgeSurvival.fixedLabels) ∧
    ConvexIndependent ℝ (E107WedgeTen.priorPt ∘ E107WedgeTen.beforeSeven) ∧
    ¬E107OldChainCriterion.HasSeven (E107SixWedgeSurvival.fixedLabels.image E107WedgeTen.pt) := by
  classical
  refine ⟨E107WedgeTen.legal_on _ (by decide +kernel), by decide +kernel, E107WedgeTen.old_heptagon, ?_⟩
  rintro ⟨H,h,size,ind⟩
  exact E107SixWedgeSurvival.five_more_can_lose.2
    ⟨H,h.trans (Finset.image_subset_image Finset.subset_union_left),size,ind⟩

#print axioms fixed_five_control
#print axioms in_wedge
#print axioms reference_agreement
#print axioms matches_stationary
end E107FiveWedgeSignature
