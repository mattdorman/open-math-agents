import MatchedCrossingQuadrilateral

/-! # Endpoint order in the residual two-crossing configurations

If the two crossed flanks differ, the flank order determines the order
of their old endpoints at both anchors and on the intervening flanks.
The two hit segments are actual crossing diagonals. With the same
flank 4 at both ends the relevant discriminator is the twin line.
-/
namespace E107MatchedCrossings
open Finset E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient)
open scoped Classical

structure EndpointOrder (p : Label→Point) (r s z w : Label) : Prop where
  fromC : 0<orient (p 0) (p z) (p w)
  fromA : 0<orient (p 1) (p z) (p w)
  quadruple : Quad (p r) (p s) (p z) (p w)
  intervening : ∀ t, Wing t → otherRank r<otherRank t → t<s → 0<orient (p t) (p z) (p w)

/-- Sorting the old labels at the first anchor therefore sorts the two
active positions in the same direction as the crossed flanks. -/
theorem EndpointOrder.sorted {p : Label→Point} {r s z w : Label} (o : EndpointOrder p r s z w)
    (ord : Ordered p) (ew : Extra w) : z<w := by
  rcases lt_trichotomy z w with lt | rfl | gt
  · exact lt
  · have h:=o.fromC
    rw [show orient (p 0) (p z) (p z)=0 by unfold orient;ring] at h
    exact h.false.elim
  · have reverse := ord w z ew gt
    have eq : orient (p 0) (p w) (p z) = -orient (p 0) (p z) (p w) := by unfold orient;ring
    rw [eq] at reverse
    exact (lt_asymm o.fromC (neg_pos.mp reverse)).elim

private theorem two_hits {p : Label→Point} {r s z w : Label}
    (pair : crossings p = {(r,z),(s,w)}) :
    Crosses p r z ∧ Crosses p s w ∧
    ∀ t u, Wing t → Extra u → (t,u)≠(r,z) → (t,u)≠(s,w) → ¬Crosses p t u := by
  have mem1 : (r,z)∈crossings p := by rw [pair]; exact mem_insert_self ..
  have mem2 : (s,w)∈crossings p := by rw [pair]; simp
  refine ⟨(mem_crossings.mp mem1).2.2,(mem_crossings.mp mem2).2.2,?_⟩
  intro t u wt eu no1 no2 hit
  have member:=mem_crossings.mpr ⟨wt,eu,hit⟩
  rw [pair,mem_insert,mem_singleton] at member
  exact member.elim no1 no2

/-- If s crosses w while the earlier flank r misses w, their order cannot
reverse at the second anchor. A reversal would nest the crossing regions. -/
theorem rank_of_miss {p : Label→Point} (hi : Above p) (lo : Below p) (orders : FlankOrders p)
    {r s w : Label} (wr : Wing r) (ws : Wing s) (ew : Extra w) (rs : r<s)
    (cross : Crosses p s w) (miss : ¬Crosses p r w) : otherRank r<otherRank s := by
  have different := otherRank.injective.ne rs.ne
  rcases lt_or_gt_of_ne different with right | reverse
  · exact right
  · have wrong : orient (p 1) (p r) (p s)<0 := by
      rw [show orient (p 1) (p r) (p s) = -orient (p 1) (p s) (p r) by unfold orient;ring]
      exact neg_neg_of_pos ((orders s r ws wr).2 reverse)
    exact (miss (inverted_crossings_nested (hi r wr) (hi s ws) (lo w ew)
      ((orders r s wr ws).1 rs) wrong cross)).elim

/-- An exact pair with ordered distinct flanks gives a convex quadrilateral
and places every between-flank strictly on the specified side of its old secant. -/
theorem exact_endpoints {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (orders : FlankOrders p) {r s z w : Label} (wr : Wing r) (ws : Wing s) (ez : Extra z) (ew : Extra w)
    (rs : r<s) (zw : z≠w) (pair : crossings p = {(r,z),(s,w)}) :
    EndpointOrder p r s z w := by
  obtain ⟨rz,sw,off⟩:=two_hits pair
  have missR := off r w wr ew (fun h=>zw (congrArg Prod.snd h).symm) (fun h=>rs.ne (congrArg Prod.fst h))
  have missS := off s z ws ez (fun h=>rs.ne (congrArg Prod.fst h).symm) (fun h=>zw (congrArg Prod.snd h))
  have ranks:=rank_of_miss hi lo orders wr ws ew rs sw missR
  obtain ⟨c,a,quad⟩:=matched gp hi lo orders wr ws ez ew rs ranks rz sw missR missS
  refine ⟨c,a,quad,?_⟩
  intro t wt rt ts
  have miss:=off t z wt ez (fun eq=>rt.ne (congrArg otherRank (congrArg Prod.fst eq)).symm)
    (fun eq=>ts.ne (congrArg Prod.fst eq))
  exact between gp hi lo orders wr wt ws ez ew rt ts rz sw miss

/-- The distinct-flank cases left by the wall theorem form two ordered families.
The row of flank 4 occurs last for r=2,3 and first for r=6 through 18. -/
theorem exact_four {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (orders : FlankOrders p) {r z w : Label} (wr : Wing r) (ez : Extra z) (ew : Extra w)
    (zw : z≠w) (diff : r≠4) (notSecond : r≠5) (pair : crossings p = {(4,z),(r,w)}) :
    (r<4 ∧ EndpointOrder p r 4 w z) ∨ (5<r ∧ EndpointOrder p 4 r z w) := by
  rcases lt_or_gt_of_ne diff with early | late
  · exact Or.inl ⟨early,exact_endpoints gp hi lo orders wr (by decide) ew ez early
      zw.symm (pair.trans (pair_comm ..))⟩
  · have beyond : 5<r := by
      have numeric : ∀ (i : Label), (4 : Label) < i → i≠5 → (5 : Label) < i := by decide +kernel
      exact numeric r late notSecond
    exact Or.inr ⟨beyond,exact_endpoints gp hi lo orders (by decide) wr ez ew late zw pair⟩

/-- If the active flank is 4 both times, opposite signs at the twin line
fix the endpoint order without assuming any prior sorting of the old points. -/
theorem exact_repeated {p : Label→Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    {z w : Label} (ez : Extra z) (ew : Extra w) (pair : crossings p = {(4,z),(4,w)})
    (left : 0<orient (p 4) (p 5) (p z)) (right : orient (p 4) (p 5) (p w)<0) :
    0<orient (p 0) (p z) (p w) ∧ 0<orient (p 1) (p z) (p w) ∧ 0<orient (p 5) (p z) (p w) := by
  obtain ⟨cz,cw,off⟩:=two_hits pair
  have clear (i : Label) (ei : Extra i) : ¬Crosses p 5 i := off 5 i (by decide) ei
    (fun h=> (by decide : (5:Label)≠4) (congrArg Prod.fst h))
    (fun h=> (by decide : (5:Label)≠4) (congrArg Prod.fst h))
  exact repeated_opposite_bits gp hi lo ez ew cz cw (clear z ez) (clear w ew) left right

#print axioms EndpointOrder.sorted
#print axioms rank_of_miss
#print axioms exact_endpoints
#print axioms exact_four
#print axioms exact_repeated
end E107MatchedCrossings
