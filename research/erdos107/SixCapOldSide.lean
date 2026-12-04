import SkewWallFan

/-! # Five tangent constraints on the old side of an adjacent swap

Removing either member of the unique inversion leaves sixteen aligned
vertices. If neither deletion gives a supporting hexagon, each produces
a six-cap. A stationary observer whose rays reverse the five consecutive
edges of either cap completes a heptagon. All replacement vertices lie in
one open half-plane through each old observer, so checking those five
edges suffices. The opposite conclusion confines every old point to the
intersection of two unions of five closed half-planes.
-/
namespace E107SixCapOldSide
open Finset E107AdjacentHull E107EdgeChainChart E107SkewWallBlocks E107SkewWallFan
open E107ChainForcing (Angular StrictCap)
open scoped Classical

private theorem ray_trans {z h a b c : Point}
    (ha : 0<area z h a) (hb : 0<area z h b) (hc : 0<area z h c)
    (ab : area z a b<0) (bc : area z b c<0) : area z a c<0 := by
  have id : area z h b * area z a c = area z h c * area z a b + area z h a * area z b c := by
    unfold area; ring
  by_contra! bad
  exact (mul_nonneg hb.le bad).not_gt (id.symm ▸ add_neg (mul_neg_of_pos_of_neg hc ab) (mul_neg_of_pos_of_neg ha bc))

private theorem reverse_of_adjacent {n} {z h : Point} {p : Fin n → Point} (side : ∀ i,0<area z h (p i))
    (next : ∀ i j, j.val=i.val+1 → area z (p i) (p j)<0) : ∀i j,i<j → area z (p i) (p j)<0 := by
  intro i j ij
  suffices ∀ d,∀ i j : Fin n,j.val-i.val=d → i<j → area z (p i) (p j)<0 from this _ i j rfl ij
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j span ij
    by_cases pair : j.val=i.val+1
    · exact next i j pair
    · let u : Fin n := ⟨i.val+1,by omega⟩
      have uj : u<j := show i.val+1 < j.val by omega
      exact ray_trans (side i) (side u) (side j) (next i u rfl)
        (ih (j.val-u.val) (by change j.val-(i.val+1)<d;omega) u j rfl uj)

/-- Five consecutive cap edges suffice to certify a stationary heptagon
when the observer is on the opposite side of the old line. -/
theorem survivor_from_five_secants {M : Finset Point} {a c z : Point} {p : Fin 6 → Point}
    (zm : z∈M) (pm : ∀ i,p i∈M) (old : area a c z<0) (height : ∀i, 0<area a c (p i))
    (cap : StrictCap p) (next : ∀ i j, j.val=i.val+1 → area z (p i) (p j)<0) :
    ∃ H⊆M,H.card=7 ∧ E107AdjacentHull.Poly H := by
  let h : Point := (z.1+(c.1-a.1),z.2+(c.2-a.2))
  have side i : 0<area z h (p i) := by
    have eq : area z h (p i)=area a c (p i)-area a c z := by dsimp [h,area];ring
    rw [eq]; exact sub_pos.mpr (old.trans (height i))
  have neg := reverse_of_adjacent side next
  let rev := fun i : Fin 6 => p i.rev
  have az : Angular z rev := by
    intro i j ij
    rw [show area z (rev i) (rev j)= -area z (p j.rev) (p i.rev) by dsimp [rev,area];ring]
    exact neg_pos.mpr (neg _ _ (Fin.rev_lt_rev.mpr ij))
  have step (i : Fin 4) : 0 ≤ E107ChainForcing.turn rev i := by
    let j := i.castSucc.castSucc
    let k := i.succ.castSucc
    let l := i.succ.succ
    have jk : j<k := show i.val < i.val+1 by omega
    have kl : k<l := show i.val+1 < i.val+2 by omega
    change 0≤area (rev j) (rev k) (rev l)
    rw [show area (rev j) (rev k) (rev l)= -area (p l.rev) (p k.rev) (p j.rev) by dsimp [rev,area];ring]
    exact (neg_pos.mpr (cap _ _ _ (Fin.rev_lt_rev.mpr kl) (Fin.rev_lt_rev.mpr jk))).le
  obtain ⟨sz,poly⟩ := E107ChainForcing.rooted_cup (k:=4) az step
  refine ⟨_,insert_subset zm ?_,sz,poly⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact pm i.rev

/-- The half-planes contain all thirteen old observers separately for both
dropout caps. The two caps need not be different. -/
theorem dropout_halfplanes {M : Finset Point} {a c : Point} {p : Bool → Fin 16 → Point}
    {old : Fin 13 → Point} (ac : a≠c) (om : ∀s,old s∈M) (pm : ∀d i,p d i∈M)
    (below : ∀s, area a c (old s)<0) (height : ∀ d i,0<area a c (p d i))
    (aa : ∀d, Angular a (p d)) (cc : ∀d, Angular c (p d))
    (avoid : ¬∃H⊆M,H.card=7 ∧ E107AdjacentHull.Poly H)
    (noHex : ¬∃d,∃f : Fin 4 ↪o Fin 16, let H := insert a (insert c (points (p d ∘ f)))
      H.card=6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) :
    ∃ cap : Bool → (Fin 6 ↪o Fin 16), (∀d, StrictCap (p d ∘ cap d)) ∧
      ∀ s d, ∃ i j : Fin 6, j.val=i.val+1 ∧ 0≤area (p d ((cap d) i)) (p d ((cap d) j)) (old s) := by
  have present (d : Bool) : ∃ f : Fin 6 ↪o Fin 16,StrictCap (p d ∘ f) := by
    obtain ⟨f,cup⟩ | h := four_or_cap 2 (aa d)
    · exact (noHex ⟨d,f,supported ac (fun i => height d (f i)) (fun i j ij => aa d _ _ (f.strictMono ij))
        (fun i j ij => cc d _ _ (f.strictMono ij)) cup⟩).elim
    · exact h
  choose f caps using present
  refine ⟨f,caps,?_⟩
  intro s d
  by_contra! strict
  apply avoid
  refine survivor_from_five_secants (om s) (fun i => pm d (f d i)) (below s)
    (fun i => height d (f d i)) (caps d) ?_
  intro i j ij
  rw [show area (old s) (p d (f d i)) (p d (f d j))=area (p d (f d i)) (p d (f d j)) (old s) by unfold area;ring]
  exact strict i j ij

/-- With thirteen old points, some consecutive cap secant has at least
three of them on its nonnegative side. Thus any forced six-cap whose five
left half-planes each contain at most two old points forces a survivor. -/
theorem thirteen_on_cap_edges {old : Fin 13 → Point} {p : Fin 6 → Point}
    (hit : ∀ s,∃ i j : Fin 6, j.val=i.val+1 ∧ 0≤area (p i) (p j) (old s)) :
    ∃ i : Fin 5, 3 ≤ ((univ : Finset (Fin 13)).filter
      (fun s => 0≤area (p i.castSucc) (p i.succ) (old s))).card := by
  classical
  have chooseEdge s : ∃ t : Fin 5,0≤area (p t.castSucc) (p t.succ) (old s) := by
    obtain ⟨i,j,consecutive,side⟩ := hit s
    let t : Fin 5 := ⟨i.val,by omega⟩
    have start : t.castSucc=i := Fin.ext rfl
    have finish : t.succ=j := Fin.ext (by change i.val+1=j.val;omega)
    exact ⟨t,by simpa only [start,finish] using side⟩
  choose edge side using chooseEdge
  obtain ⟨j,many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card edge
    (show Fintype.card (Fin 5)*2 < Fintype.card (Fin 13) by decide)
  refine ⟨j,many.trans_le (card_le_card ?_)⟩
  intro s hs
  obtain ⟨_,eq⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ side s⟩

private theorem ordered_faces {n} {z : Point} {p : Fin n → Point}
    (good : ∀ i j k, i<j → j<k → 0≤four z (p i) (p j) (p k)) : Faces z (points p) := by
  intro i hi j hj k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hk
  have weak (i j k : Fin n) (ij : i≤j) (jk : j≤k) : 0≤four z (p i) (p j) (p k) := by
    rcases ij.eq_or_lt with rfl|ij
    · simp [four,area,mul_comm]
    rcases jk.eq_or_lt with rfl|jk
    · simp [four,area,mul_comm]
    exact good i j k ij jk
  have sorted (i j k : Fin n) : 0≤four z (p i) (p j) (p k) := by
    wlog ij : i≤j generalizing i j
    · simpa only [quad_swap23] using this j i (le_of_not_ge ij)
    rcases le_total j k with jk|kj
    · exact weak _ _ _ ij jk
    rcases le_total i k with ik|ki
    · simpa only [quad_swap34] using weak i k j ik kj
    · simpa only [quad_swap23,quad_swap34] using weak k i j ki ij
  exact sorted i j k


/-- The complete test on a six-cap has one sign for each of its twenty triples.
The same equivalence holds for a cap of arbitrary size. -/
theorem observer_iff {n} {z : Point} {p : Fin n → Point} (cap : StrictCap p) :
    E107AdjacentHull.Poly (insert z (points p)) ↔
      ∀ i j k, i<j → j<k →
        area z (p i) (p j)*area z (p i) (p k)*area z (p j) (p k) ≤ 0 := by
  rw [poly_insert]
  have rim := E107ChainForcing.cap_poly cap
  constructor
  · rintro ⟨_,faces⟩ i j k ij jk
    have f := faces (p i) (mem_image_of_mem _ (mem_univ i)) (p j) (mem_image_of_mem _ (mem_univ j))
      (p k) (mem_image_of_mem _ (mem_univ k))
    exact nonpos_of_mul_nonneg_left f (cap _ _ _ ij jk)
  · intro all
    exact ⟨rim,ordered_faces (fun i j k ij jk =>
      mul_nonneg_of_nonpos_of_nonpos (all _ _ _ ij jk) ((cap _ _ _ ij jk).le))⟩


/-- Around an observer, ten fan products determine all the
triple products of six cap vertices. A triangle away from the first
vertex is the product of the three triangles joining it to that vertex. -/
theorem fan_observer_iff {n} {z : Point} {p : Fin (n+1) → Point} (cap : StrictCap p)
    (gp : ∀ i j, i<j → area z (p i) (p j) ≠ 0) :
    E107AdjacentHull.Poly (insert z (points p)) ↔
      ∀ j k, 0<j → j<k → area z (p 0) (p j)*area z (p 0) (p k)*area z (p j) (p k) ≤ 0 := by
  rw [observer_iff cap]
  constructor
  · exact fun all j k jpos jk => all 0 j k jpos jk
  · intro fans i j k ij jk
    by_cases first : i=0
    · subst i
      exact fans j k ij jk
    · have hi : 0 < i := Fin.pos_iff_ne_zero.mpr first
      let p0 (j) := area z (p 0) (p j)
      let t (i j) := area z (p i) (p j)
      have d : 0 < (p0 i)^2*(p0 j)^2*(p0 k)^2 :=
        mul_pos (mul_pos (sq_pos_of_ne_zero (gp 0 i hi)) (sq_pos_of_ne_zero (gp 0 j (hi.trans ij))))
          (sq_pos_of_ne_zero (gp 0 k (hi.trans (ij.trans jk))))
      have eq : (p0 i*p0 j*t i j)*(p0 i*p0 k*t i k)*(p0 j*p0 k*t j k) =
          ((p0 i)^2*(p0 j)^2*(p0 k)^2)*(t i j*t i k*t j k) := by ring
      have sign := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (fans i j hi ij) (fans i k hi (ij.trans jk)))
        (fans j k (hi.trans ij) jk)
      exact nonpos_of_mul_nonpos_right (eq ▸ sign) d

#print axioms survivor_from_five_secants
#print axioms dropout_halfplanes
#print axioms thirteen_on_cap_edges
#print axioms fan_observer_iff
end E107SixCapOldSide
