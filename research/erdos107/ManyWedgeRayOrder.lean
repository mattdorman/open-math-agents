import ManyWedgeWall
import Mathlib.Data.Fin.Tuple.Sort

/-! # Free labels may be sorted around the right anchor

On the open half-plane opposite the fixed seed, the horizontal
displacement from the right anchor divided by the negative anchor
determinant orders the rays. Sorting this coordinate permits the
certificate to impose angular-order units on arbitrary insertions.
-/
namespace E107ManyWedgeWall
open Finset E107WallInterpolation E107RealWallEdge E107RationalWall E107RealWallGeometry
open E107JointInsertion (Triple Rule SideOK)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

variable {N : ℕ}

/-- Sort only the inserted labels. Their number may be zero, and no
prescribed realization or angular spacing is used. -/
theorem sort_extras (base : ℕ) (c a : Fin N) (p : Fin N → Point)
    (ac : (p a).1 < (p c).1) (below : ∀ i : Fin N, base ≤ i.val → orient (p c) (p a) (p i)<0)
    (regular : ∀ i j : Fin N, base ≤ i.val → base ≤ j.val → i≠j → orient (p c) (p i) (p j)≠0) :
    ∃ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val<base → π i=i) ∧
      (∀ i : Fin N, base ≤ i.val → base ≤ (π i).val) ∧
      ∀ i j : Fin N, base ≤ i.val → i<j → 0<orient (p c) (p (π i)) (p (π j)) := by
  classical
  let E := { i : Fin N // base ≤ i.val }
  let level (i : E) := -orient (p c) (p a) (p i.1)
  let horizontal (i : E) := (p c).1 - (p i.1).1
  let key (i : E) := horizontal i / level i
  have positive (i : E) : 0<level i := neg_pos.mpr (below i.1 i.2)
  have compare (i j : E) : key i<key j ↔ 0<orient (p c) (p i.1) (p j.1) := by
    have identity : level i * horizontal j - level j * horizontal i =
        ((p c).1-(p a).1) * orient (p c) (p i.1) (p j.1) := by dsimp [level,horizontal,orient]; ring
    change _/_ < _/_ ↔ _
    rw [div_lt_div_iff₀ (positive i) (positive j),←mul_pos_iff_of_pos_left (sub_pos.mpr ac),←identity,sub_pos]
    rw [mul_comm (level i),mul_comm (level j)]
  have inj : Function.Injective key := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne (regular i.1 j.1 i.2 j.2 (fun h=>ne (Subtype.ext h))) with neg|pos
    · have sw : orient (p c) (p j.1) (p i.1) = -orient (p c) (p i.1) (p j.1) := by unfold orient; ring
      exact ((compare j i).mpr (sw.trans_gt (neg_pos.mpr neg))).ne eq.symm
    · exact ((compare i j).mpr pos).ne eq
  let ord := Fintype.orderIsoFinOfCardEq E rfl
  let scores := key ∘ ord
  let σ := Tuple.sort scores
  let τ : Equiv.Perm E := (ord.symm.toEquiv.trans σ).trans ord.toEquiv
  have increasing : StrictMono (scores ∘ σ) :=
    (Tuple.monotone_sort scores).strictMono_of_injective ((inj.comp ord.injective).comp σ.injective)
  have ranked : StrictMono (key ∘ τ) := increasing.comp ord.symm.strictMono
  let π := τ.subtypeCongr (Equiv.refl { i : Fin N // ¬ base ≤ i.val })
  have atFree (i : Fin N) (hi : base ≤ i.val) : π i = (τ ⟨i,hi⟩).1 :=
    Equiv.Perm.subtypeCongr.left_apply τ _ hi
  refine ⟨π,?_,?_,?_⟩
  · intro i hi
    exact Equiv.Perm.subtypeCongr.right_apply τ _ hi.not_ge
  · intro i hi
    rw [atFree i hi]
    exact (τ ⟨i,hi⟩).2
  · intro i j hi ij
    have hj : base ≤ j.val := hi.trans (le_of_lt ij)
    rw [atFree i hi,atFree j hj]
    exact (compare _ _).mp (ranked (show (⟨i,hi⟩ : E)<⟨j,hj⟩ from ij))

variable {c a b : Fin N} {ref : Fin N → Fin N → Fin N → ℤ} {base : ℕ} {rules : List (Rule N)}

/-- A checked certificate can use both old-half-plane and sorted-ray
units. The resulting seven uses an inserted label and is convex in
both real drawings, with no angular-order hypothesis on the input. -/
theorem survives (checked : Audit c a b ref base rules)
    (valid : ∀ r ∈ rules, E107JointInsertion.valid base r = true)
    (refutation : ∀ d : Triple N → Bool, ¬∀ r ∈ rules, ∃ l ∈ E107JointInsertion.row base r, d l.1 = l.2)
    (units : ∀ {u v z}, Rule.halfplane u v z ∈ rules →
      (u=c ∧ v=a ∧ base ≤ z.val) ∨ (u=c ∧ base ≤ z.val ∧ z<v))
    (hc : c.val<base) (ha : a.val<base) (hinge : b.val<base) {m} (f : Fin N ↪ Fin m)
    {x y : Fin m → ℝ} {v : ℝ} (order : StrictMono x) (ab : f a < f b) (bc : f b < f c)
    (rise : y (f b)<v) (positive : 0 < turn (f b) false (x,y,v) (f a) (f b) (f c))
    (single : Single (f b) (x,y,v) {f a,f b,f c})
    (pattern : MatchesStationary c a b base rules (place x y ∘ f))
    (below : ∀ i : Fin N, base ≤ i.val → turn (f b) false (x,y,v) (f c) (f a) (f i)<0) :
    ∃ S ⊆ univ.map f, (∃ i : Fin N, base ≤ i.val ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f b) true (x,y,v)) S := by
  classical
  let p := place x y ∘ f
  have lo (i : Fin N) (hi : base ≤ i.val) : orient (p c) (p a) (p i)<0 :=
    (old_turn (f b) x y v ..) ▸ below i hi
  have reg (i j : Fin N) (hi : base ≤ i.val) (hj : base ≤ j.val) (ne : i≠j) :
      orient (p c) (p i) (p j)≠0 := by
    have ci : c≠i := by rintro rfl; exact hc.not_ge hi
    have cj : c≠j := by rintro rfl; exact hc.not_ge hj
    exact (old_turn (f b) x y v ..) ▸ (regular single _ _ _ (f.injective.ne ci)
      (f.injective.ne cj) (f.injective.ne ne)).1
  obtain ⟨π,fixes,keeps,sorted⟩ := sort_extras base c a p (order (ab.trans bc)) lo reg
  let g := π.toEmbedding.trans f
  have fixedAt (i : Fin N) (hi : i.val<base) : g i=f i := congrArg f (fixes i hi)
  have ga := fixedAt a ha
  have gb := fixedAt b hinge
  have gc := fixedAt c hc
  have fresh (i : Fin N) (hi : base ≤ i.val) : g i≠f b := by
    apply f.injective.ne
    intro eq
    exact hinge.not_ge (eq ▸ keeps i hi)
  have pattern' : MatchesStationary c a b base rules (place x y ∘ g) := by
    intro r hr d hd e he
    obtain ⟨li,lj,lk,_⟩ := stationary_checked checked hr hd he
    change Signed e.2 (orient (place x y (g e.1.1)) (place x y (g e.1.2.1)) (place x y (g e.1.2.2)))
    rw [fixedAt _ (li.trans hinge),fixedAt _ (lj.trans hinge),fixedAt _ (lk.trans hinge)]
    exact pattern _ hr _ hd _ he
  have below' (i : Fin N) (hi : base ≤ i.val) :
      turn (g b) false (x,y,v) (g c) (g a) (g i)<0 := by
    rw [gb,gc,ga]
    exact below (π i) (keeps i hi)
  have side (r : Rule N) (hr : r∈rules) : SideOK (place x (height (g b) true (x,y,v)) ∘ g) r := by
    cases r with
    | radial o i j k l mask => trivial
    | cyclic s => trivial
    | halfplane u w i =>
      change orient (place x (height (g b) true (x,y,v)) (g u)) (place x (height (g b) true (x,y,v)) (g w))
        (place x (height (g b) true (x,y,v)) (g i))<0
      rcases units hr with l|s
      · rw [l.1,l.2.1,gb,gc,ga,fixed x y v bc.ne',fixed x y v ab.ne,fixed x y v (fresh i l.2.2)]
        exact lo (π i) (keeps i l.2.2)
      · have hi := s.2.1
        have hw := hi.trans (le_of_lt s.2.2)
        rw [s.1,gb,gc,fixed x y v bc.ne',fixed x y v (fresh w hw),fixed x y v (fresh i hi)]
        have opposite : orient (p c) (p (π w)) (p (π i)) = -orient (p c) (p (π i)) (p (π w)) := by
          unfold orient; ring
        exact opposite.trans_lt (neg_lt_zero.mpr (sorted i w hi s.2.2))
  obtain ⟨S,sub,⟨i,hi,mem⟩,card,before,after⟩ := survives_of_sides checked valid refutation hinge g order
    (by simpa only [ga,gb] using ab) (by simpa only [gb,gc] using bc)
    (by simpa only [gb] using rise) (by simpa only [ga,gb,gc] using positive)
    (by simpa only [ga,gb,gc] using single) pattern' below' side
  refine ⟨S,?_,⟨π i,keeps i hi,mem⟩,card,before,by simpa only [gb] using after⟩
  intro j hj
  obtain ⟨l,_,rfl⟩ := mem_map.mp (sub hj)
  exact mem_map_of_mem f (mem_univ (π l))

#print axioms sort_extras
#print axioms survives
end E107ManyWedgeWall
