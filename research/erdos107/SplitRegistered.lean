import SplitInteriorSurvivor
import FixedSwapRegistered

/-! # A recursively separated stationary heptagon in the registered plane

For a seven-point set, choose its leftmost vertex and sort the remaining
six by slope from that vertex. The four-point determinant condition makes
every increasing triple in this enumeration turn positively. Its seven
points are therefore convex independent in the ordinary real plane.
-/

namespace E107SplitRegistered
open Finset EuclideanGeometry E107SignedSplit E107RegisteredInsertion
open E107MutationSaturation (Point orient convex_of_order)
open E107FixedSwapStationary (GeneralOn)

private theorem geometry_on_span {p : ℕ → Point} {T : Tree} {z : ℕ} (ok : Realizes p T z) :
    Set.InjOn Prod.fst ((T.span z).image p : Set Point) ∧
    GeneralOn ((T.span z).image p : Set Point) := by
  constructor
  · intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with lt|same|gt
    · exact ((ok.2.1 i hi j hj lt).ne eq).elim
    · exact congrArg p same
    · exact ((ok.2.1 j hj i hi gt).ne eq.symm).elim
  · intro x hx y hy w hw xy xw yw zero
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    have ij : i≠j := fun h => xy (congrArg p h)
    have ik : i≠k := fun h => xw (congrArg p h)
    have jk : j≠k := fun h => yw (congrArg p h)
    have zero' : area (p i) (p j) (p k)=0 := zero
    have cyclic (a b c : Point) : area b c a=area a b c := by unfold area; ring
    have rev (a b c : Point) : area c b a= -area a b c := by unfold area; ring
    have jki := (cyclic (p i) (p j) (p k)).trans zero'
    have kij := (cyclic (p j) (p k) (p i)).trans jki
    have kji : area (p k) (p j) (p i)=0 := by rw [rev,zero',neg_zero]
    have jik := (cyclic (p k) (p j) (p i)).trans kji
    have ikj := (cyclic (p j) (p i) (p k)).trans jik
    rcases lt_or_gt_of_ne ij with h|h <;> rcases lt_or_gt_of_ne ik with g|g <;>
      rcases lt_or_gt_of_ne jk with t|t
    all_goals first
      | exact ok.2.2 i hi j hj k hk (by omega) (by omega) zero'
      | exact ok.2.2 j hj k hk i hi (by omega) (by omega) jki
      | exact ok.2.2 k hk i hi j hj (by omega) (by omega) kij
      | exact ok.2.2 k hk j hj i hi (by omega) (by omega) kji
      | exact ok.2.2 j hj i hi k hk (by omega) (by omega) jik
      | exact ok.2.2 i hi k hk j hj (by omega) (by omega) ikj

/-- A successful four-point test on seven real points with distinct
abscissae and no three collinear certifies convex independence. -/
theorem independent_of_quartets {H : Finset Point} (size : H.card=7)
    (distinctX : Set.InjOn Prod.fst (H : Set Point)) (general : GeneralOn (H : Set Point))
    (poly : GeometricPolygon H) : ConvexIndependent ℝ ((↑) : H → Point) := by
  classical
  obtain ⟨o,oh,leftmost⟩ := H.exists_min_image Prod.fst (card_pos.mp (by omega))
  let P := H.erase o
  have other {x : Point} (hx : x∈P) : x≠o ∧ x∈H := mem_erase.mp hx
  have dx {x : Point} (hx : x∈P) : 0 < x.1-o.1 := by
    refine sub_pos.mpr (lt_of_le_of_ne (leftmost x (other hx).2) ?_)
    exact fun e => (other hx).1 (distinctX oh (other hx).2 e).symm
  let slope (x : Point) := (x.2-o.2)/(x.1-o.1)
  have cmp {x y : Point} (hx : x∈P) (hy : y∈P) : slope x < slope y ↔ 0<orient o x y := by
    unfold slope orient
    rw [div_lt_div_iff₀ (dx hx) (dx hy)]
    ring_nf
    constructor <;> intro h <;> linarith
  have key_inj : Set.InjOn slope (P : Set Point) := by
    intro x hx y hy eq
    by_contra diff
    have nz := general o oh x (other hx).2 y (other hy).2 (other hx).1.symm (other hy).1.symm diff
    rcases lt_or_gt_of_ne nz with neg | pos
    · have back : 0<orient o y x := by rw [show orient o y x= -orient o x y by unfold orient; ring]; exact neg_pos.mpr neg
      exact ((cmp hy hx).mpr back).ne eq.symm
    · exact ((cmp hx hy).mpr pos).ne eq
  let K := P.image slope
  have card : K.card=6 := by rw [card_image_of_injOn key_inj,card_erase_of_mem oh,size]
  let e := K.orderEmbOfFin card
  have choose (i : Fin 6) : ∃ x∈P, slope x=e i := mem_image.mp (K.orderEmbOfFin_mem card i)
  choose f hf key using choose
  have mono : StrictMono (slope ∘ f) := by intro i j h; change slope (f i)<slope (f j); rw [key,key]; exact e.strictMono h
  have inj : Function.Injective f := fun _ _ eq => mono.injective (congrArg slope eq)
  have ray {i j : Fin 6} (h : i<j) : 0 < orient o (f i) (f j) := (cmp (hf i) (hf j)).mp (mono h)
  have inner {i j k : Fin 6} (ij : i<j) (jk : j<k) : 0<orient (f i) (f j) (f k) := by
    have nz := general (f i) (other (hf i)).2 (f j) (other (hf j)).2 (f k) (other (hf k)).2
      (inj.ne ij.ne) (inj.ne (ij.trans jk).ne) (inj.ne jk.ne)
    have test := poly _ oh _ (other (hf i)).2 _ (other (hf j)).2 _ (other (hf k)).2
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left (mul_pos (mul_pos (ray ij) (ray (ij.trans jk))) (ray jk))).mp test) nz.symm
  let q : Fin 7 → Point := Fin.cons o f
  have turns : ∀ i j k : Fin 7, i<j → j<k → 0<orient (q i) (q j) (q k) := by
    intro i j k ij jk
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp only [q,Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
      first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim | exact ray jk | exact inner ij jk
  have ind := convex_of_order turns
  have sub : univ.image q ⊆ H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    cases i using Fin.cases with
    | zero => exact oh
    | succ j => exact (other (hf j)).2
  have full : univ.image q=H := eq_of_subset_of_card_le sub (by simp [card_image_of_injective _ ind.injective,size])
  have range : Set.range q = (H : Set Point) := by rw [←full]; simp
  have result : ConvexIndependent ℝ ((↑) : Set.range q → Point) := ind.range
  rw [range] at result
  exact result

/-- A stationary split drawing with the indicated interior reversal already
contains a convex heptagon in formal-conjectures' Euclidean plane. -/
theorem registered_interior_swap (q : ℕ → ℝ²) (T : Tree) (z : ℕ)
    (drawn : Realizes (coordinates ∘ q) T z) (size : T.size=32) {a c : ℕ}
    (am : a∈T.span z) (cm : c∈T.span z) (R : Fin 17 → ℕ) (rm : ∀ i,R i∈T.span z)
    (u v : Fin 17) (adj : v.val=u.val+1) (interior : 2 ≤ u.val ∧ u.val ≤ 13)
    (above : ∀ i, 0 < area (coordinates (q a)) (coordinates (q c)) (coordinates (q (R i))))
    (below : ∀ x∈T.span z, x≠a → x≠c → (∀i,R i≠x) →
      area (coordinates (q a)) (coordinates (q c)) (coordinates (q x)) < 0)
    (atA : ∀ i j : Fin 17, i<j → 0<area (coordinates (q a)) (coordinates (q (R i))) (coordinates (q (R j))))
    (reversal : 0 < area (coordinates (q c)) (coordinates (q (R v))) (coordinates (q (R u))))
    (atC : ∀ i j : Fin 17, i<j → (i≠u ∨ j≠v) →
      0 < area (coordinates (q c)) (coordinates (q (R i))) (coordinates (q (R j)))) :
    HasConvexNGon 7 (((T.span z).image q : Finset ℝ²) : Set ℝ²) := by
  let p := coordinates ∘ q
  obtain ⟨H,sub,seven,poly⟩ := E107SplitInteriorSurvivor.interior_swap_survivor p T z drawn size am cm R rm
    u v adj interior above below atA reversal atC
  obtain ⟨distinctX,general⟩ := geometry_on_span drawn
  apply E107FixedSwapRegistered.registered_output seven _ (independent_of_quartets seven
    (distinctX.mono (coe_subset.mpr sub)) (fun a ha b hb c hc => general _ (sub ha) _ (sub hb) _ (sub hc)) poly)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hx)
  simpa only [p,Function.comp_apply,LinearEquiv.symm_apply_apply] using mem_image_of_mem q hi

#print axioms independent_of_quartets
#print axioms registered_interior_swap
end E107SplitRegistered
