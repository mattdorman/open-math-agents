import EdgeChainChart

/-! # Using a four-cup theorem on one side of a mutation edge

Baek's theorem (arXiv:2206.04260), reflected vertically and specialized to
seven, gives a four-cup or a convex heptagon on seventeen points. The chart
of the line through a,c puts one angular order along the x-axis. If both
endpoint orders agree, a four-cup in that chart gives a hexagon on edge ac.
-/

namespace E107WallEdgeChart
open Finset SignType E107AdjacentHull E107EdgeChainChart

private theorem affine_determinant {x y z X Y Z h k l : ℚ} (hn : h ≠ 0) (kn : k ≠ 0) (ln : l ≠ 0) :
    h*k*l * ((y/k-x/h)*(Z/l-X/h)-(Y/k-X/h)*(z/l-x/h)) =
      x*(Y*l-Z*k)-X*(y*l-z*k)+h*(y*Z-z*Y) := by
  field_simp
  ring

/-- Clearing the three positive denominators gives the determinant of the
projective transformation, the square of the reference triangle's area. -/
theorem chart_area {a c o u v w : Point}
    (hu : 0 < area a c u) (hv : 0 < area a c v) (hw : 0 < area a c w) :
    (area a c u * area a c v * area a c w) *
      area (chart a c o u) (chart a c o v) (chart a c o w) = (area a c o)^2 * area u v w := by
  change _ * ((area a o v / _ - area a o u / _) * (area c o w / _ - area c o u / _) -
    (area c o v / _ - area c o u / _) * (area a o w / _ - area a o u / _)) = _
  rw [affine_determinant hu.ne' hv.ne' hw.ne']
  unfold area
  ring

theorem chart_sign {a c o u v w : Point} (ho : 0 < area a c o)
    (hu : 0 < area a c u) (hv : 0 < area a c v) (hw : 0 < area a c w) :
    sign (area (chart a c o u) (chart a c o v) (chart a c o w)) = sign (area u v w) := by
  have eq := congrArg SignType.sign (chart_area (o := o) hu hv hw)
  simpa only [sign_mul,sign_pos hu,sign_pos hv,sign_pos hw,sign_pos (sq_pos_of_pos ho),
    one_mul,mul_one] using eq

theorem chart_polygon_iff {m} {a c o : Point} {p : Fin m → Point}
    (ho : 0 < area a c o) (height : ∀ i, 0 < area a c (p i)) :
    E107AdjacentHull.Poly (points (chart a c o ∘ p)) ↔ E107AdjacentHull.Poly (points p) := by
  have test (i j k l : Fin m) :
      0 ≤ four ((chart a c o ∘ p) i) ((chart a c o ∘ p) j) ((chart a c o ∘ p) k) ((chart a c o ∘ p) l) ↔
        0 ≤ four (p i) (p j) (p k) (p l) := by
    apply sign_nonneg_iff.symm.trans
    apply Iff.trans _ sign_nonneg_iff
    simp only [four,Function.comp_apply,sign_mul,chart_sign ho (height _) (height _) (height _)]
  constructor
  all_goals
    intro poly u hu v hv w hw z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
  · exact (test i j k l).mp (poly _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
      _ (mem_image_of_mem _ (mem_univ k)) _ (mem_image_of_mem _ (mem_univ l)))
  · exact (test i j k l).mpr (poly _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
      _ (mem_image_of_mem _ (mem_univ k)) _ (mem_image_of_mem _ (mem_univ l)))

/-- The projected configuration satisfies the ordinary x-order and general
position hypotheses of the four-cup-or-heptagon theorem. -/
theorem chart_regular {m} {a c o : Point} {p : Fin m → Point} (ho : 0 < area a c o)
    (height : ∀ i, 0 < area a c (p i)) (atA : ∀ i j, i < j → 0 < area a (p i) (p j))
    (gp : GP (points p)) :
    StrictMono (fun i => (chart a c o (p i)).1) ∧ GP (points (chart a c o ∘ p)) := by
  refine ⟨fun i j h => (ray_orders ho (height i) (height j)).1.mpr (atA i j h),?_⟩
  intro u hu v hv w hw uv uw vw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨k,_,rfl⟩ := mem_image.mp hw
  have nz := gp _ (mem_image_of_mem p (mem_univ i)) _ (mem_image_of_mem p (mem_univ j))
    _ (mem_image_of_mem p (mem_univ k)) (fun e => uv (congrArg (chart a c o) e))
    (fun e => uw (congrArg (chart a c o) e)) (fun e => vw (congrArg (chart a c o) e))
  intro zero
  apply nz
  exact sign_eq_zero_iff.mp ((chart_sign ho (height i) (height j) (height k)).symm.trans (sign_eq_zero_iff.mpr zero))

/-- Exact transfer, valid for any family size m. Specializing to m=17
matches the threshold in Baek's theorem. The heptagon uses only inner
vertices. The other alternative gives an actual six-vertex supporting polygon. -/
theorem four_cup_or_seven_iff {m} {a c o : Point} {p : Fin m → Point} (ac : a ≠ c)
    (ho : 0 < area a c o) (height : ∀ i, 0 < area a c (p i))
    (atA : ∀ i j, i < j → 0 < area a (p i) (p j)) (atC : ∀ i j, i < j → 0 < area c (p i) (p j)) :
    ((∃ f : Fin 4 ↪o Fin m, Turns (fun i => chart a c o (p (f i)))) ∨
      ∃ f : Fin 7 ↪o Fin m, E107AdjacentHull.Poly (points (fun i => chart a c o (p (f i))))) ↔
    ((∃ f : Fin 4 ↪o Fin m, let H := insert a (insert c (points (fun i => p (f i))))
       H.card = 6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) ∨
      ∃ f : Fin 7 ↪o Fin m, E107AdjacentHull.Poly (points (fun i => p (f i)))) := by
  apply or_congr
  · apply exists_congr
    intro f
    let q := fun i => p (f i)
    let H := insert a (insert c (points q))
    have hi (i) : 0 < area a c (q i) := height (f i)
    have ha (i j) (h : i < j) : 0 < area a (q i) (q j) := atA _ _ (f.strictMono h)
    have hc (i j) (h : i < j) : 0 < area c (q i) (q j) := atC _ _ (f.strictMono h)
    have side : Edge H a c := by
      refine ⟨by simp [H],by simp [H],ac,?_⟩
      intro z hz za zc
      have hz' : z ∈ points q := by simpa [H,za,zc] using hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz'
      exact hi i
    have cmp (i j k : Fin 4) :
        0 ≤ area (chart a c o (q i)) (chart a c o (q j)) (chart a c o (q k)) ↔ 0 ≤ area (q i) (q j) (q k) := by
      rw [← sign_nonneg_iff (a := area (chart a c o (q i)) (chart a c o (q j)) (chart a c o (q k))),
        ← sign_nonneg_iff (a := area (q i) (q j) (q k)),chart_sign ho (hi i) (hi j) (hi k)]
    constructor
    · intro cup
      exact ⟨card_with_edge ac hi ha,(polygon_iff_turns hi ha hc).mpr
        (fun i j k ij jk => (cmp i j k).mp (cup i j k ij jk)),side⟩
    · rintro ⟨_,poly,_⟩ i j k ij jk
      exact (cmp i j k).mpr ((polygon_iff_turns hi ha hc).mp poly i j k ij jk)
  · apply exists_congr
    intro f
    exact chart_polygon_iff ho (fun i => height (f i))

/-- Apply the reflected seven-point instance of Baek's theorem in the chart.
The external population theorem is an explicit argument. -/
theorem seventeen_on_one_side
    (baek : ∀ z : Fin 17 → Point, StrictMono (fun i => (z i).1) → GP (points z) →
      (∃ f : Fin 4 ↪o Fin 17, Turns (z ∘ f)) ∨ ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (z ∘ f)))
    {a c o : Point} {p : Fin 17 → Point} (ac : a ≠ c) (ho : 0 < area a c o) (gp : GP (points p))
    (height : ∀ i, 0 < area a c (p i)) (atA : ∀ i j, i < j → 0 < area a (p i) (p j))
    (atC : ∀ i j, i < j → 0 < area c (p i) (p j)) :
    (∃ f : Fin 4 ↪o Fin 17, let H := insert a (insert c (points (p ∘ f)))
       H.card = 6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) ∨
      ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (p ∘ f)) := by
  obtain ⟨order,regular⟩ := chart_regular ho height atA gp
  exact (four_cup_or_seven_iff ac ho height atA atC).mp (baek (chart a c o ∘ p) order regular)

#print axioms chart_area
#print axioms chart_regular
#print axioms four_cup_or_seven_iff
#print axioms seventeen_on_one_side
end E107WallEdgeChart
