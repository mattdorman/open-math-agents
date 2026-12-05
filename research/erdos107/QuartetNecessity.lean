import MutationGeometry

/-! # A signed necessary condition for planar convex independence

A negative product of the four increasing triple determinants puts one of
the four points strictly inside the triangle formed by the others.
The barycentric coordinates give a direct contradiction to convex independence. -/
namespace E107QuartetNecessity
open Finset E107MutationSaturation

def four (a b c d : Point) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

private def interior (a b c p : Point) : Prop :=
  0 < orient a b c * orient p b c ∧
  0 < orient a b c * orient a p c ∧
  0 < orient a b c * orient a b p

private theorem in_triangle {a b c p : Point} {S : Set Point}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (h : interior a b c p) : p ∈ convexHull ℝ S := by
  obtain ⟨hu,hv,hw⟩ := h
  let d := orient a b c
  have nz : d ≠ 0 := (mul_ne_zero_iff.mp hu.ne').1
  let u := orient p b c / d
  let v := orient a p c / d
  let w := orient a b p / d
  have pos (x : ℝ) (hx : 0<d*x) : 0<x/d := by
    rw [div_pos_iff,mul_pos_iff] at *
    exact hx.imp (fun z=>⟨z.2,z.1⟩) (fun z=>⟨z.2,z.1⟩)
  have sum : u+v+w=1 := by
    dsimp only [u,v,w]
    field_simp
    unfold d orient
    ring
  have combo : u • a + v • b + w • c = p := by
    apply Prod.ext
    · change u*a.1 + v*b.1 + w*c.1 = p.1
      dsimp only [u,v,w]; field_simp; unfold d orient; ring
    · change u*a.2 + v*b.2 + w*c.2 = p.2
      dsimp only [u,v,w]; field_simp; unfold d orient; ring
  let weights : Fin 3 → ℝ := ![u,v,w]
  let corners : Fin 3 → Point := ![a,b,c]
  have nonneg (i : Fin 3) (_ : i∈(univ : Finset (Fin 3))) : 0≤weights i := by
    fin_cases i <;> first | exact (pos _ hu).le | exact (pos _ hv).le | exact (pos _ hw).le
  have normalized : ∑ i ∈ univ, weights i=1 := by simpa [Fin.sum_univ_succ,weights,add_assoc] using sum
  have member (i : Fin 3) (_ : i∈(univ : Finset (Fin 3))) : corners i ∈ convexHull ℝ S := by
    apply subset_convexHull
    fin_cases i <;> assumption
  have mixed := (convex_convexHull ℝ S).sum_mem nonneg normalized member
  simpa [Fin.sum_univ_succ,weights,corners,←add_assoc,combo] using mixed

private theorem triangle_cases {A B C D : ℝ} (neg : A*B*C*D < 0) :
    (0<A*D ∧ 0<A*(-C) ∧ 0<A*B) ∨ (0<B*(-D) ∧ 0<B*C ∧ 0<B*A) ∨
    (0<C*D ∧ 0<C*B ∧ 0<C*(-A)) ∨ (0<D*C ∧ 0<D*(-B) ∧ 0<D*A) := by
  have sign (x : ℝ) (nz : x≠0) : (0<x ∧ ¬x<0) ∨ (x<0 ∧ ¬0<x) := by
    rcases lt_or_gt_of_ne nz with h|h
    · exact Or.inr ⟨h,h.not_gt⟩
    · exact Or.inl ⟨h,h.not_gt⟩
  have hA : A≠0 := by rintro rfl; simp at neg
  have hB : B≠0 := by rintro rfl; simp at neg
  have hC : C≠0 := by rintro rfl; simp at neg
  have hD : D≠0 := by rintro rfl; simp at neg
  rcases sign A hA with ⟨a,b⟩|⟨a,b⟩ <;> rcases sign B hB with ⟨c,d⟩|⟨c,d⟩ <;>
    rcases sign C hC with ⟨e,f⟩|⟨e,f⟩ <;> rcases sign D hD with ⟨g,h⟩|⟨g,h⟩ <;>
    simp_all only [mul_neg_iff,mul_pos_iff,neg_lt_zero,Left.neg_pos_iff,and_true,
      and_false,or_false,or_true]

private theorem strict_member {a b c p : Point} {S : Set Point}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (h : interior a b c p) :
    p ∈ convexHull ℝ (S \ {p}) := by
  have self1 (r t : Point) : orient r r t=0 := by unfold orient;ring
  have self2 (r t : Point) : orient r t r=0 := by unfold orient;ring
  have self3 (r t : Point) : orient r t t=0 := by unfold orient;ring
  have neA : a≠p := by rintro rfl; simp [interior,self1] at h
  have neB : b≠p := by rintro rfl; simp [interior,self1] at h
  have neC : c≠p := by rintro rfl; simp [interior,self3] at h
  exact in_triangle ⟨ha,neA⟩ ⟨hb,neB⟩ ⟨hc,neC⟩ h

/-- Every quartet of a convex-independent planar set has nonnegative determinant product. -/
theorem nonnegative {S : Set Point} (ind : ConvexIndependent ℝ ((↑) : S→Point))
    {a b c d : Point} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) : 0≤four a b c d := by
  apply le_of_not_gt; intro neg
  have extreme := convexIndependent_set_iff_notMem_convexHull_sdiff.mp ind
  have cyc (x y z : Point) : orient z x y = orient x y z := by unfold orient;ring
  have sw1 (x y z : Point) : orient y x z = -orient x y z := by unfold orient;ring
  have sw2 (x y z : Point) : orient x z y = -orient x y z := by unfold orient;ring
  rcases triangle_cases neg with h|h|h|h
  · exact extreme d hd (strict_member ha hb hc (by
      unfold interior; rw [cyc b c d,sw2 a c d]; exact h))
  · exact extreme c hc (strict_member ha hb hd (by
      unfold interior; rw [sw1 b c d]; exact h))
  · exact extreme b hb (strict_member ha hc hd (by
      unfold interior; rw [sw2 a b c]; exact h))
  · exact extreme a ha (strict_member hb hc hd (by
      unfold interior; rw [sw1 a b d,cyc c a b,cyc a b c]; exact h))

#print axioms nonnegative
end E107QuartetNecessity
