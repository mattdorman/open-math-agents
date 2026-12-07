import OppositePentagonPair
import QuartetNecessity

/-! # A rectangle for the two points across a pentagon edge

Normalize the edge to A=(0,0) and B=(1,0). The two ray coordinates
order points on the negative side by their views from the two anchors.
The pentagon's final ray at A and first ray at B select an open rectangle.
Inside it, strictly increasing pairs give the heptagon. A reversal of
the two orders places one point in the interior of the other's triangle
on the anchor edge.
-/
open private E107QuartetNecessity.in_triangle E107QuartetNecessity.interior from QuartetNecessity
namespace E107PentagonRectangle
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)

def A : Point := (0,0)
def B : Point := (1,0)
noncomputable def s (p : Point) : ℝ := -p.1 / p.2
noncomputable def t (p : Point) : ℝ := (1-p.1) / p.2
def InRect (u w p : Point) : Prop := s w < s p ∧ t p < t u
def Increases (x y : Point) : Prop := s x < s y ∧ t x < t y
def triangle (x : Point) : Set Point := convexHull ℝ {A,B,x}

private theorem atA {p q : Point} (hp : p.2≠0) (hq : q.2≠0) :
    orient A p q = (p.2*q.2)*(s q-s p) := by
  dsimp [A,orient,s]; field_simp [hp,hq]; ring

private theorem atB {p q : Point} (hp : p.2≠0) (hq : q.2≠0) :
    orient B p q = (p.2*q.2)*(t q-t p) := by
  dsimp [B,orient,t]; field_simp [hp,hq]; ring

private theorem positive_product {a b : ℝ} (negative : a<0) : 0<a*b ↔ b<0 :=
  ⟨fun h => neg_of_mul_pos_right h negative.le,mul_pos_of_neg_of_neg negative⟩

private theorem rotate (o p q : Point) : orient o p q = orient p q o := by unfold orient; ring

/-- The rectangular criterion uses just the four displayed determinants
and the sides of the points relative to AB. -/
theorem tests_iff_rectangle {u w x y : Point} (hu : 0<u.2) (hw : 0<w.2) (hx : x.2<0) (hy : y.2<0) :
    (0<orient A x y ∧ 0<orient x y B ∧ 0<orient A x w ∧ 0<orient y B u) ↔
      InRect u w x ∧ InRect u w y ∧ Increases x y := by
  have one : 0<orient A x y ↔ s x < s y := by
    rw [atA hx.ne hy.ne,mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg hx hy),sub_pos]
  have two : 0<orient x y B ↔ t x < t y := by
    rw [←rotate B x y,atB hx.ne hy.ne,mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg hx hy),sub_pos]
  have three : 0<orient A x w ↔ s w < s x := by
    rw [atA hx.ne hw.ne',positive_product (mul_neg_of_neg_of_pos hx hw),sub_neg]
  have four : 0<orient y B u ↔ t y < t u := by
    rw [rotate y B u,atB hu.ne' hy.ne,positive_product (mul_neg_of_pos_of_neg hu hy),sub_neg]
  rw [one,two,three,four]
  exact ⟨fun ⟨sx,ty,lo,hi⟩ => ⟨⟨lo,ty.trans hi⟩,⟨lo.trans sx,hi⟩,sx,ty⟩,
    fun ⟨rx,ry,incr⟩ => ⟨incr.1,incr.2,rx.1,ry.2⟩⟩

theorem positive_iff_rectangle {u v w x y : Point} (pentagon : Positive ![A,B,u,v,w])
    (hx : x.2<0) (hy : y.2<0) :
    Positive ![A,x,y,B,u,v,w] ↔ InRect u w x ∧ InRect u w y ∧ Increases x y := by
  have xlow : 0<orient A x B := by simpa [A,B,orient] using neg_pos.mpr hx
  have ylow : 0<orient A y B := by simpa [A,B,orient] using neg_pos.mpr hy
  have hu : 0<u.2 := by simpa [A,B,orient] using (show 0<orient A B u from pentagon 0 1 2 (by decide) (by decide))
  have hw : 0<w.2 := by simpa [A,B,orient] using (show 0<orient A B w from pentagon 0 1 4 (by decide) (by decide))
  exact (E107OppositePentagonPair.positive_iff pentagon xlow ylow).trans (tests_iff_rectangle hu hw hx hy)

private theorem halfspace_hull {a b x z o p : Point}
    (ha : 0≤orient o p a) (hb : 0≤orient o p b) (hx : 0≤orient o p x)
    (mem : z∈convexHull ℝ ({a,b,x}:Set Point)) : 0≤orient o p z := by
  apply convexHull_min (t:={q | 0≤orient o p q}) _ _ mem
  · intro q h
    rcases (show q=a ∨ q=b ∨ q=x from h) with rfl|rfl|rfl <;> assumption
  · intro q hq r hr m n hm hn total
    change 0≤orient o p (m • q+n • r)
    have affine : orient o p (m • q+n • r)=m*orient o p q+n*orient o p r := by
      dsimp [orient]
      rw [show n=1-m by linarith only [total]]
      ring
    rw [affine]; exact add_nonneg (mul_nonneg hm hq) (mul_nonneg hn hr)

/-- Three strict edge inequalities place a point in the ordinary
topological interior of the triangle, using its real convex hull. -/
private theorem inside_of_turns {x y : Point} (hx : x.2<0) (hy : y.2<0)
    (near : 0<orient A x y) (far : 0<orient x B y) : y∈interior (triangle x) := by
  let U : Set Point := {q | q.2<0 ∧ 0<orient A x q ∧ 0<orient x B q}
  have cont (o p : Point) : Continuous (fun z : Point => orient o p z) := by unfold orient; fun_prop
  have opened : IsOpen U := (isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt continuous_const (cont A x)).inter (isOpen_lt continuous_const (cont x B)))
  have incl : U⊆triangle x := by
    rintro q ⟨low,first,second⟩
    apply E107QuartetNecessity.in_triangle (a:=A) (b:=B) (c:=x) (by simp) (by simp) (by simp)
    have edge : orient A B x<0 := by simpa [A,B,orient] using hx
    have base : orient A B q<0 := by simpa [A,B,orient] using low
    have left : orient q B x<0 := by
      rw [show orient q B x= -orient x B q by unfold orient; ring]; exact neg_lt_zero.mpr second
    have right : orient A q x<0 := by
      rw [show orient A q x= -orient A x q by unfold orient; ring]; exact neg_lt_zero.mpr first
    exact ⟨mul_pos_of_neg_of_neg edge left,mul_pos_of_neg_of_neg edge right,mul_pos_of_neg_of_neg edge base⟩
  exact interior_maximal incl opened ⟨hy,near,far⟩

/-- For a regular pair below AB, the opposite coordinate orders are
equivalent to strict containment in the triangle with apex X. -/
theorem triangle_iff {x y : Point} (hx : x.2<0) (hy : y.2<0) (ds : s x≠s y) (dt : t x≠t y) :
    y∈interior (triangle x) ↔ s x < s y ∧ t y < t x := by
  have pos := mul_pos_of_neg_of_neg hx hy
  have rev := mul_pos_of_neg_of_neg hy hx
  constructor
  · intro inside
    have mem : y∈triangle x := interior_subset inside
    have repeatTurn (o p : Point) : orient o p o=0 ∧ orient o p p=0 := by constructor <;> unfold orient <;> ring
    have side : 0≤orient A x B := by simpa [A,B,orient] using hx.le
    have oppositeSide : 0≤orient x B A := by rwa [←rotate A x B]
    have near : 0≤orient A x y := halfspace_hull (repeatTurn A x).1.ge side (repeatTurn A x).2.ge mem
    have far : 0≤orient x B y := halfspace_hull oppositeSide (repeatTurn x B).2.ge (repeatTurn x B).1.ge mem
    rw [atA hx.ne hy.ne] at near
    rw [rotate x B y,atB hy.ne hx.ne] at far
    exact ⟨lt_of_le_of_ne (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left pos).mp near)) ds,
      lt_of_le_of_ne (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left rev).mp far)) dt.symm⟩
  · rintro ⟨left,right⟩
    apply inside_of_turns hx hy
    · rw [atA hx.ne hy.ne]; exact mul_pos pos (sub_pos.mpr left)
    · rw [rotate x B y,atB hy.ne hx.ne]; exact mul_pos rev (sub_pos.mpr right)

/-- Inside one rectangle, absence of an increasing pair in either
ordering is exactly nesting of the two triangles on AB. -/
theorem failure_iff_nested {u v w x y : Point} (pentagon : Positive ![A,B,u,v,w])
    (hx : x.2<0) (hy : y.2<0) (rx : InRect u w x) (ry : InRect u w y)
    (ds : s x≠s y) (dt : t x≠t y) :
    ¬(Positive ![A,x,y,B,u,v,w] ∨ Positive ![A,y,x,B,u,v,w]) ↔
      y∈interior (triangle x) ∨ x∈interior (triangle y) := by
  rw [positive_iff_rectangle pentagon hx hy,positive_iff_rectangle pentagon hy hx,
    triangle_iff hx hy ds dt,triangle_iff hy hx ds.symm dt.symm]
  rcases lt_or_gt_of_ne ds with hs|hs <;> rcases lt_or_gt_of_ne dt with ht|ht <;>
    simp [rx,ry,Increases,hs,ht,hs.not_gt,ht.not_gt]

#print axioms tests_iff_rectangle
#print axioms positive_iff_rectangle
#print axioms triangle_iff
#print axioms failure_iff_nested
end E107PentagonRectangle
