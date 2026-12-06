import WedgeTenData

/-! A pair of stationary sixes completes any point in the indicated two
backward cones of the crowded-wedge drawing. -/
namespace E107TwoCrossingCones
open E107MutationSaturation (Point orient convex_of_order)
open E107WedgeTen (I pt turn cast_turn)
open scoped Classical

/-- A linear sign test on the vertex and both backward directions of a cone. -/
theorem sign_in_cone {o u v z a b : Point} (span : 0 < orient o u v)
    (left : orient o u z < 0) (right : 0 < orient o v z)
    (atO : 0 ≤ orient a b o) (atU : 0 ≤ orient a b o - orient a b u)
    (atV : 0 ≤ orient a b o - orient a b v)
    (strict : 0 < orient a b o ∨ 0 < orient a b o-orient a b u ∨ 0 < orient a b o-orient a b v) :
    0 < orient a b z := by
  have identity : orient o u v * orient a b z =
      orient o u v * orient a b o + orient o v z * (orient a b o - orient a b u) +
      (-orient o u z) * (orient a b o - orient a b v) := by
    simp only [orient]; ring
  apply (mul_pos_iff_of_pos_left span).mp
  rw [identity]
  have x := mul_nonneg span.le atO
  have y := mul_nonneg right.le atU
  have w := mul_nonneg (neg_nonneg.mpr left.le) atV
  rcases strict with h|h|h
  · linarith only [mul_pos span h, y, w]
  · linarith only [x, mul_pos right h, w]
  · linarith only [x, y, mul_pos (neg_pos.mpr left) h]

def hexagon (first : Bool) : Fin 6 → I :=
  if first then ![0,4,5,6,7,19] else ![1,0,19,26,27,28]
def origin (first : Bool) : I := if first then 0 else 1
def boundary (first : Bool) : I × I := if first then (2,4) else (16,18)
private def data (first : Bool) : Prop :=
  let o := origin first
  let u := (boundary first).1
  let v := (boundary first).2
  let H := hexagon first
  0 < turn o u v ∧ (∀ i j k : Fin 6, i<j → j<k → 0 < turn (H i) (H j) (H k)) ∧
  ∀ i j : Fin 6, i<j →
    let O := turn (H i) (H j) o
    let U := O - turn (H i) (H j) u
    let V := O - turn (H i) (H j) v
    0 ≤ O ∧ 0 ≤ U ∧ 0 ≤ V ∧ (0 < O ∨ 0 < U ∨ 0 < V)
private instance (b : Bool) : Decidable (data b) := by unfold data; infer_instance
set_option maxHeartbeats 0 in
private theorem table : ∀ b : Bool, data b := by decide +kernel

theorem cone_heptagon (b : Bool) (z : Point)
    (left : orient (pt (origin b)) (pt (boundary b).1) z < 0)
    (right : 0 < orient (pt (origin b)) (pt (boundary b).2) z) :
    ConvexIndependent ℝ (Fin.snoc (pt ∘ hexagon b) z : Fin 7 → Point) := by
  obtain ⟨span,tri,pairs⟩ := table b
  apply convex_of_order
  intro i j k ij jk
  refine Fin.lastCases ?_ (fun k => ?_) k jk
  · intro h
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt h)
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_trans ij j.castSucc_lt_last))
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
    have bounds := pairs i j (Fin.castSucc_lt_castSucc_iff.mp ij)
    apply sign_in_cone (o:=pt (origin b)) (u:=pt (boundary b).1) (v:=pt (boundary b).2)
      ?_ left right
    all_goals simp only [cast_turn]
    · exact_mod_cast bounds.1
    · exact_mod_cast bounds.2.1
    · exact_mod_cast bounds.2.2.1
    · exact_mod_cast bounds.2.2.2
    · exact_mod_cast span
  · intro h
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_trans h k.castSucc_lt_last))
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_trans ij j.castSucc_lt_last))
    simp only [Fin.snoc_castSucc,Function.comp_apply,cast_turn]
    exact_mod_cast tri i j k (Fin.castSucc_lt_castSucc_iff.mp ij) (Fin.castSucc_lt_castSucc_iff.mp h)

#print axioms cone_heptagon
end E107TwoCrossingCones
