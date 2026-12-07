import HeptagonFan
import OpposedTriples

/-! # Extending a convex pentagon by two points across an edge

The pentagon starts with the directed edge from A to B. Two points X
and Y lie across this edge. Four strict orientations decide whether
inserting X and Y between the anchors gives a positive cyclic seven.
-/
namespace E107OppositePentagonPair
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)

/-- A positive test at the final flank ray implies the same test at
every earlier ray after AB in the angular order at A. -/
theorem earlier_near {a b x w w' : Point}
    (inside : 0 < orient a b w) (inside' : 0 < orient a b w')
    (earlier : w'=w ∨ 0 < orient a w' w)
    (xAcross : 0 < orient a x b) (hit : 0 < orient a x w) : 0 < orient a x w' := by
  rcases earlier with rfl|before
  · exact hit
  · have eq : orient a b w * orient a x w' =
        orient a b w' * orient a x w + orient a w' w * orient a x b := by unfold orient; ring
    exact (mul_pos_iff_of_pos_left inside).mp (eq.trans_gt (add_pos (mul_pos inside' hit) (mul_pos before xAcross)))

/-- At B the direction is reversed: a positive test at a flank ray
persists at every later ray on the pentagon side of the chord. -/
theorem later_far {a b y u u' : Point}
    (inside : 0 < orient a b u) (inside' : 0 < orient a b u')
    (later : u'=u ∨ 0 < orient b u u')
    (yAcross : 0 < orient a y b) (hit : 0 < orient y b u) : 0 < orient y b u' := by
  rcases later with rfl|after
  · exact hit
  · have eq : orient a b u * orient y b u' =
        orient b u u' * orient a y b + orient a b u' * orient y b u := by unfold orient; ring
    exact (mul_pos_iff_of_pos_left inside).mp (eq.trans_gt (add_pos (mul_pos after yAcross) (mul_pos inside' hit)))

theorem positive_iff {a b u v w x y : Point}
    (pentagon : Positive ![a,b,u,v,w]) (xAcross : 0 < orient a x b) (yAcross : 0 < orient a y b) :
    Positive ![a,x,y,b,u,v,w] ↔
      0 < orient a x y ∧ 0 < orient x y b ∧ 0 < orient a x w ∧ 0 < orient y b u := by
  constructor
  · intro all
    exact ⟨all 0 1 2 (by decide) (by decide),all 1 2 3 (by decide) (by decide),
      all 0 1 6 (by decide) (by decide),all 2 3 4 (by decide) (by decide)⟩
  · rintro ⟨atA,atB,near,far⟩
    have highU : 0 < orient a b u := pentagon 0 1 2 (by decide) (by decide)
    have highV : 0 < orient a b v := pentagon 0 1 3 (by decide) (by decide)
    have highW : 0 < orient a b w := pentagon 0 1 4 (by decide) (by decide)
    have xU := earlier_near highW highU (Or.inr (pentagon 0 2 4 (by decide) (by decide))) xAcross near
    have xV := earlier_near highW highV (Or.inr (pentagon 0 3 4 (by decide) (by decide))) xAcross near
    apply (E107HeptagonFan.positive_iff _).mp
    intro row
    fin_cases row
    · exact atA
    · exact xAcross
    · exact xU
    · exact xV
    · exact near
    · exact yAcross
    · exact highU
    · exact pentagon 0 2 3 (by decide) (by decide)
    · exact pentagon 0 3 4 (by decide) (by decide)
    · exact atB
    · exact far
    · exact pentagon 1 2 3 (by decide) (by decide)
    · exact pentagon 2 3 4 (by decide) (by decide)

theorem convex_of_tests {a b u v w x y : Point}
    (pentagon : Positive ![a,b,u,v,w]) (xAcross : 0 < orient a x b) (yAcross : 0 < orient a y b)
    (atA : 0 < orient a x y) (atB : 0 < orient x y b) (near : 0 < orient a x w) (far : 0 < orient y b u) :
    ConvexIndependent ℝ ![a,x,y,b,u,v,w] :=
  E107MutationSaturation.convex_of_order ((positive_iff pentagon xAcross yAcross).mpr ⟨atA,atB,near,far⟩)

#print axioms earlier_near
#print axioms later_far
#print axioms positive_iff
#print axioms convex_of_tests
end E107OppositePentagonPair
