import SeedFamilyCube
import ZeroCrossingSegments

/-! # The same thirteen opposite points at all eight seed corners

All eight integer configurations have exactly three genuine crossings
outside the eleven exceptions. The exhibited heptagon uses three flanks
and four opposite points.
-/
namespace E107SeedFamilyExample
open Finset
open E107MutationSaturation (Point orient convex_of_order)
open E107SeedFamily (I Corner integerCorner small Realizes area)
open E107StationaryLabels (FixedLabel Flank Old General Opposite crossingPairs)
open E107StationaryCrossingExceptions (stationaryExceptions SortedOld RankedExactly)

private def pairs : Array (ℤ × ℤ) :=
  #[(1,116),(3,96),(4,65),(5,78),(11,122),(10,107),(7,64),(9,82),(12,79),(13,81),(6,-23),(8,-101),(2,-56)]

def integerCloud (s : Corner) (i : FixedLabel) : ℤ × ℤ :=
  if h : i.val<19 then integerCorner s ⟨i.val,h⟩ else
  let a := pairs[i.val-19]!
  let y := 1000000000000000*a.1
  (3*y+a.2,y)

noncomputable def plane (s : Corner) (i : FixedLabel) : Point := ((integerCloud s i).1,(integerCloud s i).2)

private def D (s : Corner) (i j k : FixedLabel) :=
  ((integerCloud s j).1-(integerCloud s i).1)*((integerCloud s k).2-(integerCloud s i).2)-
  ((integerCloud s j).2-(integerCloud s i).2)*((integerCloud s k).1-(integerCloud s i).1)

private theorem castD (s : Corner) (i j k : FixedLabel) :
    orient (plane s i) (plane s j) (plane s k)=(D s i j k : ℝ) := by simp [plane,D,orient]

set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem gp_signs : ∀s i j k, i≠j → i≠k → j≠k → D s i j k ≠ 0 := by decide +kernel

theorem general (s : Corner) : General (plane s) := by
  intro i j k ij ik jk; rw [castD];exact_mod_cast gp_signs s i j k ij ik jk

theorem realizes_corner (s : Corner) : Realizes (integerCorner s) (plane s ∘ small) := by
  intro i j k nz
  have val (a : I) : integerCloud s (small a) = integerCorner s a := by simp [integerCloud,small,a.isLt]
  have same : D s (small i) (small j) (small k)=area (integerCorner s) i j k := by simp only [D,area,val]
  simp only [Function.comp_apply,castD,same]
  exact mul_self_pos.mpr (by exact_mod_cast nz)

private theorem side_signs : ∀s : Corner,
    (∀i : FixedLabel, Flank i → 0<D s 0 1 i) ∧
    (∀i : FixedLabel, Old i → D s 0 1 i<0) ∧
    (∀i j : FixedLabel, Old i → i<j → 0<D s 0 i j) ∧
    (∀r z : FixedLabel, Flank r → Old z → (D s 0 r z<0 ∧ 0<D s 1 r z ↔ r=2 ∧ (z=29 ∨ z=30 ∨ z=31))) := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem below (s : Corner) : Opposite (plane s) := by
  intro i hi;rw [castD];exact_mod_cast (side_signs s).2.1 i hi

theorem sorted (s : Corner) : SortedOld (plane s) := by
  intro i j hi ij;rw [castD];exact_mod_cast (side_signs s).2.2.1 i j hi ij

theorem crossed (s : Corner) : crossingPairs (plane s)={(2,29),(2,30),(2,31)} := by
  ext ⟨r,z⟩
  rw [E107StationaryLabels.mem_crossingPairs,mem_insert,mem_insert,mem_singleton,
    Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq]
  have iffAt (hr : Flank r) (hz : Old z) :
      ¬Disjoint (openSegment ℝ (plane s 0) (plane s 1)) (openSegment ℝ (plane s r) (plane s z)) ↔
        r=2 ∧ (z=29 ∨ z=30 ∨ z=31) := by
    have hi : 0<orient (plane s 0) (plane s 1) (plane s r) := by rw [castD];exact_mod_cast (side_signs s).1 r hr
    rw [E107ZeroCrossing.segments_meet_iff hi (below s z hz)]
    change (orient (plane s 0) (plane s r) (plane s z)<0 ∧ 0<orient (plane s 1) (plane s r) (plane s z)) ↔ _
    rw [castD,castD]
    exact_mod_cast (side_signs s).2.2.2 r z hr hz
  constructor
  · rintro ⟨hr,hz,meet⟩; rcases (iffAt hr hz).mp meet with ⟨rfl,h|h|h⟩ <;> subst z <;> simp
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      exact ⟨by decide,by decide,(iffAt (by decide) (by decide)).mpr (by decide)⟩

theorem three_outside (s : Corner) : RankedExactly 3 (plane s) := by
  refine ⟨Equiv.refl _,fun _ _ => rfl,sorted s,?_⟩
  change (crossingPairs (plane s) \ stationaryExceptions).card = 3
  rw [crossed]
  decide +kernel

/-- Three flanks and four old points in cyclic order; two of them are crossed-segment endpoints. -/
def seven : Fin 7 → FixedLabel := ![3,6,7,23,29,31,19]

private theorem turns : ∀s : Corner, ∀i j k : Fin 7, i<j → j<k → 0<D s (seven i) (seven j) (seven k) := by
  decide +kernel

theorem common_mixed_heptagon (s : Corner) : ConvexIndependent ℝ (plane s ∘ seven) := by
  apply convex_of_order
  intro i j k ij jk
  change 0 < orient (plane s (seven i)) (plane s (seven j)) (plane s (seven k))
  rw [castD]
  exact_mod_cast turns s i j k ij jk

#print axioms realizes_corner
#print axioms general
#print axioms three_outside
#print axioms common_mixed_heptagon
end E107SeedFamilyExample
