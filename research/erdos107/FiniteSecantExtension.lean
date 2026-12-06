import MutationGeometry
import Mathlib.Data.Fintype.EquivFin

/-! # One spare point for a finite ordinary planar configuration -/
namespace E107SecantExtension
open Finset
open E107MutationSaturation (Point orient)

/-- A finite set of distinct planar points has a point off all its secants.
Choose an abscissa avoiding the vertices, then an ordinate avoiding the
nonvertical secants at that abscissa. -/
theorem off_secants {ι : Type*} [Fintype ι] (p : ι → Point) (inj : Function.Injective p) :
    ∃ q : Point, ∀ i j, i≠j → orient (p i) (p j) q ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (univ.image fun i => (p i).1)
  let height (ij : ι × ι) : ℝ := (p ij.1).2 +
    ((p ij.2).2 - (p ij.1).2) * (x - (p ij.1).1) / ((p ij.2).1 - (p ij.1).1)
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (univ.image height)
  refine ⟨(x,y),?_⟩
  intro i j ij zero
  change ((p j).1-(p i).1)*(y-(p i).2)-((p j).2-(p i).2)*(x-(p i).1)=0 at zero
  by_cases dx : (p j).1 - (p i).1=0
  · have xx : x≠(p i).1 := fun e => hx (e ▸ mem_image_of_mem _ (mem_univ i))
    have yy : (p j).2≠(p i).2 := fun e => ij (inj (Prod.ext (sub_eq_zero.mp dx) e)).symm
    rw [dx,zero_mul,zero_sub,neg_eq_zero] at zero
    exact (mul_ne_zero (sub_ne_zero.mpr yy) (sub_ne_zero.mpr xx)) zero
  · have eq : height (i,j)=y := by
      dsimp [height]
      field_simp [dx]
      linarith only [zero,show ((p j).1-(p i).1)*(y-(p i).2) =
        y*((p j).1-(p i).1)-(p i).2*((p j).1-(p i).1) by ring]
    exact hy (eq ▸ mem_image_of_mem height (mem_univ (i,j)))

#print axioms off_secants
end E107SecantExtension
