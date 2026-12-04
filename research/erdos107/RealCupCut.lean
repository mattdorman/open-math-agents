import PentagonCut
import RealWallEdge

/-! # The two-cup sector criterion at a real vertical mutation -/

namespace E107RealCupCut
open Finset SignType E107AdjacentHull E107MutationWall E107OppositeWallEdge
open E107RationalWall E107RealWallEdge E107EdgeChainChart E107PentagonCut

/-- The second ray order moves the inner label of the swapped pair
from the beginning to the end. -/
def rotate : Fin 6 → Fin 6 := ![1,2,3,4,5,0]

/-- Old-label comparisons for a cut of the six rays. -/
structure RayCut {I : Type*} {m : ℕ} (D : I → I → I → ℝ) (w : Fin 6 → I) (y : Fin m → I) : Prop where
  rays : ∀ k i j, i<j → 0 < D (y k) (w i) (w j)
  forward : ∀ i j, i<j → 0 < D (w 2) (y i) (y j)
  backward : ∀ i j, i<j → D (w 3) (y i) (y j) < 0

/-- The six labels are (u,l,k,v,r,s) for obstructed cups (l,k,v,u)
and (u,v,r,s). The four turns below are all that is used from the cups.
If the two compatible ray cuts account for thirteen old labels, a
stationary heptagon exists in the original real plane and persists after
the move. The two sectors have separate enumerations. -/
theorem real_survivor {N m n : ℕ} {a b c : Fin N} {x y : Fin N → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (w : Fin 6 → Fin N) (Y : Fin m → Fin N) (Z : Fin n → Fin N)
    (wb : ∀ i, w i ≠ b) (yb : ∀ i, Y i ≠ b) (zb : ∀ i, Z i ≠ b)
    (A : 0 < turn b false (x,y,v) (w 0) (w 1) (w 2))
    (B : 0 < turn b false (x,y,v) (w 3) (w 4) (w 5))
    (C : 0 < turn b false (x,y,v) (w 1) (w 2) (w 3))
    (D : 0 < turn b false (x,y,v) (w 4) (w 5) (w 0))
    (first : RayCut (turn b false (x,y,v)) w Y)
    (second : RayCut (turn b false (x,y,v)) (w ∘ rotate) Z) (count : 13 ≤ m+n) :
    ∃ S : Finset (Fin N), b ∉ S ∧ S.card=7 ∧
      Polygon b (x,y,v) S ∧ Polygon b (x,height b true (x,y,v),v) S := by
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  let M := (univ.erase b).map p
  have pos {i j k} (h : 0 < turn b false (x,y,v) i j k) : 0 < area (p i) (p j) (p k) :=
    sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
  have neg {i j k} (h : turn b false (x,y,v) i j k < 0) : area (p i) (p j) (p k) < 0 :=
    sign_eq_neg_one_iff.mp ((signs i j k).symm.trans (sign_neg h))
  have support {j} {u : Fin j → Fin N} (away : ∀ i, u i ≠ b) : points (p ∘ u) ⊆ M := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_map_of_mem p (mem_erase.mpr ⟨away i,mem_univ _⟩)
  have transfer {j} {t : Fin 6 → Fin N} {u : Fin j → Fin N}
      (r : RayCut (turn b false (x,y,v)) t u) : MiddleRayCut (p ∘ t) (p ∘ u) :=
    ⟨fun i l k h => pos (r.rays i l k h),fun i k h => pos (r.forward i k h),
      fun i k h => neg (r.backward i k h)⟩
  have actual : ∃ H ⊆ M, H.card=7 ∧ E107AdjacentHull.Poly H := by
    rcases (show 7 ≤ m ∨ 7 ≤ n by omega) with enough|enough
    · obtain ⟨H,sub,ct,poly⟩ := (transfer first).seven (pos A) (pos B) enough
      exact ⟨H,sub.trans (union_subset (support wb) (support yb)),ct,poly⟩
    · obtain ⟨H,sub,ct,poly⟩ := (transfer second).seven (pos C) (pos D) enough
      exact ⟨H,sub.trans (union_subset (support (fun i => wb (rotate i))) (support zb)),ct,poly⟩
  obtain ⟨H,sub,ct,poly⟩ := actual
  obtain ⟨S,ss,rfl⟩ := subset_map_iff.mp sub
  have missing : b ∉ S := fun h => (mem_erase.mp (ss h)).1 rfl
  have away : ¬({a,b,c} : Finset (Fin N))⊆S := fun h => missing (h (by simp))
  exact ⟨S,missing,by simpa using ct,(old S).mpr poly,
    (new S).mpr ((convex_unchanged wall.single (subset_univ S) away).mp poly)⟩

#print axioms real_survivor
end E107RealCupCut
