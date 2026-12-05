import OppositePairLines

/-! # Stationary heptagons at a real single-swap wall

The two sets of labels omit the moving point. One may order the seventeen
from any opposite observer and the thirteen from the first selected vertex.
A common subsequence of seven in the view from the last vertex then
forces a heptagon present in both drawings. For thirteen observers the
density and reversed-triple tests in OppositePairLines give this subsequence.
-/

namespace E107RealOppositePairLines

open Finset SignType E107AdjacentHull E107EdgeChainChart E107RationalWall E107RealWallEdge
open E107MutationWall E107OppositeWallEdge E107OppositePairLines

/-- One common ray order on the seventeen and one stable subsequence on
the thirteen suffice, even if all the six-point windows at the original
anchors fail. The stationary heptagon uses only labels in the two groups. -/
theorem real_survivor {n : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin n) (Y : Fin 13 → Fin n) (pb : ∀ i, P i≠b) (yb : ∀ i, Y i≠b)
    (rays : ∀ k i j, i<j → 0 < turn b false (x,y,v) (Y k) (P i) (P j))
    (first : ∀ i j, i<j → 0 < turn b false (x,y,v) (P 0) (Y i) (Y j))
    (stable : StableSeven fun i j => 0 < turn b false (x,y,v) (P 16) (Y i) (Y j)) :
    ∃ S ⊆ univ.image P ∪ univ.image Y, b∉S ∧ S.card=7 ∧ Polygon b (x,y,v) S ∧
      Polygon b (x,height b true (x,y,v),v) S := by
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  have pos {i j k} (h : 0 < turn b false (x,y,v) i j k) : 0 < area (p i) (p j) (p k) :=
    sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
  obtain ⟨e,covers⟩ := stable
  have subP : points (p ∘ P) ⊆ univ.map p := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_map_of_mem p (mem_univ _)
  have gp : GP (points (p ∘ P)) := fun _ hi _ hj _ hk =>
    wall.before _ (subP hi) _ (subP hj) _ (subP hk)
  obtain ⟨H,sub,size,poly⟩ := seventeen_thirteen (p:=p ∘ P) (y:=p ∘ Y) gp
    (fun k i j ij => pos (rays k i j ij)) (fun i j ij => pos (first i j ij))
    ⟨e,fun i j ij => pos (covers i j ij)⟩
  let M := univ.image P ∪ univ.image Y
  have mapped : M.map p = points (p ∘ P) ∪ points (p ∘ Y) := by
    simp only [M, points, map_eq_image, image_union, image_image, Function.comp_def]
  obtain ⟨S,inside,rfl⟩ := subset_map_iff.mp (show H⊆M.map p from mapped.symm ▸ sub)
  have away : b∉S := by
    intro hit
    rcases mem_union.mp (inside hit) with yes|yes
    · obtain ⟨i,_,eq⟩ := mem_image.mp yes
      exact pb _ eq
    · obtain ⟨i,_,eq⟩ := mem_image.mp yes
      exact yb _ eq
  have proper : ¬({a,b,c} : Finset (Fin n))⊆S := fun h => away (h (by simp))
  exact ⟨S,inside,away,by simpa only [card_map] using size,(old S).mpr poly,
    (new S).mpr ((convex_unchanged wall.single (subset_univ S) proper).mp poly)⟩

#print axioms real_survivor

end E107RealOppositePairLines
