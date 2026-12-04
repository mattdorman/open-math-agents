import NestedWallCompletion
import OldWallHexagon
import RealWallEdge

/-! # Which fully reversed sides can occur at a critical real flip?

An old heptagon containing the changing triple provides the old supported
hexagon. If a reversed side contains both five-chains, another old heptagon
omits b and remains convex after the flip. For 26 reversed points the same
conclusion follows from the explicit mixed 26-point premise.
-/

namespace E107ReversedRealWall
open Finset SignType E107AdjacentHull E107MutationWall E107OppositeWallEdge
open E107RationalWall E107RealWallEdge E107EdgeChainChart E107NestedWallCompletion

def BothFive {k I} (D : I → I → I → ℝ) (P : Fin (k+1) → I) : Prop :=
  (∃ f : Fin 5 ↪o Fin (k+1), ∀ i j l, i<j → j<l → 0 < D (P (f i)) (P (f j)) (P (f l))) ∧
  (∃ f : Fin 5 ↪o Fin (k+1), ∀ i j l, i<j → j<l → D (P (f i)) (P (f j)) (P (f l)) < 0)

theorem real_survivor {n k : ℕ} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (oldSeven : ∃ S : Finset (Fin n), S.card=7 ∧ ({a,b,c} : Finset (Fin n)) ⊆ S ∧ Polygon b (x,y,v) S)
    (P : Fin (k+1) → Fin n) (pb : ∀ i, P i ≠ b) (side : ∀ i, 0 < turn b false (x,y,v) c a (P i))
    (forward : ∀ i j, i<j → 0 < turn b false (x,y,v) c (P i) (P j))
    (back : ∀ i j, i<j → 0 < turn b false (x,y,v) a (P j) (P i))
    (evidence : BothFive (turn b false (x,y,v)) P ∨ (k=25 ∧ Mixed26)) :
    ∃ S : Finset (Fin n), b ∉ S ∧ S.card=7 ∧
      Polygon b (x,y,v) S ∧ Polygon b (x,height b true (x,y,v),v) S := by
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  obtain ⟨T,size,contains,polygon⟩ := oldSeven
  obtain ⟨U,us,sz,below,hex⟩ := E107OldWallHexagon.old_supported_hexagon wall (subset_univ T) size contains
    ((old T).mp polygon)
  let M := (univ.erase b).map p
  have sub : M ⊆ univ.map p := map_subset_map.mpr (erase_subset _ _)
  have regular : GP M := fun u hu v hv w hw => wall.before _ (sub hu) _ (sub hv) _ (sub hw)
  have mem {i : Fin n} (h : i ≠ b) : p i ∈ M := mem_map_of_mem p (mem_erase.mpr ⟨h,mem_univ i⟩)
  let z := p ∘ P
  have pos {i j l} (h : 0 < turn b false (x,y,v) i j l) : 0 < area (p i) (p j) (p l) :=
    sign_eq_one_iff.mp ((signs i j l).symm.trans (sign_pos h))
  have neg {i j l} (h : turn b false (x,y,v) i j l < 0) : area (p i) (p j) (p l) < 0 :=
    sign_eq_neg_one_iff.mp ((signs i j l).symm.trans (sign_neg h))
  have on_side (i) : 0 < area (p c) (p a) (z i) := pos (side i)
  have fwd : E107ChainForcing.Angular (p c) z := fun i j ij => pos (forward i j ij)
  have rev (i j) (ij : i<j) : 0 < area (p a) (z j) (z i) := pos (back i j ij)
  have actual : ∃ H ⊆ M, H.card=7 ∧ E107AdjacentHull.Poly H := by
    rcases evidence with ⟨⟨f,cup⟩,⟨g,cap⟩⟩ | ⟨rfl,bound⟩
    · exact survivor_of_five_chains regular (mem bc.ne') (mem ab.ne) (p.injective.ne (ab.trans bc).ne')
        us (fun i => mem (pb i)) sz below hex on_side fwd rev
        ⟨f,fun i j l ij jl => (pos (cup i j l ij jl)).le⟩ ⟨g,fun i j l ij jl => neg (cap i j l ij jl)⟩
    · exact twenty_six_of_mixed_bound bound regular (mem bc.ne') (mem ab.ne) (p.injective.ne (ab.trans bc).ne')
        us (fun i => mem (pb i)) sz below hex on_side fwd rev
  obtain ⟨H,hm,hs,hp⟩ := actual
  obtain ⟨S,ss,rfl⟩ := subset_map_iff.mp hm
  have missing : b ∉ S := fun h => (mem_erase.mp (ss h)).1 rfl
  have away : ¬({a,b,c} : Finset (Fin n)) ⊆ S := fun h => missing (h (by simp))
  exact ⟨S,missing,by simpa using hs,(old S).mpr hp,
    (new S).mpr ((convex_unchanged wall.single (subset_univ S) away).mp hp)⟩

#print axioms real_survivor
end E107ReversedRealWall
