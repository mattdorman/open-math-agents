import OppositeWallEdge

/-! # The old hexagon at a vertical wall

Removing the middle label from a convex heptagon through the changing
triple gives a supported hexagon on the side opposite a replacement. -/

namespace E107OldWallHexagon

open Finset E107AdjacentHull E107OppositeWallEdge E107MutationWall

theorem old_supported_hexagon {α : Type*} [DecidableEq α] {p q : α ↪ Point}
    {M S : Finset α} {a b c : α} (wall : VerticalFlip p q M a b c)
    (inside : S ⊆ M) (size : S.card = 7) (inc : ({a,b,c} : Finset α) ⊆ S)
    (old : ConvexSet p S) :
    ∃ U ⊆ (M.erase b).map p, U.card = 4 ∧ (∀ z ∈ U, area (p c) (p a) z < 0) ∧
      E107AdjacentHull.Poly (insert (p c) (insert (p a) U)) := by
  let T : Finset α := {a,b,c}
  let K := S \ T
  have distinct (i j : α) (h : (p i).1 < (p j).1) : i ≠ j := fun e => h.ne (congrArg (fun k => (p k).1) e)
  have ab := distinct a b wall.left
  have bc := distinct b c wall.right
  have ac := distinct a c (wall.left.trans wall.right)
  have memA : a ∈ S := inc (by simp)
  have memC : c ∈ S := inc (by simp)
  have ks : K ⊆ S := sdiff_subset
  have restrict {D : Finset α} (sub : D ⊆ S) : ConvexSet p D := by
    have sub' := (map_subset_map (f := p)).mpr sub
    exact fun i hi j hj k hk l hl => old i (sub' hi) j (sub' hj) k (sub' hk) l (sub' hl)
  refine ⟨K.map p,map_subset_map.mpr ?_,?_,?_,?_⟩
  · intro i hi
    have off : i ∉ T := (mem_sdiff.mp hi).2
    exact mem_erase.mpr ⟨by rintro rfl; exact off (by simp [T]),inside (ks hi)⟩
  · have three : T.card = 3 := by simp [T,ab,bc,ac]
    rw [card_map,show K = S \ T from rfl,card_sdiff_of_subset inc,size,three]
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    have off : i ∉ T := (mem_sdiff.mp hi).2
    have ai : a ≠ i := by rintro rfl; exact off (by simp [T])
    have ci : c ≠ i := by rintro rfl; exact off (by simp [T])
    have nz := wall.before _ (mem_map_of_mem p (inside memA)) _ (mem_map_of_mem p (inside memC))
      _ (mem_map_of_mem p (inside (ks hi))) (p.injective.ne ac) (p.injective.ne ai) (p.injective.ne ci)
    have separate : Disjoint {i} T := disjoint_left.mpr (fun j hj ht => off (mem_singleton.mp hj ▸ ht))
    have single := singleton_subset_iff.mpr (ks hi)
    have full := restrict (union_subset single inc)
    have pos : 0 < area (p a) (p c) (p i) := by
      apply lt_of_le_of_ne _ nz.symm
      apply le_of_not_gt
      intro neg
      have core := (competing_core_iff wall (single.trans inside) separate (singleton_nonempty i)).mpr
        ⟨restrict (insert_subset memA (insert_subset memC single)), by simpa using neg⟩
      exact core.2 full
    rw [show area (p c) (p a) (p i) = -area (p a) (p c) (p i) by unfold area; ring]
    exact neg_lt_zero.mpr pos
  · have cut := restrict (insert_subset memC (insert_subset memA ks))
    simpa only [ConvexSet,map_insert] using cut

#print axioms old_supported_hexagon
end E107OldWallHexagon
