import MutationWall
import WallEdge

/-! # The supporting edge at a vertical mutation

Fix the two outer labels a,c and move the middle label b vertically so that
only the turn abc changes, from positive to negative. A competing core is
equivalent to an old convex polygon with directed edge c→a. The cardinality
of the ambient configuration plays no role in this local equivalence.
-/

namespace E107OppositeWallEdge

open Finset E107AdjacentHull E107MutationWall

variable {α : Type*} [DecidableEq α]

/-- A change of height at just the middle point, with exactly one changing turn. -/
structure VerticalFlip (p q : α ↪ Point) (M : Finset α) (a b c : α) : Prop where
  before : General p M
  after : General q M
  single : SingleFlip p q M {a,b,c}
  members : ({a,b,c} : Finset α) ⊆ M
  left : (p a).1 < (p b).1
  right : (p b).1 < (p c).1
  sameX : (q b).1 = (p b).1
  fixed : ∀ i ∈ M, i ≠ b → q i = p i
  positive : 0 < area (p a) (p b) (p c)

private theorem mixed_sign {k l r h u v : ℚ} (pk : 0 < k) (pl : 0 < l) (pr : 0 < r)
    (same : 0 < u * v) (mix : k * h = l * v + r * u) : 0 < h * v := by
  have vn : v ≠ 0 := by rintro rfl; simp at same
  apply (mul_pos_iff_of_pos_left pk).mp
  calc
    0 < l * v^2 + r * (u*v) := add_pos (mul_pos pl (sq_pos_of_ne_zero vn)) (mul_pos pr same)
    _ = (l * v + r * u) * v := by ring
    _ = k * (h * v) := by rw [← mix]; ring

/-- The interpolated position of b is on the open segment ac at the crossing.
An unchanged turn with an outside point has the sign of the long chord there. -/
theorem secant_agreement {a b c d y : Point} (left : a.1 < b.1) (right : b.1 < c.1)
    (sameX : d.1 = b.1) (pos : 0 < area a b c) (neg : area a d c < 0)
    (first : 0 < area a b y * area a d y) (second : 0 < area b c y * area d c y) :
    0 < area a c y * area a d y ∧ 0 < area a c y * area d c y := by
  have gap := sub_pos.mpr (neg.trans pos)
  have long := sub_pos.mpr (left.trans right)
  constructor
  · apply mixed_sign (mul_pos gap (sub_pos.mpr left)) (mul_pos long pos)
      (mul_pos long (neg_pos.mpr neg)) first
    unfold area
    rw [sameX]
    ring
  · apply mixed_sign (mul_pos gap (sub_pos.mpr right)) (mul_pos long pos)
      (mul_pos long (neg_pos.mpr neg)) second
    unfold area
    rw [sameX]
    ring

/-- The three pair-deletion tests and failure of the old full polygon are
equivalent to one old convex polygon on the opposite side of ac. -/
theorem competing_core_iff {p q : α ↪ Point} {M K : Finset α} {a b c : α}
    (wall : VerticalFlip p q M a b c) (km : K ⊆ M)
    (sep : Disjoint K ({a,b,c} : Finset α)) (nonempty : K.Nonempty) :
    (Eligible p K {a,b,c} ∧ ¬ConvexSet p (K ∪ {a,b,c})) ↔
      ConvexSet p (insert a (insert c K)) ∧ ∀ y ∈ K, area (p a) (p c) (p y) < 0 := by
  have ab : a ≠ b := fun e => (wall.left.ne (congrArg (fun i => (p i).1) e))
  have bc : b ≠ c := fun e => (wall.right.ne (congrArg (fun i => (p i).1) e))
  have ac : a ≠ c := fun e => ((wall.left.trans wall.right).ne (congrArg (fun i => (p i).1) e))
  have am : a ∈ M := wall.members (by simp)
  have bm : b ∈ M := wall.members (by simp)
  have cm : c ∈ M := wall.members (by simp)
  have qa := wall.fixed a am ab
  have qc := wall.fixed c cm bc.symm
  have outside {y : α} (hy : y ∈ K) : y ∉ ({a,b,c} : Finset α) := disjoint_left.mp sep hy
  have ak : a ∉ K := fun h => outside h (by simp)
  have bk : b ∉ K := fun h => outside h (by simp)
  have ck : c ∉ K := fun h => outside h (by simp)
  have cross : area (p a) (p b) (p c) * area (p a) (q b) (p c) < 0 := by
    simpa only [ite_true,qa,qc] using wall.single a am b bm c cm ab ac bc
  have neg := ((mul_neg_iff.mp cross).resolve_right (fun h => wall.positive.not_gt h.1)).2
  have agree : E107WallEdge.AgreesAlong (q a) (q b) (q c) (K.map q) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    have fresh {i : α} (h : i ∉ K) : i ≠ y := fun e => h (e ▸ hy)
    have qy := wall.fixed y (km hy) (fresh bk).symm
    have one : ({a,b,y} : Finset α) ≠ {a,b,c} := fun e => outside hy (e ▸ (by simp))
    have two : ({b,c,y} : Finset α) ≠ {a,b,c} := fun e => outside hy (e ▸ (by simp))
    have first := wall.single a am b bm y (km hy) ab (fresh ak) (fresh bk)
    have second := wall.single b bm c cm y (km hy) bc (fresh bk) (fresh ck)
    simp only [one,two,ite_false,qa,qc,qy] at first second ⊢
    exact secant_agreement wall.left wall.right wall.sameX wall.positive neg first second
  have cut := E107WallEdge.through_middle_iff wall.after (map_subset_map.mpr km)
    (mem_map_of_mem q am) (mem_map_of_mem q bm) (mem_map_of_mem q cm)
    (q.injective.ne ab) (q.injective.ne ac) (q.injective.ne bc)
    (by simpa using ak) (by simpa using bk) (by simpa using ck) agree
  have size : ({a,b,c} : Finset α).card = 3 := by simp [ab,ac,bc]
  rw [← switch_core wall.before wall.after wall.single size sep (union_subset km wall.members) nonempty]
  have full : K ∪ {a,b,c} = insert b (insert a (insert c K)) := by ext; simp; tauto
  have base := convex_unchanged wall.single (insert_subset am (insert_subset cm km))
    (show ¬ ({a,b,c} : Finset α) ⊆ insert a (insert c K) from
      fun h => (show b ∉ insert a (insert c K) by simp [ab.symm,bc,bk]) (h (by simp)))
  rw [full,base]
  unfold ConvexSet
  simp only [map_insert]
  rw [cut]
  apply and_congr_right
  intro _
  constructor
  · intro side y hy
    have qy := wall.fixed y (km hy) (fun eq => bk (eq ▸ hy))
    have sign := side (q y) (mem_map_of_mem q hy)
    rw [qa,qc,qy] at sign
    exact ((mul_pos_iff.mp sign).resolve_left (fun h => neg.not_gt h.1)).2
  · intro side z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    have qy := wall.fixed y (km hy) (fun eq => bk (eq ▸ hy))
    rw [qa,qc,qy]
    exact mul_pos_of_neg_of_neg neg (side y hy)

/-- For an n-gon the witness is exactly an old convex (n−1)-gon, omitting b,
with the directed supporting edge c→a. This also identifies the inverse map:
erase a and c from that polygon to recover its competing core. -/
theorem exists_competing_core_iff_edge {p q : α ↪ Point} {M : Finset α} {a b c : α} {n : ℕ}
    (wall : VerticalFlip p q M a b c) (hn : 4 ≤ n) :
    (∃ K ⊆ M, Disjoint K ({a,b,c} : Finset α) ∧ K.card = n-3 ∧
        Eligible p K {a,b,c} ∧ ¬ConvexSet p (K ∪ {a,b,c})) ↔
      ∃ H ⊆ M, b ∉ H ∧ H.card = n-1 ∧ ConvexSet p H ∧ Edge (H.map p) (p c) (p a) := by
  have ac : a ≠ c := fun e => (wall.left.trans wall.right).ne (congrArg (fun i => (p i).1) e)
  have ba : b ≠ a := fun e => wall.left.ne (congrArg (fun i => (p i).1) e.symm)
  have bc : b ≠ c := fun e => wall.right.ne (congrArg (fun i => (p i).1) e)
  have swap (y : α) : area (p c) (p a) (p y) = -area (p a) (p c) (p y) := by unfold area; ring
  have nonempty {K : Finset α} (size : K.card = n-3) : K.Nonempty :=
    card_pos.mp (by omega)
  constructor
  · rintro ⟨K, km, sep, size, core⟩
    obtain ⟨base, side⟩ := (competing_core_iff wall km sep (nonempty size)).mp core
    have out {i : α} (hi : i ∈ ({a,b,c} : Finset α)) : i ∉ K := fun hk => disjoint_left.mp sep hk hi
    have ak : a ∉ K := out (by simp)
    have bk : b ∉ K := out (by simp)
    have ck : c ∉ K := out (by simp)
    refine ⟨insert a (insert c K), insert_subset (wall.members (by simp))
      (insert_subset (wall.members (by simp)) km), by simp [ba,bc,bk], ?_, base, ?_⟩
    · rw [card_insert_of_notMem (by simp [ac,ak]),card_insert_of_notMem ck,size]; omega
    · refine ⟨mem_map_of_mem p (by simp),mem_map_of_mem p (by simp),p.injective.ne ac.symm,?_⟩
      intro z hz nc na
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      have inK : y ∈ K := by simpa [show y ≠ c from fun e => nc (congrArg p e),
        show y ≠ a from fun e => na (congrArg p e)] using hy
      rw [swap]
      exact neg_pos.mpr (side y inK)
  · rintro ⟨H, hm, bh, size, base, hc, ha, _, edge⟩
    have ah : a ∈ H := by simpa using ha
    have ch : c ∈ H := by simpa using hc
    let K := (H.erase a).erase c
    have kh : K ⊆ H := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
    have ck : c ∈ H.erase a := mem_erase.mpr ⟨ac.symm,ch⟩
    have ks : K.card = n-3 := by
      dsimp [K]
      rw [card_erase_of_mem ck,card_erase_of_mem ah,size]
      omega
    have sep : Disjoint K ({a,b,c} : Finset α) := by
      apply disjoint_left.mpr
      intro y hy inside
      rcases (by simpa only [mem_insert,mem_singleton] using inside : y=a ∨ y=b ∨ y=c) with rfl|rfl|rfl
      · exact (mem_erase.mp (mem_erase.mp hy).2).1 rfl
      · exact bh (kh hy)
      · exact (mem_erase.mp hy).1 rfl
    have recover : insert a (insert c K) = H := by
      dsimp [K]
      rw [insert_erase ck,insert_erase ah]
    refine ⟨K,kh.trans hm,sep,ks,(competing_core_iff wall (kh.trans hm) sep (nonempty ks)).mpr
      ⟨recover.symm ▸ base,?_⟩⟩
    intro y hy
    have sign := edge (p y) (mem_map_of_mem p (kh hy)) (p.injective.ne (mem_erase.mp hy).1)
      (p.injective.ne (mem_erase.mp (mem_erase.mp hy).2).1)
    exact neg_pos.mp ((swap y) ▸ sign)

#print axioms secant_agreement
#print axioms competing_core_iff
#print axioms exists_competing_core_iff_edge
end E107OppositeWallEdge
