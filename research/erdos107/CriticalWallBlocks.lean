import RealWallEdge
import SkewWallThreshold

/-! # A replacement heptagon at a critical real wall

The two blocks consist of ordinary labels on the replacement side. Each is
internally aligned, and the blocks occur in opposite orders at the two ends
of the edge. The conclusion identifies a seven-set that is nonconvex before
the move and convex afterward.
-/

namespace E107CriticalWallBlocks
open Finset SignType E107AdjacentHull E107MutationWall E107OppositeWallEdge
open E107EdgeChainChart E107RationalWall E107RealWallEdge E107SkewWallFan E107SkewWallThreshold

private theorem lift_set {α : Type*} [DecidableEq α] {p : α ↪ Point}
    {M : Finset α} {H : Finset Point} (sub : H ⊆ M.map p) :
    ∃ S ⊆ M, S.map p = H := by
  refine ⟨M.filter (fun i => p i ∈ H),filter_subset _ _,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp hi).2
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hz)
    exact mem_map_of_mem p (mem_filter.mpr ⟨hi,hz⟩)

/-- Apply either outcome of a supporting-edge test to a critical wall.
The second geometric outcome, a stationary polygon omitting b, contradicts
criticality. The first gives a newly convex polygon containing the triple. -/
theorem gained_at_wall {α : Type*} [DecidableEq α] {p q : α ↪ Point}
    {M : Finset α} {a b c : α} {n : ℕ} (wall : VerticalFlip p q M a b c) (hn : 4 ≤ n)
    (critical : ∀ S ⊆ M, S.card = n → ConvexSet p S → b ∈ S)
    (witness : (∃ H ⊆ M.map p, p b ∉ H ∧ H.card=n-1 ∧ E107AdjacentHull.Poly H ∧ Edge H (p c) (p a)) ∨
      ∃ G ⊆ M.map p, p b ∉ G ∧ G.card=n ∧ E107AdjacentHull.Poly G) :
    ∃ S ⊆ M, S.card=n ∧ ({a,b,c} : Finset α) ⊆ S ∧ ConvexSet q S ∧ ¬ConvexSet p S := by
  rcases witness with ⟨H,hm,bh,size,poly,edge⟩|⟨G,gm,bg,size,poly⟩
  · obtain ⟨E,em,rfl⟩ := lift_set hm
    have be : b ∉ E := fun h => bh (mem_map_of_mem p h)
    obtain ⟨K,km,sep,ks,faces,absent⟩ := (exists_competing_core_iff_edge wall hn).mpr
      ⟨E,em,be,by simpa using size,poly,edge⟩
    have ab : a≠b := fun e => wall.left.ne (congrArg (fun i => (p i).1) e)
    have bc : b≠c := fun e => wall.right.ne (congrArg (fun i => (p i).1) e)
    have ac : a≠c := fun e => (wall.left.trans wall.right).ne (congrArg (fun i => (p i).1) e)
    have three : ({a,b,c} : Finset α).card=3 := by simp [ab,ac,bc]
    have inside := union_subset km wall.members
    have anyK : K.Nonempty := card_pos.mp (by omega)
    refine ⟨K ∪ {a,b,c},inside,?_,subset_union_right,
      (switch_core wall.before wall.after wall.single three sep inside anyK).mpr ⟨faces,absent⟩,absent⟩
    rw [card_union_of_disjoint sep,ks,three]
    omega
  · obtain ⟨S,sm,rfl⟩ := lift_set gm
    exact (bg (mem_map_of_mem p (critical S sm (by simpa using size) poly))).elim

/-- The angular comparisons in the original drawing, with the edge directed
from its first named endpoint u to v. -/
structure BlockOrders {I F : Type*} [LT F] [Zero F] {s t : ℕ}
    (D : I → I → I → F) (u v : I) (P : Fin s → I) (Q : Fin t → I) : Prop where
  aboveP : ∀ i, 0 < D u v (P i)
  aboveQ : ∀ i, 0 < D u v (Q i)
  up : ∀ i j, i<j → 0 < D u (P i) (P j)
  vp : ∀ i j, i<j → 0 < D v (P i) (P j)
  uq : ∀ i j, i<j → 0 < D u (Q i) (Q j)
  vq : ∀ i j, i<j → 0 < D v (Q i) (Q j)
  left : ∀ i j, 0 < D u (P i) (Q j)
  right : ∀ i j, 0 < D v (Q j) (P i)

/-- This statement applies directly to the two real endpoints of the flip.
Blocks containing any of the three minimal pairs force a replacement at a critical
wall, regardless of the other labels or their angular order. -/
theorem real_replacement_of_block_bounds {m s t : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (sizes : ForcingSizes s t)
    (P : Fin s → Fin m) (Q : Fin t → Fin m) (pb : ∀ i, P i ≠ b) (qb : ∀ i, Q i ≠ b)
    (blocks : BlockOrders (turn b false (x,y,v)) c a P Q)
    (critical : ∀ S : Finset (Fin m), S.card=7 → Polygon b (x,y,v) S → b ∈ S) :
    ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m)) ⊆ S ∧
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S := by
  have forces : BlockForces s t 7 := force_of_sizes sizes
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  have pos {i j k} (h : 0 < turn b false (x,y,v) i j k) : 0 < area (p i) (p j) (p k) :=
    sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
  have subset {l} (f : Fin l → Fin m) : points (p ∘ f) ⊆ univ.map p := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_map_of_mem p (mem_univ (f i))
  have outside {l} {f : Fin l → Fin m} (h : ∀ i, f i ≠ b) : p b ∉ points (p ∘ f) := by
    intro z
    obtain ⟨i,_,eq⟩ := mem_image.mp z
    exact h i (p.injective eq)
  have outcome := forces (a := p c) (c := p a) (p := p ∘ P) (q := p ∘ Q) (p.injective.ne (ab.trans bc).ne')
    (fun i => pos (blocks.aboveP i)) (fun i => pos (blocks.aboveQ i))
    (fun i j ij => pos (blocks.up i j ij)) (fun i j ij => pos (blocks.vp i j ij))
    (fun i j ij => pos (blocks.uq i j ij)) (fun i j ij => pos (blocks.vq i j ij))
    (fun i j => pos (blocks.left i j)) (fun i j => pos (blocks.right i j))
  have crit (S : Finset (Fin m)) (_ : S ⊆ univ) (hs : S.card=7) (hp : ConvexSet p S) :=
    critical S hs ((old S).mpr hp)
  suffices found : ∃ S ⊆ univ, S.card=7 ∧ ({a,b,c} : Finset (Fin m)) ⊆ S ∧ ConvexSet q S ∧ ¬ConvexSet p S by
    obtain ⟨S,_,size,inc,hq,hp⟩ := found
    exact ⟨S,size,inc,(new S).mpr hq,fun h => hp ((old S).mp h)⟩
  apply gained_at_wall wall (by decide : 4≤7) crit
  rcases outcome with ⟨f,size,poly,edge⟩|⟨G,gs,size,poly⟩
  · apply Or.inl
    let E := points (p ∘ (P ∘ f))
    have notE : p b ∉ E := outside (fun i => pb (f i))
    refine ⟨insert (p c) (insert (p a) E),insert_subset (mem_map_of_mem p (mem_univ c))
      (insert_subset (mem_map_of_mem p (mem_univ a)) (subset (P ∘ f))),?_,size,poly,edge⟩
    simp [p.injective.ne bc.ne,p.injective.ne ab.ne',notE]
  · exact Or.inr ⟨G,gs.trans (union_subset (subset P) (subset Q)),fun h =>
      (not_or.mpr ⟨outside pb,outside qb⟩) (mem_union.mp (gs h)),size,poly⟩

/-- The three minimal population pairs. -/
theorem real_replacement_of_blocks {m s t : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (sizes : (s=7 ∧ t=7) ∨ (s=11 ∧ t=2) ∨ (s=16 ∧ t=1))
    (P : Fin s → Fin m) (Q : Fin t → Fin m) (pb : ∀ i, P i ≠ b) (qb : ∀ i, Q i ≠ b)
    (blocks : BlockOrders (turn b false (x,y,v)) c a P Q)
    (critical : ∀ S : Finset (Fin m), S.card=7 → Polygon b (x,y,v) S → b ∈ S) :
    ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m)) ⊆ S ∧
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S := by
  apply real_replacement_of_block_bounds order ab bc rise positive single ?_ P Q pb qb blocks critical
  unfold ForcingSizes
  omega

#print axioms gained_at_wall
#print axioms real_replacement_of_block_bounds
#print axioms real_replacement_of_blocks
end E107CriticalWallBlocks
