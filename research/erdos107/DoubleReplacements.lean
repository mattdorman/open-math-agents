import NestedHexagon
import PocketRepairs

/-! # Five replacements of both endpoints of a hexagon edge

Each candidate can separately replace either endpoint of the same edge and
lies on the polygon side of that edge. No test of three candidates is an input.
-/

namespace E107DoubleReplacements
open Finset E107AdjacentHull E107NestedHexagon E107PocketRepairs
open scoped Classical

theorem seven_from_endpoint_replacements {M R X : Finset Point} {a c : Point}
    (gp : GP M) (rm : R⊆M) (xm : X⊆M) (size : R.card=6) (old : E107AdjacentHull.Poly R)
    (edge : Edge R a c) (dis : Disjoint R X) (five : X.card=5)
    (side : ∀x∈X,0≤area a c x) (pairs : ∀x∈X,∀z∈X,x≠z → 0<four a c x z)
    (repair : ∀x∈X,E107AdjacentHull.Poly (insert x (R.erase a)) ∧ E107AdjacentHull.Poly (insert x (R.erase c))) :
    ∃H⊆M,H.card=7 ∧ E107AdjacentHull.Poly H := by
  classical
  let Y := (R.erase a).erase c
  have cr : c∈R.erase a := mem_erase.mpr ⟨edge.2.2.1.symm,edge.2.1⟩
  have ysize : Y.card=4 := by
    dsimp [Y]
    rw [card_erase_of_mem cr,card_erase_of_mem edge.1,size]
  have restored : insert a (insert c Y)=R := by
    rw [show insert c Y=R.erase a from insert_erase cr,insert_erase edge.1]
  have yr : Y⊆R := (erase_subset c _).trans (erase_subset a _)
  have cover : insert a (insert c (Y∪X))⊆M :=
    insert_subset (rm edge.1) (insert_subset (rm edge.2.1) (union_subset (yr.trans rm) xm))
  have fresh {x} (hx:x∈X) : x∉R := fun hr=>disjoint_left.mp dis hr hx
  by_cases success : ∃x∈X,E107AdjacentHull.Poly (insert x R)
  · obtain ⟨x,hx,h⟩:=success
    exact ⟨insert x R,insert_subset (xm hx) rm,by rw [card_insert_of_notMem (fresh hx),size],h⟩
  have frame : Nested a c Y X := by
    refine ⟨fun i hi j hj k hk=>gp i (cover hi) j (cover hj) k (cover hk),
      card_pos.mp (by omega),?_,restored.symm ▸ old,?_,pairs⟩
    · intro y hy
      obtain ⟨yc,hr⟩:=mem_erase.mp hy
      exact edge.2.2.2 y (yr hy) (mem_erase.mp hr).1 yc
    · intro x hx
      have inM:=insert_subset (xm hx) rm
      have g : GP (insert x R) := fun i hi j hj k hk=>gp i (inM hi) j (inM hj) k (inM hk)
      exact (pocket_iff_repairs_of_blocked g old (by omega) edge (fresh hx)
        (fun h=>success ⟨x,hx,h⟩) (side x hx)).mpr (repair x hx)
  obtain ⟨H,hm,sz,poly⟩:=seven_from_repair frame ysize five
  exact ⟨H,hm.trans cover,sz,poly⟩

#print axioms seven_from_endpoint_replacements
end E107DoubleReplacements
