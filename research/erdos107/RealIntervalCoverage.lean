import OppositeFourCoverage
import CriticalWallBlocks

/-! # A real wall with fourteen doubly covered aligned rays

At a single adjacent swap either member of the pair may be discarded.
Four old labels in common angular order suffice when fourteen of the
remaining rays each cross segments to two of those four. In particular,
fifteen doubly covered rays before the deletion always suffice. -/

namespace E107RealIntervalCoverage
open Finset SignType E107RationalWall E107RealWallEdge E107MutationWall E107OppositeWallEdge
open E107CriticalWallBlocks E107OppositeFour E107AdjacentHull

/-- For points on opposite sides of the line through the anchors, these
two strict comparisons put their joining segment through the open edge. -/
def Reaches {I : Type*} (D : I → I → I → ℝ) (a c x z : I) : Prop :=
  D a x z < 0 ∧ 0 < D c x z

/-- This conclusion identifies a seven-set surviving the wall or a newly
convex seven-set containing the changed triple. The second endpoint
order is needed only outside the discarded label. -/
theorem real_four_coverage {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b < v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (Z : Fin 4 → Fin m) (discard : Fin 17) (G : Finset (Fin 17))
    (size : 15≤G.card ∨ (14≤G.card ∧ discard∉G))
    (pb : ∀ i, P i≠b) (zb : ∀ j, Z j≠b)
    (above : ∀ i, 0<turn b false (x,y,v) c a (P i))
    (below : ∀ j, turn b false (x,y,v) c a (Z j)<0)
    (pa : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (pc : ∀ i j, i≠discard → j≠discard → i<j → 0<turn b false (x,y,v) a (P i) (P j))
    (za : ∀ i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j))
    (zc : ∀ i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j))
    (cover : ∀ i∈G, ∃ j k : Fin 4, j<k ∧
      Reaches (turn b false (x,y,v)) c a (P i) (Z j) ∧
      Reaches (turn b false (x,y,v)) c a (P i) (Z k)) :
    (∃ S : Finset (Fin m), b∉S ∧ S.card=7 ∧ Polygon b (x,y,v) S ∧ Polygon b (x,height b true (x,y,v),v) S) ∨
    ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m))⊆S ∧
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S := by
  classical
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  by_cases crit : ∀ S : Finset (Fin m), S.card=7 → Polygon b (x,y,v) S → b∈S
  · apply Or.inr
    have enough : 14 ≤ (G.erase discard).card := by
      by_cases hd : discard∈G
      · rw [card_erase_of_mem hd]
        rcases size with h|⟨_,h⟩
        · omega
        · exact (h hd).elim
      · rw [erase_eq_of_notMem hd]
        omega
    obtain ⟨T,sub,count⟩ := (G.erase discard).exists_subset_card_eq enough
    let f := T.orderEmbOfFin count
    have retained (i) := mem_erase.mp (sub (T.orderEmbOfFin_mem count i))
    have pos {i j k} (h : 0<turn b false (x,y,v) i j k) : 0<area (p i) (p j) (p k) :=
      sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
    have neg {i j k} (h : turn b false (x,y,v) i j k<0) : area (p i) (p j) (p k)<0 :=
      sign_eq_neg_one_iff.mp ((signs i j k).symm.trans (sign_neg h))
    let M := (univ.erase b).map p
    have member {i} (ib : i≠b) : p i∈M := mem_map_of_mem p (mem_erase.mpr ⟨ib,mem_univ _⟩)
    have within : M ⊆ univ.map p := map_subset_map.mpr (erase_subset _ _)
    have localGP : GP M := fun _ ht _ hu _ hw => wall.before _ (within ht) _ (within hu) _ (within hw)
    have avoids : p b ∉ M := by simp [M]
    have cross (i j) (h : Reaches (turn b false (x,y,v)) c a (P i) (Z j)) :
        Cross (p c) (p a) (p (P i)) (p (Z j)) := by
      exact (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pos (above i)) (neg (below j)))
        (neg h.1)) (pos h.2)).le
    have hits (i : Fin 14) := cover (f i) (retained i).2
    have outcome := opposite_four (p:=fun i => p (P (f i))) (z:=p ∘ Z) localGP
      (member bc.ne') (member ab.ne) (p.injective.ne (ab.trans bc).ne') (fun i => member (pb _))
      (fun j => member (zb _)) (fun i => pos (above _)) (fun j => neg (below _))
      (fun i j ij => pos (pa _ _ (f.strictMono ij)))
      (fun i j ij => pos (pc _ _ (retained i).1 (retained j).1 (f.strictMono ij)))
      (fun i j ij => pos (za _ _ ij)) (fun i j ij => pos (zc _ _ ij)) (by
        intro i; obtain ⟨j,k,lt,one,two⟩ := hits i
        exact ⟨j,k,lt,cross _ _ one,cross _ _ two⟩)
    suffices found : ∃ S ⊆ univ, S.card=7 ∧ ({a,b,c} : Finset (Fin m))⊆S ∧ ConvexSet q S ∧ ¬ConvexSet p S by
      obtain ⟨S,_,sz,incl,after,before⟩ := found
      exact ⟨S,sz,incl,(new _).mpr after,fun h => before ((old _).mp h)⟩
    apply gained_at_wall wall (by decide : 4≤7) (fun S _ sz h => crit S sz ((old _).mpr h))
    rcases outcome with ⟨H,sub,sz,conv,ed⟩|⟨H,sub,sz,conv⟩
    · exact Or.inl ⟨H,sub.trans within,fun h => avoids (sub h),sz,conv,ed⟩
    · exact Or.inr ⟨H,sub.trans within,fun h => avoids (sub h),sz,conv⟩
  · push Not at crit
    obtain ⟨S,sz,poly,away⟩ := crit
    have same := convex_unchanged wall.single (subset_univ S)
      (show ¬({a,b,c} : Finset (Fin m))⊆S from fun h => away (h (by simp)))
    exact Or.inl ⟨S,away,sz,poly,(new _).mpr (same.mp ((old _).mp poly))⟩

#print axioms real_four_coverage
end E107RealIntervalCoverage
