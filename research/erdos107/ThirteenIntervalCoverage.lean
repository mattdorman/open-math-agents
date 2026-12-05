import RealIntervalCoverage

/-! # Thirteen old points in common endpoint order

Each replacement vertex reaches a consecutive interval of the old labels.
The four fixed old indices 3, 4, 8 and 9 meet every five-label interval at
least twice. The fourteen-ray theorem therefore applies even when the five
reached old labels vary from one replacement point to the next. -/

namespace E107ThirteenIntervals
open Finset E107RationalWall E107RealWallEdge E107RealIntervalCoverage
open scoped Classical

def guard : Fin 4 → Fin 13 := ![3,4,8,9]

private theorem guards_increase : StrictMono guard := by decide +kernel

private theorem hits_span : ∀ s t : Fin 13, s.val+4≤t.val →
    ∃ i j : Fin 4, i<j ∧ s≤guard i ∧ guard j≤t := by decide +kernel

/-- Four ordered guards cannot hit every four-label interval twice.
Already the intervals 0–3, 4–7 and 8–11 would require six guards. -/
theorem four_cannot_hit_four (g : Fin 4 → Fin 13) (inc : StrictMono g) :
    ¬∀ t : Fin 10, ∃ i j : Fin 4, i<j ∧ t.val≤(g i).val ∧ (g j).val<t.val+4 := by
  intro all
  obtain ⟨a,b,ab,_,bEnd⟩ := all 0
  obtain ⟨c,d,cd,cStart,dEnd⟩ := all 4
  obtain ⟨e,f,ef,eStart,_⟩ := all 8
  have bc : b<c := inc.lt_iff_lt.mp (show (g b).val<(g c).val by
    change (g b).val<4 at bEnd; change 4≤(g c).val at cStart; omega)
  have de : d<e := inc.lt_iff_lt.mp (show (g d).val<(g e).val by
    change (g d).val<8 at dEnd; change 8≤(g e).val at eStart; omega)
  omega

theorem guards_hit {S : Finset (Fin 13)} (size : 5≤S.card)
    (interval : ∀ i∈S, ∀ k∈S, ∀j, i≤j → j≤k → j∈S) :
    ∃ i j : Fin 4, i<j ∧ guard i∈S ∧ guard j∈S := by
  obtain ⟨T,sub,count⟩ := S.exists_subset_card_eq size
  let f := T.orderEmbOfFin count
  have member (i) : f i∈S := sub (T.orderEmbOfFin_mem count _)
  have a := f.strictMono (show (0 : Fin 5)<1 by decide)
  have b := f.strictMono (show (1 : Fin 5)<2 by decide)
  have c := f.strictMono (show (2 : Fin 5)<3 by decide)
  have d := f.strictMono (show (3 : Fin 5)<4 by decide)
  obtain ⟨i,j,ij,low,high⟩ := hits_span (f 0) (f 4) (by omega)
  have inner := (guards_increase ij).le
  exact ⟨i,j,ij,interval _ (member _) _ (member _) _ low (inner.trans high),
    interval _ (member _) _ (member _) _ (low.trans inner) high⟩

noncomputable def reached {I : Type*} {n : ℕ} (D : I → I → I → ℝ)
    (a c p : I) (z : Fin n → I) : Finset (Fin n) := univ.filter fun j => Reaches D a c p (z j)

/-- For opposite half-planes, the two endpoint tests for crossing are
respectively a suffix and a prefix in common old angular order. -/
theorem reached_interval {m n} {b A C P : Fin m} {x y : Fin m → ℝ} {v : ℝ} {Z : Fin n → Fin m}
    (above : 0<turn b false (x,y,v) A C P)
    (below : ∀ j, turn b false (x,y,v) A C (Z j)<0)
    (za : ∀ i j, i<j → 0<turn b false (x,y,v) A (Z i) (Z j))
    (zc : ∀ i j, i<j → 0<turn b false (x,y,v) C (Z i) (Z j)) :
    let S := reached (turn b false (x,y,v)) A C P Z
    ∀ i∈S, ∀ k∈S, ∀j, i≤j → j≤k → j∈S := by
  dsimp only
  intro i hitI k hitK j ij jk
  rcases ij.eq_or_lt with rfl|ij
  · exact hitI
  rcases jk.eq_or_lt with rfl|jk
  · exact hitK
  let D := turn b false (x,y,v)
  have hitL : Reaches D A C P (Z i) := (mem_filter.mp hitI).2
  have hitR : Reaches D A C P (Z k) := (mem_filter.mp hitK).2
  have left : D A C (Z i)*D A P (Z j) =
      D A C (Z j)*D A P (Z i) + D A C P * D A (Z i) (Z j) := by dsimp [D,turn]; ring
  have right : D A C (Z j)*D C P (Z k) =
      D A C (Z k)*D C P (Z j) + D A C P * D C (Z j) (Z k) := by dsimp [D,turn]; ring
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,?_⟩
  · have h : 0<D A C (Z i)*D A P (Z j) := left ▸ add_pos (mul_pos_of_neg_of_neg (below j) hitL.1) (mul_pos above (za i j ij))
    exact (mul_pos_iff.mp h).resolve_left (fun bad => bad.1.not_gt (below i)) |>.2
  · have h : D A C (Z k)*D C P (Z j)<0 := by
      have l := mul_neg_of_neg_of_pos (below j) hitR.2
      have r := mul_pos above (zc j k jk)
      linarith only [left,right,l,r]
    exact (mul_neg_iff.mp h).resolve_left (fun bad => bad.1.not_gt (below k)) |>.2

/-- With thirteen old points in common endpoint order it suffices to
count how many each selected ray reaches. No particular old indices need
be supplied for each replacement label. -/
theorem real_thirteen_coverage {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b < v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (Z : Fin 13 → Fin m) (discard : Fin 17) (G : Finset (Fin 17))
    (size : 15≤G.card ∨ (14≤G.card ∧ discard∉G))
    (pb : ∀ i, P i≠b) (zb : ∀ j, Z j≠b)
    (above : ∀ i, 0<turn b false (x,y,v) c a (P i))
    (below : ∀ j, turn b false (x,y,v) c a (Z j)<0)
    (pa : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (pc : ∀ i j, i≠discard → j≠discard → i<j → 0<turn b false (x,y,v) a (P i) (P j))
    (za : ∀ i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j))
    (zc : ∀ i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j))
    (cover : ∀ i∈G, 5≤(reached (turn b false (x,y,v)) c a (P i) Z).card) :
    (∃ S : Finset (Fin m), b∉S ∧ S.card=7 ∧ Polygon b (x,y,v) S ∧ Polygon b (x,height b true (x,y,v),v) S) ∨
    ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m))⊆S ∧
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S := by
  apply real_four_coverage order ab bc rise positive single P (Z ∘ guard) discard G size pb
    (fun j => zb _) above (fun j => below _) pa pc (fun i j ij => za _ _ (guards_increase ij))
    (fun i j ij => zc _ _ (guards_increase ij))
  intro i mem
  obtain ⟨j,k,lt,first,last⟩ := guards_hit (cover i mem) (reached_interval (above i) below za zc)
  exact ⟨j,k,lt,(mem_filter.mp first).2,(mem_filter.mp last).2⟩

#print axioms guards_hit
#print axioms four_cannot_hit_four
#print axioms reached_interval
#print axioms real_thirteen_coverage
end E107ThirteenIntervals
