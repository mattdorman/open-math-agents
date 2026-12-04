import WallEdgeChart
import ChainForcing

/-! # A failed crossing chooses a common angular flank

Replacement-side intervals nest when one endpoint order is reversed.
An old-side point whose interval misses the outermost interval supports
the entire sequence, paired with one of the original edge endpoints.
-/
namespace E107MissedWallFlank
open E107AdjacentHull E107EdgeChainChart
open E107ChainForcing (Angular)
open scoped Classical

private theorem signed_gaps {a c o x y : Point} (hx : area a c x≠0) (hy : area a c y≠0) :
    (area a c x*area a c y)*((chart a c o y).1-(chart a c o x).1)=area a c o*area a x y ∧
    (area a c x*area a c y)*((chart a c o y).2-(chart a c o x).2)=area a c o*area c x y := by
  constructor <;> dsimp only [chart] <;> field_simp [hx,hy] <;> unfold area <;> ring

/-- A triple with exactly one point on the other side changes orientation
under the edge chart. The projective determinant is a positive square. -/
private theorem opposite_turn {a c o z x y : Point} (ho : 0<area a c o) (hz : area a c z<0)
    (hx : 0<area a c x) (hy : 0<area a c y)
    (negative : area (chart a c o z) (chart a c o x) (chart a c o y)<0) :
    0<area z x y := by
  have det {x y z X Y Z h k l : ℚ} (hn : h≠0) (kn : k≠0) (ln : l≠0) :
      h*k*l * ((y/k-x/h)*(Z/l-X/h)-(Y/k-X/h)*(z/l-x/h)) =
        x*(Y*l-Z*k)-X*(y*l-z*k)+h*(y*Z-z*Y) := by field_simp; ring
  have eq : (area a c z*area a c x*area a c y)*area (chart a c o z) (chart a c o x) (chart a c o y) =
      (area a c o)^2*area z x y := by
    change _ * ((area a o x / _ - area a o z / _) * (area c o y / _ - area c o z / _) -
      (area c o x / _ - area c o z / _) * (area a o y / _ - area a o z / _)) = _
    rw [det hz.ne hx.ne' hy.ne']
    unfold area
    ring
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos ho)).mp (eq ▸ mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz hx) hy) negative)

private theorem displacement (z p q : Point) :
    area z p q=(p.1-z.1)*(q.2-p.2)-(p.2-z.2)*(q.1-p.1) := by unfold area; ring

private theorem diagonal {a c o x : Point} (hx : area a c x≠0) :
    (chart a c o x).2+1-(chart a c o x).1=area a c o / area a c x := by
  dsimp only [chart]
  field_simp
  unfold area
  ring

/-- The southwest old-side point and a support the sequence in forward order. -/
theorem southwest_flank {n} {a c o z : Point} {p : Fin n → Point}
    (ho : 0<area a c o) (hp : ∀ i, 0<area a c (p i)) (hz : area a c z<0)
    (xx : StrictMono (fun i => (chart a c o (p i)).1))
    (yy : StrictAnti (fun i => (chart a c o (p i)).2))
    (sw : ∀ i, (chart a c o z).1<(chart a c o (p i)).1 ∧ (chart a c o z).2<(chart a c o (p i)).2) :
    (∀ i, 0<area z a (p i)) ∧ Angular z p ∧ Angular a p := by
  refine ⟨?_,?_,fun i j h => (ray_orders ho (hp i) (hp j)).1.mp (xx h)⟩
  · intro i
    have eq := (signed_gaps (o:=o) hz.ne (hp i).ne').1
    have neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz (hp i)) (sub_pos.mpr (sw i).1)
    have turn : area a z (p i)<0 := by
      by_contra! h
      exact (mul_nonneg ho.le h).not_gt (eq ▸ neg)
    rw [show area z a (p i)= -area a z (p i) by unfold area; ring]
    exact neg_pos.mpr turn
  · intro i j ij
    apply opposite_turn ho hz (hp i) (hp j)
    rw [displacement]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr (sw i).1) (sub_neg.mpr (yy ij))).trans
      (mul_pos (sub_pos.mpr (sw i).2) (sub_pos.mpr (xx ij))))

/-- The northeast old-side point and c support the sequence in reverse order. -/
theorem northeast_flank {n} {a c o z : Point} {p : Fin n → Point}
    (ho : 0<area a c o) (hp : ∀ i, 0<area a c (p i)) (hz : area a c z<0)
    (xx : StrictMono (fun i => (chart a c o (p i)).1))
    (yy : StrictAnti (fun i => (chart a c o (p i)).2))
    (ne : ∀ i, (chart a c o (p i)).1<(chart a c o z).1 ∧ (chart a c o (p i)).2<(chart a c o z).2) :
    (∀ i, 0<area c z (p i)) ∧ (∀ i j, i<j → 0<area c (p j) (p i)) ∧
      ∀ i j, i<j → 0<area z (p j) (p i) := by
  refine ⟨?_,fun i j h => (ray_orders ho (hp j) (hp i)).2.mp (yy h),?_⟩
  · intro i
    have eq := (signed_gaps (o:=o) hz.ne (hp i).ne').2
    exact (mul_pos_iff_of_pos_left ho).mp (eq ▸ mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hz (hp i))
      (sub_neg.mpr (ne i).2))
  · intro i j ij
    apply opposite_turn ho hz (hp j) (hp i)
    rw [displacement]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr (ne j).1) (sub_pos.mpr (yy ij))).trans
      (mul_pos_of_neg_of_neg (sub_neg.mpr (ne j).2) (sub_neg.mpr (xx ij))))

/-- One nonconvex four-set with the first vertex suffices to place the old
point on a flank of every vertex in the reversed angular sequence. -/
theorem missed_outermost {m} {a c o z : Point} {p : Fin (m+1) → Point}
    (ho : 0<area a c o) (hp : ∀ i, 0<area a c (p i)) (hz : area a c z<0)
    (forward : Angular a p) (back : ∀ i j, i<j → 0<area c (p j) (p i))
    (missed : four a c z (p 0)<0) :
    ((∀ i, 0<area z a (p i)) ∧ Angular z p ∧ Angular a p) ∨
    ((∀ i, 0<area c z (p i)) ∧ (∀ i j, i<j → 0<area c (p j) (p i)) ∧
      ∀ i j, i<j → 0<area z (p j) (p i)) := by
  let t := chart a c o
  have xx : StrictMono (fun i => (t (p i)).1) := fun i j h =>
    (ray_orders ho (hp i) (hp j)).1.mpr (forward i j h)
  have yy : StrictAnti (fun i => (t (p i)).2) := fun i j h =>
    (ray_orders ho (hp j) (hp i)).2.mpr (back i j h)
  have zp : (t z).2+1<(t z).1 := sub_neg.mp ((diagonal (o:=o) hz.ne).symm ▸ div_neg_of_pos_of_neg ho hz)
  have ip i : (t (p i)).1<(t (p i)).2+1 :=
    sub_pos.mp ((diagonal (o:=o) (hp i).ne').symm ▸ div_pos ho (hp i))
  have cross : (area a c z*area a c (p 0))*(area a z (p 0)*area c z (p 0))<0 := by
    simpa only [four,mul_assoc] using missed
  have neg := mul_neg_of_neg_of_pos hz (hp 0)
  have same := ((mul_neg_iff.mp cross).resolve_left (fun h => neg.not_gt h.1)).2
  rcases mul_pos_iff.mp same with ⟨_,cpos⟩ | ⟨aneg,_⟩
  · apply Or.inr
    apply northeast_flank ho hp hz xx yy
    have eq := (signed_gaps (o:=o) hz.ne (hp 0).ne').2
    have start : (t (p 0)).2 < (t z).2 := by
      by_contra! bad
      exact (mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr bad)).not_gt (eq.symm ▸ mul_pos ho cpos)
    intro i
    have bound : (t (p i)).2<(t z).2 := (yy.antitone (Fin.zero_le i)).trans_lt start
    exact ⟨by linarith only [zp,ip i,bound],bound⟩
  · apply Or.inl
    apply southwest_flank ho hp hz xx yy
    have eq := (signed_gaps (o:=o) hz.ne (hp 0).ne').1
    have start : (t z).1 < (t (p 0)).1 := by
      by_contra! bad
      exact (mul_nonneg_of_nonpos_of_nonpos neg.le (sub_nonpos.mpr bad)).not_gt (eq.symm ▸ mul_neg_of_pos_of_neg ho aneg)
    intro i
    have bound : (t z).1<(t (p i)).1 := start.trans_le (xx.monotone (Fin.zero_le i))
    exact ⟨bound,by linarith only [zp,ip i,bound]⟩

#print axioms southwest_flank
#print axioms northeast_flank
#print axioms missed_outermost
end E107MissedWallFlank
