import CommonSixCertificate

/-! # The shared cap and points across the anchor line

Positive denominators preserve convex independence when passing back from
the angular chart. An observer across the anchor line whose six boundary
turns are negative apart from at most one edge completes a six-cap to seven.
-/
namespace E107CommonSixCap
open Finset E107MutationSaturation E107StationaryChains
open scoped Classical

noncomputable def chartAt (a c o x : Point) : Point :=
  (orient a o x / orient a c x,orient c o x / orient a c x)

private theorem gapsAt {a c o x y : Point} (hx : 0 < orient a c x) (hy : 0 < orient a c y) :
    (orient a c x*orient a c y)*((chartAt a c o y).1-(chartAt a c o x).1)=orient a c o*orient a x y ∧
    (orient a c x*orient a c y)*((chartAt a c o y).2-(chartAt a c o x).2)=orient a c o*orient c x y := by
  constructor <;> dsimp only [chartAt] <;> field_simp [hx.ne',hy.ne'] <;> unfold orient <;> ring

private theorem chart_volume {x y z X Y Z h k l : ℝ} (hn : h≠0) (kn : k≠0) (ln : l≠0) :
    h*k*l * ((y/k-x/h)*(Z/l-X/h)-(Y/k-X/h)*(z/l-x/h)) =
      x*(Y*l-Z*k)-X*(y*l-z*k)+h*(y*Z-z*Y) := by field_simp;ring

private theorem turnAt {a c o u v z : Point} (hu : 0 < orient a c u) (hv : 0 < orient a c v)
    (hz : 0 < orient a c z) :
    (orient a c u*orient a c v*orient a c z) *
      orient (chartAt a c o u) (chartAt a c o v) (chartAt a c o z) = (orient a c o)^2*orient u v z := by
  change _ * ((orient a o v / _ - orient a o u / _) * (orient c o z / _ - orient c o u / _) -
    (orient c o v / _ - orient c o u / _) * (orient a o z / _ - orient a o u / _))=_
  rw [chart_volume hu.ne' hv.ne' hz.ne']
  unfold orient
  ring

private theorem affturn (a b x y : Point) (s t : ℝ) (sum : s+t=1) :
    orient a b (s • x + t • y) = s*orient a b x + t*orient a b y := by
  change (b.1-a.1)*(s*x.2+t*y.2-a.2)-(b.2-a.2)*(s*x.1+t*y.1-a.1)=_
  unfold orient
  rw [show t=1-s by linarith]
  ring

private theorem chart_preimage (a c o : Point) {C : Set Point} (convex : Convex ℝ C) :
    Convex ℝ {z : Point | 0 < orient a c z ∧ chartAt a c o z ∈ C} := by
  intro x hx y hy s t hs ht total
  obtain ⟨px,mx⟩ := hx
  obtain ⟨py,my⟩ := hy
  let d := s*orient a c x+t*orient a c y
  have pos : 0 < d := by
    by_cases zero : s=0
    · simpa [d,zero,show t=1 by linarith] using py
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm zero)) px) (mul_nonneg ht py.le)
  have eq := affturn a c x y s t total
  refine ⟨eq ▸ pos,?_⟩
  let l := s*orient a c x/d
  let r := t*orient a c y/d
  have lm : 0 ≤ l := div_nonneg (mul_nonneg hs px.le) pos.le
  have rm : 0 ≤ r := div_nonneg (mul_nonneg ht py.le) pos.le
  have sum : l+r=1 := by dsimp only [l,r];rw [←add_div];exact div_self pos.ne'
  have combination : chartAt a c o (s • x + t • y) = l • chartAt a c o x + r • chartAt a c o y := by
    apply Prod.ext
    · change orient a o (s • x+t • y) / orient a c (s • x+t • y) = l*(orient a o x / orient a c x)+r*(orient a o y / orient a c y)
      rw [affturn a o x y s t total,eq]; dsimp only [l,r,d]; field_simp [px.ne',py.ne',pos.ne']
    · change orient c o (s • x+t • y) / orient a c (s • x+t • y) = l*(orient c o x / orient a c x)+r*(orient c o y / orient a c y)
      rw [affturn c o x y s t total,eq]; dsimp only [l,r,d]; field_simp [px.ne',py.ne',pos.ne']
  rw [combination]
  exact convex mx my lm rm sum

/-- Pull back a convex-independent family from the positive side of the
edge chart without changing the point labels. -/
theorem chart_pullback {a c o : Point} {ι : Type*} {p : ι→Point} (height : ∀i, 0 < orient a c (p i))
    (ind : ConvexIndependent ℝ (chartAt a c o ∘ p)) : ConvexIndependent ℝ p := by
  intro S j inside
  apply ind S j
  let C := convexHull ℝ ((chartAt a c o ∘ p) '' S)
  have sub : p '' S ⊆ {z : Point | 0 < orient a c z ∧ chartAt a c o z ∈ C} := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨height i,subset_convexHull ℝ _ ⟨i,hi,rfl⟩⟩
  exact (convexHull_min sub (chart_preimage a c o (convex_convexHull ..)) inside).2

private theorem cycle (u v w : Point) : orient u v w=orient v w u := by unfold orient;ring
private theorem swap (u v w : Point) : orient u w v= -orient u v w := by unfold orient;ring

def rotate (e i : Fin 6) := e+1+i

private theorem rotation_rules : ∀ e : Fin 6,
    (∀ i j : Fin 6, j.val=i.val+1 → rotate e i ≠ e ∧ rotate e j=rotate e i+1) ∧
    (∀ i j k : Fin 6, i < j → j < k →
      (rotate e i < rotate e j ∧ rotate e j < rotate e k) ∨
      (rotate e j < rotate e k ∧ rotate e k < rotate e i) ∨
      (rotate e k < rotate e i ∧ rotate e i < rotate e j)) := by decide +kernel

private theorem negative_rotation {q : Fin 6→Point} (negative : Negative q) (e : Fin 6) :
    Negative (q ∘ rotate e) := by
  intro i j k ij jk
  rcases (rotation_rules e).2 i j k ij jk with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact negative _ _ _ a b
  · apply (cycle ..).trans_lt (negative _ _ _ a b)
  · apply (cycle ..).symm.trans_lt (negative _ _ _ a b)

private theorem ray_trans {z h x y t : Point}
    (hx : 0 < orient z h x) (hy : 0 < orient z h y) (ht : 0 < orient z h t)
    (xy : orient z x y < 0) (yt : orient z y t < 0) : orient z x t < 0 := by
  have eq : orient z h y*orient z x t = orient z h t*orient z x y+orient z h x*orient z y t := by
    unfold orient;ring
  by_contra! bad
  exact (mul_nonneg hy.le bad).not_gt (eq.trans_lt (add_neg (mul_neg_of_pos_of_neg ht xy)
    (mul_neg_of_pos_of_neg hx yt)))

private theorem ray_chain {n : ℕ} {z h : Point} {q : Fin n → Point}
    (side : ∀i, 0 < orient z h (q i)) (edges : ∀i j, j.val=i.val+1 → orient z (q i) (q j) < 0) :
    ∀i j, i < j → orient z (q i) (q j) < 0 := by
  intro i j ij
  suffices ∀ d,∀ i j : Fin n,j.val-i.val=d → i<j → orient z (q i) (q j)<0 from this _ i j rfl ij
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j span ij
    by_cases near : j.val=i.val+1
    · exact edges _ _ near
    · let k : Fin n:=⟨i.val+1,by omega⟩
      have kj : k<j := show i.val+1 < j.val by omega
      exact ray_trans (side i) (side k) (side j) (edges i k rfl)
        (ih (j.val-k.val) (by change j.val-(i.val+1)<d;omega) k j rfl kj)

abbrev observerWitness (q : Fin 6→Point) (z : Point) (e : Fin 6) : Fin 7→Point :=
  Fin.cons z (fun i => q (rotate e i.rev))

/-- If at most one boundary edge sees the observer on its nonnegative
side, the old point and the entire cap form a stationary heptagon. -/
theorem single_visible_edge {a c z : Point} {q : Fin 6→Point} (cap : Negative q)
    (old : orient a c z < 0) (high : ∀i, 0 < orient a c (q i))
    (e : Fin 6) (others : ∀i, i≠e → orient (q i) (q (i+1)) z < 0) :
    ConvexIndependent ℝ (observerWitness q z e) := by
  let h : Point := (z.1+c.1-a.1,z.2+c.2-a.2)
  let r := q ∘ rotate e
  have side (i : Fin 6) : 0 < orient z h (r i) := by
    have eq : orient z h (r i) = orient a c (r i)-orient a c z := by dsimp [h,orient];ring
    rw [eq];exact sub_pos.mpr (old.trans (high _))
  have edge (i j : Fin 6) (ij : j.val=i.val+1) : orient z (r i) (r j) < 0 := by
    obtain ⟨away,eq⟩ := (rotation_rules e).1 _ _ ij
    change orient z (q (rotate e i)) (q (rotate e j)) < 0
    rw [eq,cycle z]
    exact others _ away
  have rays := ray_chain side edge
  have neg := negative_rotation cap e
  apply convex_of_order
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [observerWitness,Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim | skip
  · rename_i j k
    exact (swap z (r k.rev) (r j.rev)).trans_gt (neg_pos.mpr (rays _ _ (Fin.rev_lt_rev.mpr jk)))
  · rename_i i j k
    have negative := neg k.rev j.rev i.rev (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
    have eq : orient (r i.rev) (r j.rev) (r k.rev) = -orient (r k.rev) (r j.rev) (r i.rev) := by unfold orient;ring
    exact eq.trans_gt (neg_pos.mpr negative)

private def cyclic (i j k : Fin 6) : Prop :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
private instance (i j k) : Decidable (cyclic i j k) := by unfold cyclic;infer_instance
private theorem edges_cyclic : ∀i k : Fin 6, k≠i → k≠i+1 → cyclic i (i+1) k := by decide +kernel
private theorem neighbors : ∀i : Fin 6, (i-1)+1=i ∧ i+1≠i ∧ i+1≠i-1 := by decide +kernel

private theorem strict_edge {q : Fin 6→Point} (ng : Negative q) (i k : Fin 6)
    (ki : k≠i) (kn : k≠i+1) : orient (q i) (q (i+1)) (q k) < 0 := by
  rcases edges_cyclic i k ki kn with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact ng _ _ _ l r
  · exact (cycle ..).trans_lt (ng _ _ _ l r)
  · exact (cycle ..).symm.trans_lt (ng _ _ _ l r)

private theorem weak_edge {q : Fin 6→Point} (ng : Negative q) (i k : Fin 6) :
    orient (q i) (q (i+1)) (q k) ≤ 0 := by
  by_cases ki : k=i
  · simp [ki,orient]
  by_cases kn : k=i+1
  · simp [kn,orient,mul_comm]
  exact (strict_edge ng i k ki kn).le

private theorem cone_coeff {q : Fin 6 → Point} (ng : Negative q) (i : Fin 6) :
    0 < orient (q i) (q (i-1)) (q (i+1)) := by
  have h := strict_edge ng (i-1) (i+1) (neighbors i).2.2 (by rw [(neighbors i).1];exact (neighbors i).2.1)
  rw [(neighbors i).1] at h
  have eq : orient (q i) (q (i-1)) (q (i+1)) = -orient (q (i-1)) (q i) (q (i+1)) := by unfold orient;ring
  exact eq.trans_gt (neg_pos.mpr h)

noncomputable def visible (q : Fin 6 → Point) (z : Point) (i : Fin 6) : Bool :=
  decide (0 < orient (q i) (q (i+1)) z)

private theorem min_ray {q : Fin 6 → Point} {z : Point} (ng : Negative q) (i : Fin 6)
    (reg : ∀ e, orient (q e) (q (e+1)) z ≠ 0)
    (lo : visible q z (i-1)=false) (hi : visible q z i=true) :
    ∀ k, k≠i → 0 < orient z (q i) (q k) := by
  let v:=q i;let l:=q (i-1);let r:=q (i+1)
  have fall : orient l v z < 0 := by
    have h:=lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false lo)) (reg (i-1))
    simpa only [(neighbors i).1,l,v] using h
  have el : 0 < orient z v l := (show orient z v l= -orient l v z by unfold orient;ring).trans_gt (neg_pos.mpr fall)
  have er : 0 < orient z v r := (cycle z v r).trans_gt (of_decide_eq_true hi)
  intro k kv
  by_cases kr : k=i+1
  · subst k;exact er
  let x:=q k
  have pl : 0 < orient v x r := (swap v r x).trans_gt (neg_pos.mpr (strict_edge ng i k kv kr))
  have pr : 0 ≤ orient v l x := by
    have h:=weak_edge ng (i-1) k
    rw [(neighbors i).1] at h
    exact (show orient v l x= -orient l v x by unfold orient;ring).symm ▸ neg_nonneg.mpr h
  have expansion : orient v l r * orient z v x = orient v x r * orient z v l + orient v l x * orient z v r := by
    unfold orient;ring
  exact (mul_pos_iff_of_pos_left (cone_coeff ng i)).mp
    (expansion.trans_gt (add_pos_of_pos_of_nonneg (mul_pos pl el) (mul_nonneg pr er.le)))

private def Starts (b : Fin 6→Bool) (i : Fin 6) := b (i-1)=false ∧ b i=true
private instance (b i) : Decidable (Starts b i) := by unfold Starts;infer_instance

private theorem arc_rule : ∀b : Fin 6→Bool, (∀ i j, Starts b i → Starts b j → i=j) →
    ∀ i, b i=true → b (i-1)=true ∨ b (i+1)=true ∨ ∀j,j≠i → b j=false := by decide +kernel

private theorem two_neighbors {a c z : Point} {q : Fin 6→Point} (ng : Negative q)
    (old : orient a c z < 0) (high : ∀ i, 0 < orient a c (q i))
    (reg : ∀ e,orient (q e) (q (e+1)) z≠0)
    (no : ¬∃ e,ConvexIndependent ℝ (observerWitness q z e))
    (i : Fin 6) (yes : visible q z i=true) : visible q z (i-1)=true ∨ visible q z (i+1)=true := by
  have unique (j k : Fin 6) (hj : Starts (visible q z) j) (hk : Starts (visible q z) k) : j=k := by
    by_contra diff
    have one := min_ray ng j reg hj.1 hj.2 k (Ne.symm diff)
    have two := min_ray ng k reg hk.1 hk.2 j diff
    exact (not_lt_of_ge one.le) ((swap z (q k) (q j)).trans_lt (neg_neg_of_pos two))
  rcases arc_rule _ unique i yes with l|r|single
  · exact Or.inl l
  · exact Or.inr r
  · apply False.elim (no ?_)
    exact ⟨i,single_visible_edge ng old high i (fun j ne=>lt_of_le_of_ne
      (le_of_not_gt (of_decide_eq_false (single j ne))) (reg j))⟩

private theorem lowest_sees {a c z : Point} {q : Fin 6→Point} (ng : Negative q)
    (old : orient a c z < 0) (high : ∀ i, 0 < orient a c (q i))
    (i : Fin 6) (lowest : ∀ k,orient a c (q i) ≤ orient a c (q k)) :
    visible q z (i-1)=true ∨ visible q z i=true := by
  by_contra! neither
  let v:=q i;let l:=q (i-1);let r:=q (i+1)
  have h1 : orient l v z ≤ 0 := by
    have h := le_of_not_gt (of_decide_eq_false (Bool.not_eq_true _ |>.mp neither.1))
    simpa only [(neighbors i).1,l,v] using h
  have h2 : orient v r z ≤ 0 := le_of_not_gt (of_decide_eq_false (Bool.not_eq_true _ |>.mp neither.2))
  have pl : 0 ≤ orient v z r := (swap v r z).symm ▸ neg_nonneg.mpr h2
  have pr : 0 ≤ orient v l z := (show orient v l z= -orient l v z by unfold orient;ring).symm ▸ neg_nonneg.mpr h1
  have expansion : orient v l r * (orient a c z - orient a c v) =
      orient v z r * (orient a c l - orient a c v) + orient v l z * (orient a c r - orient a c v) := by
    unfold orient;ring
  exact (mul_neg_of_pos_of_neg (cone_coeff ng i) (sub_neg.mpr (old.trans (high i)))).not_ge
    (expansion.symm ▸ add_nonneg (mul_nonneg pl (sub_nonneg.mpr (lowest (i-1))))
      (mul_nonneg pr (sub_nonneg.mpr (lowest (i+1)))))

def wedgeStart (j : Fin 6) : Fin 3 → Fin 6 := ![j-1-1,j-1,j]

def InWedge (q : Fin 6→Point) (j : Fin 6) (k : Fin 3) (z : Point) :=
  let e:=wedgeStart j k
  0 < orient (q e) (q (e+1)) z ∧ 0 < orient (q (e+1)) (q (e+1+1)) z

private theorem one_wedge {a c z : Point} {q : Fin 6→Point} (ng : Negative q)
    (old : orient a c z < 0) (high : ∀ i, 0 < orient a c (q i))
    (reg : ∀ e,orient (q e) (q (e+1)) z≠0)
    (no : ¬∃ e,ConvexIndependent ℝ (observerWitness q z e)) (i : Fin 6)
    (lowest : ∀ k,orient a c (q i) ≤ orient a c (q k)) : ∃ k, InWedge q i k z := by
  have next := neighbors i
  rcases lowest_sees ng old high i lowest with l|r
  · rcases two_neighbors ng old high reg no _ l with ll|r
    · refine ⟨0,of_decide_eq_true ll,?_⟩
      change 0 < orient (q (i-1-1+1)) (q (i-1-1+1+1)) z
      rw [(neighbors (i-1)).1]
      exact of_decide_eq_true l
    · exact ⟨1,of_decide_eq_true l,of_decide_eq_true r⟩
  · rcases two_neighbors ng old high reg no _ r with l|rr
    · refine ⟨1,of_decide_eq_true l,?_⟩
      change 0 < orient (q (i-1+1)) (q (i-1+1+1)) z
      rw [next.1]
      exact of_decide_eq_true r
    · exact ⟨2,of_decide_eq_true r,of_decide_eq_true rr⟩

/-- At least five of the thirteen occupy one of only three exterior wedges
unless one of them completes the six-cap to a stationary heptagon. The
wedges are pairs of consecutive edge half-planes at and next to a lowest vertex. -/
theorem thirteen_wedges {a c : Point} {q : Fin 6→Point} (z : Fin 13→Point) (ng : Negative q)
    (old : ∀l, orient a c (z l) < 0) (high : ∀i, 0 < orient a c (q i))
    (reg : ∀l e, orient (q e) (q (e+1)) (z l)≠0) (i : Fin 6)
    (lowest : ∀ k,orient a c (q i) ≤ orient a c (q k)) :
    (∃ l e, ConvexIndependent ℝ (observerWitness q (z l) e)) ∨
    ∃k, 5 ≤ ((univ : Finset (Fin 13)).filter (fun l => InWedge q i k (z l))).card := by
  classical
  by_cases yes : ∃l e, ConvexIndependent ℝ (observerWitness q (z l) e)
  · exact Or.inl yes
  right
  have witness l := one_wedge ng (old l) high (reg l) (fun ⟨e,h⟩=>yes ⟨l,e,h⟩) i lowest
  choose assign which using witness
  obtain ⟨k,many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card assign
    (show Fintype.card (Fin 3)*4 < Fintype.card (Fin 13) by decide)
  refine ⟨k,many.trans_le (card_le_card ?_)⟩
  intro j hj
  obtain ⟨_,same⟩:=mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,same ▸ which j⟩

/-- The first endpoint supplies abscissa order. The second endpoint's
single reversal makes all triples entering the exchanged pair negative
and all triples leaving it positive. All physical side-triple signs persist. -/
theorem angular_profile (a c : Point) (p : I→Point) (s : Gap)
    (high : ∀i, 0 < orient a c (p i)) (atA : ∀i j, i < j → 0 < orient a (p i) (p j))
    (atC : ∀i j, i < j → (i≠s.castSucc ∨ j≠s.succ) → 0 < orient c (p i) (p j))
    (twist : orient c (p s.castSucc) (p s.succ) < 0)
    (gp : ∀i j k, i < j → j < k → orient (p i) (p j) (p k)≠0) :
    let q := chartAt a c (p 0) ∘ p
    StrictMono (fun i=>(q i).1) ∧
    (∀i j k, i < j → j < k → orient (q i) (q j) (q k)≠0) ∧ word q=word p ∧
    (∀i, i < s.castSucc → word q i s.castSucc s.succ=false) ∧
    (∀i, s.succ < i → word q s.castSucc s.succ i=true) := by
  let q:=chartAt a c (p 0) ∘ p
  have ox (i j : I) (ij : i<j) : (q i).1 < (q j).1 := by
    apply sub_pos.mp
    exact (mul_pos_iff_of_pos_left (mul_pos (high i) (high j))).mp
      ((gapsAt (o:=p 0) (high i) (high j)).1.trans_gt (mul_pos (high 0) (atA _ _ ij)))
  have oy (i j : I) (h : 0<orient c (p i) (p j)) : (q i).2 < (q j).2 := by
    apply sub_pos.mp
    exact (mul_pos_iff_of_pos_left (mul_pos (high i) (high j))).mp
      ((gapsAt (o:=p 0) (high i) (high j)).2.trans_gt (mul_pos (high 0) h))
  have scale (i j k : I) : (orient a c (p i)*orient a c (p j)*orient a c (p k))*orient (q i) (q j) (q k) =
      (orient a c (p 0))^2*orient (p i) (p j) (p k) := turnAt (o:=p 0) (high i) (high j) (high k)
  have pos (i j k : I) : 0<orient (q i) (q j) (q k) ↔ 0<orient (p i) (p j) (p k) := by
    rw [←mul_pos_iff_of_pos_left (mul_pos (mul_pos (high i) (high j)) (high k)),scale,
      mul_pos_iff_of_pos_left (sq_pos_of_pos (high 0))]
  have regular i j k (ij : i<j) (jk : j<k) : orient (q i) (q j) (q k)≠0 := by
    intro zero
    have h:=scale i j k
    change _*orient (q i) (q j) (q k)=_ at h
    rw [zero,mul_zero] at h
    exact (mul_ne_zero (sq_pos_of_pos (high 0)).ne' (gp i j k ij jk)) h.symm
  have same : word q=word p := by funext i j k; simp only [word,pos]
  have uv : s.castSucc<s.succ := by simp [Fin.lt_def]
  have down : (q s.succ).2 < (q s.castSucc).2 := oy _ _ ((swap c (p s.castSucc) (p s.succ)).trans_gt (neg_pos.mpr twist))
  refine ⟨ox,regular,same,?_,?_⟩
  · intro i h
    apply decide_eq_false
    have low := oy i s.castSucc (atC i s.castSucc h (Or.inl h.ne))
    have eq : orient (q i) (q s.castSucc) (q s.succ) =
        ((q s.castSucc).1-(q i).1)*((q s.succ).2-(q s.castSucc).2)-
        ((q s.castSucc).2-(q i).2)*((q s.succ).1-(q s.castSucc).1) := by unfold orient;ring
    exact (eq.trans_lt (sub_neg.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr (ox _ _ h)) (sub_neg.mpr down)).trans
      (mul_pos (sub_pos.mpr low) (sub_pos.mpr (ox _ _ uv)))))).not_gt
  · intro i h
    apply decide_eq_true
    have high' := oy s.succ i (atC s.succ i h (Or.inl (Ne.symm uv.ne)))
    have eq : orient (q s.castSucc) (q s.succ) (q i) =
        ((q s.succ).1-(q s.castSucc).1)*((q i).2-(q s.succ).2)-
        ((q s.succ).2-(q s.castSucc).2)*((q i).1-(q s.succ).1) := by unfold orient;ring
    exact eq.trans_gt (sub_pos.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr down) (sub_pos.mpr (ox _ _ h))).trans
      (mul_pos (sub_pos.mpr (ox _ _ uv)) (sub_pos.mpr high'))))

private theorem positive_six {v : Fin 6→Point} (turn : Positive v) : ConvexIndependent ℝ v := by
  have edge (i k : Fin 6) (ki : k≠i) (kn : k≠i+1) : 0<orient (v i) (v (i+1)) (v k) := by
    rcases edges_cyclic i k ki kn with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
    · exact turn _ _ _ l r
    · exact (cycle ..).trans_gt (turn _ _ _ l r)
    · exact (cycle ..).symm.trans_gt (turn _ _ _ l r)
  have nonneg (i k : Fin 6) : 0≤orient (v i) (v (i+1)) (v k) := by
    by_cases ki : k=i
    · simp [ki,orient]
    by_cases kn : k=i+1
    · simp [kn,orient,mul_comm]
    exact (edge i k ki kn).le
  intro S j inside
  by_contra outside
  let L (z : Point) := orient (v (j-1)) (v j) z + orient (v j) (v (j+1)) z
  have positive (k : Fin 6) (ne : k≠j) : 0<L (v k) := by
    have l:=nonneg (j-1) k
    rw [(neighbors j).1] at l
    by_cases left : k=j-1
    · exact add_pos_of_nonneg_of_pos l (edge j k ne (by rw [left];exact (Ne.symm (neighbors j).2.2)))
    have strict := edge (j-1) k left (by rw [(neighbors j).1];exact ne)
    rw [(neighbors j).1] at strict
    exact add_pos_of_pos_of_nonneg strict (nonneg j k)
  let H := {z : Point | 0<L z}
  have convex : Convex ℝ H := by
    intro x hx y hy s t hs ht total
    change 0<L (s • x+t • y)
    have eq : L (s • x+t • y)=s*L x+t*L y := by dsimp only [L];rw [affturn _ _ _ _ _ _ total,affturn _ _ _ _ _ _ total];ring
    rw [eq]
    by_cases zero : s=0
    · simpa [zero,show t=1 by linarith] using (show 0 < L y from hy)
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm zero)) hx) (mul_nonneg ht (show 0<L y from hy).le)
  have sub : v '' S ⊆ H := by
    rintro _ ⟨k,mem,rfl⟩
    exact positive _ (fun h=>outside (h ▸ mem))
  have bad : 0<L (v j) := convexHull_min sub convex inside
  simp [L,orient,mul_comm] at bad

private theorem prepend {n : ℕ} {v : Fin n→Point} {a : Point} (inner : Positive v)
    (rays : ∀i j, i < j → 0 < orient a (v i) (v j)) : Positive (Fin.cons a v) := by
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
      exact rays _ _ jk | exact inner _ _ _ ij jk

/-- A supporting hexagon on ac, with four replacement-side labels. -/
def SupportedFour (a c : Point) (p : I→Point) : Prop :=
  ∃ f : Fin 4 ↪o I, ConvexIndependent ℝ (Fin.cons a (Fin.cons c (p ∘ f))) ∧
    ∀i,0 < orient a c (p (f i))

private theorem avoid_four {a c : Point} {p : I→Point} (s : Gap)
    (high : ∀i, 0 < orient a c (p i)) (atA : ∀i j, i < j → 0 < orient a (p i) (p j))
    (atC : ∀i j, i < j → (i≠s.castSucc ∨ j≠s.succ) → 0 < orient c (p i) (p j))
    (law : Packet (word p)) (avoid : ¬SupportedFour a c p) : EveryFour (word p) s := by
  intro a₀ a₁ a₂ a₃ ab bc cd one two
  by_contra missing
  apply avoid
  let f : Fin 4→I := ![a₀,a₁,a₂,a₃]
  have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by intro i;fin_cases i <;> first | exact ab | exact bc | exact cd)
  have mem (i : Fin 4) : f i ∈ [a₀,a₁,a₂,a₃] := by fin_cases i <;> simp [f]
  have cc (i j : Fin 4) (lt : i<j) : 0 < orient c (p (f i)) (p (f j)) := by
    apply atC _ _ (inc lt)
    by_cases match_left : f i=s.castSucc
    · exact Or.inr (fun eq=>missing ⟨match_left ▸ mem i,eq ▸ mem j⟩)
    exact Or.inl match_left
  have step : Consecutive (word p) true f := by
    intro i j k ij jk
    have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption
  have hom := all_turns law inc step
  have pos : Positive (p ∘ f) := fun _ _ _ ij jk=>of_decide_eq_true (hom _ _ _ ij jk)
  let tail : Fin 5 → Point := Fin.cons c (p ∘ f)
  have fromA (i j : Fin 5) (ij : i<j) : 0 < orient a (tail i) (tail j) := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [tail,Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff,Function.comp_apply] at * <;>
      first | exact (Fin.not_lt_zero _ ij).elim | exact high _ | exact atA _ _ (inc ij)
  exact ⟨OrderEmbedding.ofStrictMono f inc,positive_six (prepend (prepend pos cc) fromA),fun i=>high _⟩

/-- In the original real drawing, the absence of a supporting hexagon and
of a heptagon wholly on the replacement side forces a cap avoiding both
exceptional vertices. Every lowest vertex of this same cap yields just
three wedges for the thirteen opposite-side observers. -/
theorem common_cap_and_wedges (a c : Point) (p : I→Point) (z : Fin 13→Point) (s : Gap)
    (interior : 2 ≤ s.val ∧ s.val ≤ 13)
    (high : ∀i, 0 < orient a c (p i)) (atA : ∀i j, i < j → 0 < orient a (p i) (p j))
    (atC : ∀i j, i < j → (i≠s.castSucc ∨ j≠s.succ) → 0 < orient c (p i) (p j))
    (twist : orient c (p s.castSucc) (p s.succ) < 0)
    (gp : ∀i j k, i < j → j < k → orient (p i) (p j) (p k)≠0)
    (old : ∀l,orient a c (z l)<0) (mixed : ∀l i j, i≠j → orient (p i) (p j) (z l)≠0)
    (noHex : ¬SupportedFour a c p) (noSideSeven : ¬HasSeven p) :
    ∃ f : Fin 6 ↪o I, (∀i,f i≠s.castSucc ∧ f i≠s.succ) ∧ Negative (p ∘ f) ∧
      ((∃l e, ConvexIndependent ℝ (observerWitness (p ∘ f) (z l) e)) ∨
       ∀j : Fin 6, (∀k,orient a c (p (f j)) ≤ orient a c (p (f k))) →
         ∃k : Fin 3, 5 ≤ ((univ : Finset (Fin 13)).filter (fun l=>InWedge (p ∘ f) j k (z l))).card) := by
  classical
  let q:=chartAt a c (p 0) ∘ p
  obtain ⟨hx,nz,same,left,right⟩ := angular_profile a c p s high atA atC twist gp
  have nowrap : ¬HasSeven q := by
    rintro ⟨f,ind⟩
    exact noSideSeven ⟨f,chart_pullback (p:=p ∘ f) (fun i=>high (f i)) ind⟩
  obtain ⟨model⟩:=model_of_avoidance q hx nz nowrap
  have law := packet q hx
  have oldLaw : Packet (word p) := same ▸ law
  have four : EveryFour (word q) s := same.symm ▸ avoid_four s high atA atC oldLaw noHex
  obtain ⟨f,free,steps⟩ := shared_six s (word q) model interior left right four
  have all := all_turns law f.strictMono steps
  change Homogeneous (word q) false f at all
  rw [show word q=word p from same] at all
  have negative : Negative (p ∘ f) := fun i j k ij jk=>
    lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (all _ _ _ ij jk))) (gp _ _ _ (f.strictMono ij) (f.strictMono jk))
  refine ⟨f,free,negative,?_⟩
  by_cases win : ∃l e,ConvexIndependent ℝ (observerWitness (p ∘ f) (z l) e)
  · exact Or.inl win
  right
  intro j low
  apply (thirteen_wedges z negative old (fun i=>high (f i)) _ j low).resolve_left win
  intro l e
  apply mixed l _ _ (f.injective.ne (Ne.symm (neighbors e).2.1))

/-- For one chosen cap, bounding each of the three wedge populations by four
supplies the old vertex of a surviving heptagon. -/
theorem survivor_of_small_wedges {a c : Point} {q : Fin 6→Point} (z : Fin 13→Point) (cap : Negative q)
    (old : ∀ l, orient a c (z l) < 0) (high : ∀ k, 0 < orient a c (q k))
    (reg : ∀ l e, orient (q e) (q (e+1)) (z l)≠0) (j : Fin 6)
    (low : ∀ k, orient a c (q j) ≤ orient a c (q k))
    (small : ∀ k : Fin 3, ((univ : Finset (Fin 13)).filter (fun l=>InWedge q j k (z l))).card ≤ 4) :
    ∃ l e, ConvexIndependent ℝ (observerWitness q (z l) e) := by
  rcases thirteen_wedges z cap old high reg j low with win|⟨k,many⟩
  · exact win
  · exact False.elim (by have bound:=small k; omega)

#print axioms survivor_of_small_wedges
#print axioms chart_pullback
#print axioms single_visible_edge
#print axioms thirteen_wedges
#print axioms common_cap_and_wedges
end E107CommonSixCap
