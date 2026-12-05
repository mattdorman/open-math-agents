import MonotonePolygon

/-! # The first convex polygon on a monotone realization path

Choose a newly convex labeled set. Before the crossing its only nonextreme
vertex is the middle of the changing triple. The two outer vertices span an
old lower supporting edge. Each of the three single-vertex deletions was
already convex before the crossing. -/

namespace E107MonotoneLift
open Finset
noncomputable section

def Realizes {n} (x y : Fin n→ℝ) (w : Word n) := (∀q,det x y q≠0) ∧ word x y=w
def Centered {n} (x y : Fin n→ℝ) (s : Triple n) (w : Word n) :=
  det x y s=0 ∧ ∀q, q≠s → det x y q≠0 ∧ (0<det x y q ↔ w q)

theorem move_drawings {n} {x : Fin n→ℝ} (hx : StrictMono x) {w z : Word n}
    {s : Triple n} (move : WallMove x s w z) :
    ∃ (Y : Fin n→ℝ) (ε : ℝ), 0<ε ∧ Centered x Y s w ∧
      Realizes x (bump Y (lab s 1) ε) w ∧ Realizes x (bump Y (lab s 1) (-ε)) z := by
  obtain ⟨old,new,agree,Y,ε,pos,line,stable⟩ := move
  have dx : x (lab s 0)-x (lab s 2)<0 := sub_neg.mpr (hx ((ordered s).1.trans (ordered s).2))
  have plus : det x (bump Y (lab s 1) ε) s<0 := by
    rw [line];exact mul_neg_of_pos_of_neg pos dx
  have minus : 0<det x (bump Y (lab s 1) (-ε)) s := by
    rw [line];exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr pos) dx
  have a := stable ε (by rw [abs_of_pos pos])
  have b := stable (-ε) (by rw [abs_neg,abs_of_pos pos])
  have base : bump Y (lab s 1) 0=Y := by funext i; simp [bump]
  refine ⟨Y,ε,pos,⟨by simpa only [base,zero_mul] using line 0, fun q ne => ?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa only [base] using stable 0 (by simpa using pos.le) q ne
  · intro q
    by_cases eq : q=s
    · exact eq ▸ plus.ne
    · exact (a q eq).1
  · funext q
    apply propext
    by_cases eq : q=s
    · subst q;exact iff_of_false plus.not_gt old
    · exact (a q eq).2
  · intro q
    by_cases eq : q=s
    · exact eq ▸ minus.ne'
    · exact (b q eq).1
  · funext q
    apply propext
    by_cases eq : q=s
    · subst q;exact iff_of_true minus new
    · exact (b q eq).2.trans (agree q eq)

private theorem sides_iff {n} {w z : Word n} {S : Finset (Fin n)} {i : Fin n}
    (same : ∀q : Triple n, q.val⊆S → lab q 1=i → (w q↔z q)) :
    (Lower w S i↔Lower z S i) ∧ (Upper w S i↔Upper z S i) :=
  ⟨⟨fun p q sub mid=>(same q sub mid).mp (p q sub mid),
      fun p q sub mid=>(same q sub mid).mpr (p q sub mid)⟩,
   ⟨fun p q sub mid h=>p q sub mid ((same q sub mid).mpr h),
      fun p q sub mid h=>p q sub mid ((same q sub mid).mp h)⟩⟩

/-- The upper and lower status of every vertex other than the middle one
survives the move, on every one of the exponentially many induced subsets. -/
theorem other_vertices_unchanged {n} {x : Fin n→ℝ} {w z : Word n} {s : Triple n}
    (move : WallMove x s w z) (S : Finset (Fin n)) {i : Fin n} (ne : i≠lab s 1) :
    (Lower w S i↔Lower z S i) ∧ (Upper w S i↔Upper z S i) :=
  sides_iff (fun q _ mid=>move.2.2.1 q (fun eq=>ne ((eq ▸ mid).symm)))

private theorem absent {n} {x : Fin n→ℝ} {w z : Word n} {s : Triple n}
    (move : WallMove x s w z) (S : Finset (Fin n)) (miss : ¬s.val⊆S) :
    Polygon z S → Polygon w S := by
  intro poly i im
  have same := sides_iff (i:=i) (fun q sub _=>move.2.2.1 q (fun eq=>miss (eq ▸ sub)))
  exact (poly i im).imp same.1.mpr same.2.mpr

private theorem restrict {n} {w : Word n} {S T : Finset (Fin n)}
    (poly : Polygon w S) (sub : T⊆S) : Polygon w T := by
  intro i im
  exact (poly i (sub im)).imp (fun h q qs mid=>h q (qs.trans sub) mid)
    (fun h q qs mid=>h q (qs.trans sub) mid)

/-- Exact exceptional signs for a newly convex induced set. The old middle
vertex has exactly one negative spanning triple and at least one positive one. -/
theorem gained_set {n} {x : Fin n→ℝ} {w z : Word n} {s : Triple n}
    (move : WallMove x s w z) (U : Finset (Fin n)) (lost : ¬Polygon w U) (gain : Polygon z U) :
    s.val⊆U ∧ Lower z U (lab s 1) ∧ ¬Lower w U (lab s 1) ∧ ¬Upper w U (lab s 1) ∧
    (∀q : Triple n, q.val⊆U → lab q 1=lab s 1 → q≠s → w q) ∧
    ∀i∈s.val, Polygon w (U.erase i) := by
  have sub : s.val⊆U := by
    by_contra miss
    exact lost (absent move U miss gain)
  have lower := (gain (lab s 1) (sub (label_mem s 1))).resolve_right
    (fun upper=>upper s sub rfl move.2.1)
  have stale : ¬Upper w U (lab s 1) := by
    intro upper
    apply lost
    intro i im
    by_cases eq:i=lab s 1
    · exact Or.inr (eq ▸ upper)
    let same := other_vertices_unchanged move U eq
    exact (gain i im).imp same.1.mpr same.2.mpr
  refine ⟨sub,lower,fun h=>move.1 (h s sub rfl),stale,
    fun q qs mid ne=>(move.2.2.1 q ne).mpr (lower q qs mid),?_⟩
  intro i im
  exact absent move _ (fun inc=>notMem_erase i U (inc im)) (restrict gain (erase_subset _ _))

/-- All labels of U outside the three crossing vertices are strictly above
the directed chord from the first crossing label to the last. -/
def Above {n} (x y : Fin n→ℝ) (U : Finset (Fin n)) (s : Triple n) :=
  ∀r∈U, r∉s.val → 0<oriented x y (lab s 0) (lab s 2) r

private theorem section_left {n} (x y : Fin n→ℝ) {i j k r : Fin n}
    (zero : oriented x y i j k=0) :
    (x k-x i)*oriented x y r j k = (x k-x j)*oriented x y i k r := by
  unfold oriented Chords.orient point at *
  linear_combination (x k-x r)*zero

private theorem section_right {n} (x y : Fin n→ℝ) {i j k r : Fin n}
    (zero : oriented x y i j k=0) :
    (x k-x i)*oriented x y i j r = (x j-x i)*oriented x y i k r := by
  unfold oriented Chords.orient point at *
  linear_combination (x r-x i)*zero

theorem acquired_support {n} {x Y : Fin n→ℝ} (hx : StrictMono x) {w z : Word n} {s : Triple n}
    (center : Centered x Y s w) (move : WallMove x s w z) (U : Finset (Fin n))
    (inc : s.val⊆U) (lower : Lower z U (lab s 1)) : Above x Y U s := by
  obtain ⟨ij,jk⟩:=ordered s
  have long := sub_pos.mpr (hx (ij.trans jk))
  have zero : oriented x Y (lab s 0) (lab s 1) (lab s 2)=0 := by
    rw [←center.1]
    unfold oriented Chords.orient point det
    ring
  intro r rm outside
  have rj : r≠lab s 1 := fun e=>outside (e ▸ label_mem s 1)
  have sign (q : Triple n) (sub : q.val⊆U) (mid : lab q 1=lab s 1) (ne : q≠s) : 0<det x Y q :=
    (center.2 q ne).2.mpr ((move.2.2.1 q ne).mpr (lower q sub mid))
  rcases lt_or_gt_of_ne rj with left|right
  · have orient := sign (trip left jk) (trip_in left jk rm (inc (label_mem s 1)) (inc (label_mem s 2)))
      (trip_labels left jk).2.1 (fun eq=>outside (eq ▸ (show r∈(trip left jk).val by simp [trip])))
    rw [det_trip] at orient
    have positive := mul_pos long orient
    rw [section_left x Y zero] at positive
    exact pos_of_mul_pos_right positive (sub_nonneg.mpr (hx jk).le)
  · have orient := sign (trip ij right) (trip_in ij right (inc (label_mem s 0)) (inc (label_mem s 1)) rm)
      (trip_labels ij right).2.1 (fun eq=>outside (eq ▸ (show r∈(trip ij right).val by simp [trip])))
    rw [det_trip] at orient
    have positive := mul_pos long orient
    rw [section_right x Y zero] at positive
    exact pos_of_mul_pos_right positive (sub_nonneg.mpr (hx ij).le)

theorem support_bump {n} {x Y : Fin n→ℝ} {s : Triple n} {U : Finset (Fin n)} (h : Above x Y U s)
    (e : ℝ) : Above x (bump Y (lab s 1) e) U s := by
  intro r rm outside
  obtain ⟨ij,jk⟩:=ordered s
  have rj : r≠lab s 1 := fun eq=>outside (eq ▸ label_mem s 1)
  simpa [oriented,Chords.orient,point,bump,spike,ij.ne,jk.ne',rj] using h r rm outside

/-- An actual h-avoiding real drawing has a reachable first acquiring wall
when h≤n. Both physical endpoints are in general position, all three erasures
of the crossing labels are old convex polygons, and their outer chord is a
strict lower supporting edge of the old polygon obtained by erasing the middle. -/
theorem first_polygon_boundary {n h} (x y : Fin n→ℝ) (hx : StrictMono x)
    (regular : ∀q, det x y q≠0) (fits : h≤n)
    (avoid : ¬∃T : Finset (Fin n), T.card=h ∧ Independent x y T) :
    ∃ (l : ℕ) (w z : Word n) (s : Triple n) (Y : Fin n→ℝ) (ε : ℝ) (U : Finset (Fin n)),
      Steps (fun u v=>Step x u v ∧ ¬HasPolygon v h) (word x y) l w ∧
      ¬HasPolygon w h ∧ WallMove x s w z ∧ 0<ε ∧ Centered x Y s w ∧
      Realizes x (bump Y (lab s 1) ε) w ∧ Realizes x (bump Y (lab s 1) (-ε)) z ∧
      U.card=h ∧ s.val⊆U ∧ Independent x (bump Y (lab s 1) (-ε)) U ∧
      Above x (bump Y (lab s 1) ε) U s ∧
      (∀i∈s.val, Independent x (bump Y (lab s 1) ε) (U.erase i)) ∧
      (¬Lower w U (lab s 1) ∧ ¬Upper w U (lab s 1) ∧ Lower z U (lab s 1)) := by
  classical
  have start : ¬HasPolygon (word x y) h := fun ⟨U,size,poly⟩=>
    avoid ⟨U,size,(polygon_iff x y hx regular U).mp poly⟩
  have finish : HasPolygon (fun _ : Triple n=>True) h := by
    obtain ⟨T,_,sz⟩ := (univ : Finset (Fin n)).exists_subset_card_eq (show h≤univ.card by simpa using fits)
    exact ⟨T,sz,fun _ _=>Or.inl (fun _ _ _=>True.intro)⟩
  obtain ⟨l,w,z,path,none,⟨s,edge⟩,U,size,poly⟩ :=
    first_gain (fun v=>HasPolygon v h) (monotone_path x y hx regular) start finish
  obtain ⟨Y,ε,pos,center,old,new⟩ := move_drawings hx edge
  obtain ⟨sub,low,noLow,noUp,_,repairs⟩ := gained_set edge U (fun bad=>none ⟨U,size,bad⟩) poly
  have embed {v : Fin n→ℝ} {u : Word n} (r : Realizes x v u) {S : Finset (Fin n)}
      (p : Polygon u S) : Independent x v S := (polygon_iff x v hx r.1 S).mp (r.2.symm ▸ p)
  exact ⟨l,w,z,s,Y,ε,U,path,none,edge,pos,center,old,new,size,sub,embed new poly,
    support_bump (acquired_support hx center edge U sub low) _,fun i im=>embed old (repairs i im),
    noLow,noUp,low⟩

#print axioms move_drawings
#print axioms other_vertices_unchanged
#print axioms gained_set
#print axioms acquired_support
#print axioms first_polygon_boundary
end
end E107MonotoneLift
