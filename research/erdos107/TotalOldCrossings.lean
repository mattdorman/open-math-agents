import ArbitraryOldCoverage

/-! # Total crossings with an unordered thirteen-point old side

If a 33-point flip loses the last heptagon, at most 187 of the 221
segments between its two stationary sides can meet the open anchor
segment. Count incidences first with the old four furnished by a
disappearing heptagon and then with the other nine vertices.
-/
namespace E107TotalOldCrossings

open Finset SignType E107ArbitraryOldCoverage E107RealIntervalCoverage E107RationalWall
open E107RealWallEdge E107MutationWall E107OppositeWallEdge E107AdjacentHull E107EdgeChainChart
open E107ChainForcing (Angular)
noncomputable section

/-- If the old side is angularly ordered at both anchors, the old labels
reached by a given ray form an interval in that order. -/
theorem reaches_middle {m n : ℕ} {a b c r : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (Z : Fin n → Fin m) (atC : ∀ i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j))
    (atA : ∀ i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j))
    {i j k : Fin n} (ij : i<j) (jk : j<k)
    (left : Reaches (turn b false (x,y,v)) c a r (Z i))
    (right : Reaches (turn b false (x,y,v)) c a r (Z k)) :
    Reaches (turn b false (x,y,v)) c a r (Z j) := by
  let D := turn b false (x,y,v)
  have identity (s : Fin m) :
      D s (Z i) (Z k)*D s r (Z j) =
      D s (Z i) (Z j)*D s r (Z k) + D s (Z j) (Z k)*D s r (Z i) := by
    dsimp [D,turn]; ring
  exact ⟨neg_of_mul_neg_right
    ((identity c).trans_lt (add_neg (mul_neg_of_pos_of_neg (atC _ _ ij) right.1)
      (mul_neg_of_pos_of_neg (atC _ _ jk) left.1))) (atC _ _ (ij.trans jk)).le,
    (mul_pos_iff_of_pos_left (atA _ _ (ij.trans jk))).mp
    ((identity a).trans_gt (add_pos (mul_pos (atA _ _ ij) right.2)
      (mul_pos (atA _ _ jk) left.2)))⟩

private def leftThree : Finset (Fin 4) := {0,1,2}
private def rightThree : Finset (Fin 4) := {1,2,3}
private theorem three_interval : ∀ T : Finset (Fin 4), 3≤T.card →
    (∀ i j k : Fin 4, i<j → j<k → i∈T → k∈T → j∈T) →
    leftThree⊆T ∨ rightThree⊆T := by decide +kernel

private theorem four_full {M U:Finset Point} {a c w:Point}
    (gp : GP M) (am : a∈M) (cm : c∈M) (ac : a≠c) (um : U⊆M) (wm : w∈M)
    (fourSize : U.card=4) (side : ∀ t∈U, area a c t<0) (newSide : 0<area a c w)
    (hex : E107AdjacentHull.Poly (insert a (insert c U)))
    (every : ∀t∈U,0≤four a c w t) :
    ∃H⊆M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  have wa : w≠a := by rintro rfl; simp [area] at newSide
  have wc : w≠c := by rintro rfl; simp [area,mul_comm] at newSide
  have au : a∉U := by intro h; have := side a h; simp [area] at this
  have cu : c∉U := by intro h; have := side c h; simp [area,mul_comm] at this
  have wu : w∉U := fun hh => newSide.not_gt (side w hh)
  have good := E107AcrossEdge.extend_across_edge gp am cm wm um ac wa wc au cu wu hex
    (fun t ht => mul_neg_of_pos_of_neg newSide (side t ht)) every
  refine ⟨_,insert_subset wm (insert_subset am (insert_subset cm um)),?_,good⟩
  rw [card_insert_of_notMem (by simp [wa,wc,wu]),card_insert_of_notMem (by simp [ac,au]),
    card_insert_of_notMem cu,fourSize]

private theorem same_three {M U:Finset Point} {a c w t:Point}
    (gp : GP M) (am : a∈M) (cm : c∈M) (ac : a≠c) (um : U⊆M) (wm : w∈M) (tm : t∈M)
    (three : U.card=3) (side : ∀ z∈U, area a c z<0)
    (ws : 0<area a c w) (ts : 0<area a c t)
    (tri : E107AdjacentHull.Poly (insert a (insert c U)))
    (aw : 0<area a w t) (cw : 0<area c w t)
    (wc : ∀z∈U,0≤four a c w z) (tc : ∀z∈U,0≤four a c t z) :
    ∃H⊆M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  have flip (u v z : Point) : area v u z = -area u v z := by unfold area; ring
  let pair : Fin 2→Point := ![w,t]
  have atFirst : Angular a pair := by
    intro i j h
    have hi : i=0 := by omega
    have hj : j=1 := by omega
    subst i;subst j;exact aw
  have atLast : Angular c pair := by
    intro i j h
    have hi : i=0 := by omega
    have hj : j=1 := by omega
    subst i;subst j;exact cw
  apply E107CrossWallChains.two_over_three (z:=pair) gp cm am ac.symm um
    (by intro i;fin_cases i <;> first | exact wm | exact tm) three
  · intro z hz;rw [flip];exact neg_pos.mpr (side z hz)
  · intro i;rw [flip];fin_cases i <;> first | exact neg_lt_zero.mpr ws | exact neg_lt_zero.mpr ts
  · simpa only [insert_comm c a] using tri
  · exact atLast
  · exact atFirst
  · intro u hu i
    rw [quad_swap12,quad_swap34]
    fin_cases i <;> first | exact wc u hu | exact tc u hu

private theorem sum_34 (F : Fin 17 → Finset (Fin 4)) (d : Fin 17)
    (short : ∀i, (F i).card≤3)
    (two : (((univ.erase d).filter fun i => 2≤(F i).card)).card≤13)
    (three : (((univ.erase d).filter fun i => 3≤(F i).card)).card≤2) :
    ∑ i, (F i).card ≤ 34 := by
  classical
  let A := univ.erase d
  have size : A.card=16 := by simp [A]
  have bound (i : Fin 17) : (F i).card ≤
      1+(if 2≤(F i).card then 1 else 0)+(if 3≤(F i).card then 1 else 0) := by
    split_ifs <;> have := short i <;> omega
  have est := sum_le_sum (s:=A) (fun i _ => bound i)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at est
  have endSum := sum_erase_add (s:=univ) (fun i => (F i).card) (mem_univ d)
  change (A.filter fun i => 2≤(F i).card).card≤13 at two
  change (A.filter fun i => 3≤(F i).card).card≤2 at three
  change ∑ i∈A, (F i).card + (F d).card = _ at endSum
  have := short d
  omega

/-- The remaining nine old labels contribute at most nine incidences per ray. -/
private theorem drop_nine {m : ℕ} (A : Finset (Fin m)) (size : A.card=13) (Z : Fin 4 ↪ Fin m)
    (ground : ∀j,Z j∈A) (U : Finset (Fin m)) (us : U⊆A) :
    U.card ≤ 9 + (univ.filter (fun j : Fin 4 => Z j∈U)).card := by
  classical
  let K:=univ.map Z
  have ks : K⊆A := by
    intro p hp;obtain ⟨j,_,rfl⟩:=mem_map.mp hp;exact ground j
  have four : K.card=4 := by simp [K]
  have sd : (U\K).card≤9 := by
    calc
      _ ≤ (A\K).card := card_le_card (sdiff_subset_sdiff us (Subset.refl K))
      _ = 9 := by rw [card_sdiff_of_subset ks,size,four]
  have eq : (univ.filter (fun j : Fin 4 => Z j∈U)).map Z=U∩K := by
    ext p
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_map_of_mem Z (mem_univ j)⟩
    · intro h
      obtain ⟨j,_,hj⟩ := mem_map.mp (mem_inter.mp h).2
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj ▸ (mem_inter.mp h).1⟩,hj⟩
  have ct := congrArg Finset.card eq
  rw [card_map] at ct
  have both:=card_inter_add_card_sdiff U K
  omega

/-- Neighbors among these four old labels, indexed in their common angular order. -/
def fourHits {m : ℕ} (c a : Fin m) (D : Fin m → Fin m → Fin m → ℝ) (r : Fin m)
    (Z : Fin 4 ↪ Fin m) : Finset (Fin 4) := by
  classical exact univ.filter fun j => Reaches D c a r (Z j)

/-- On an aligned deletion at most thirteen flanks meet two or more core
points and at most two meet three. Every flank reaches at most three. -/
theorem four_row_bounds {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (discard : Fin 17)
    (pb : ∀ i, P i≠b) (above : ∀ i, 0<turn b false (x,y,v) c a (P i))
    (pa : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (pc : ∀ i j, i≠discard → j≠discard → i<j → 0<turn b false (x,y,v) a (P i) (P j))
    (Z : Fin 4 ↪ Fin m) (ground : ∀j, Z j∈oldSide a b c (turn b false (x,y,v)))
    (za : ∀ i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j))
    (zc : ∀ i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j))
    (hex : Polygon b (x,y,v) (insert a (insert c (univ.map Z))))
    (no : ¬SurvivesOrGains a b c x y v) :
    (∀ i, (fourHits c a (turn b false (x,y,v)) (P i) Z).card ≤ 3) ∧
    (((univ.erase discard).filter fun i =>
      2 ≤ (fourHits c a (turn b false (x,y,v)) (P i) Z).card)).card ≤ 13 ∧
    (((univ.erase discard).filter fun i =>
      3 ≤ (fourHits c a (turn b false (x,y,v)) (P i) Z).card)).card ≤ 2 := by
  classical
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  let M := (univ.erase b).map p
  have within : M ⊆ univ.map p := map_subset_map.mpr (erase_subset _ _)
  have gp : GP M := fun _ hx _ hy _ hz => wall.before _ (within hx) _ (within hy) _ (within hz)
  have member {i} (h : i≠b) : p i ∈ M := mem_map_of_mem p (mem_erase.mpr ⟨h,mem_univ _⟩)
  have impossible {H : Finset Point} (sub : H⊆M) (size : H.card=7) (poly : E107AdjacentHull.Poly H) : False := by
    obtain ⟨T,ts,rfl⟩ := subset_map_iff.mp sub
    have away : b∉T := fun hb => (mem_erase.mp (ts hb)).1 rfl
    have same := convex_unchanged wall.single (subset_univ T) (show ¬({a,b,c}:Finset (Fin m))⊆T from fun h => away (h (by simp)))
    exact no (Or.inl ⟨T,by simpa using size,(old T).mpr poly,(new T).mpr (same.mp poly)⟩)
  let D := turn b false (x,y,v)
  let A : Finset (Fin 17) := univ.erase discard
  let V : Fin 4 ↪ Point := Z.trans p
  let F (i : Fin 17) := fourHits c a D (P i) Z
  have reached (i j) : j∈F i ↔ Reaches D c a (P i) (Z j) := by
    simp [F,fourHits]
  have zb j := (mem_filter.mp (ground j))
  have pos {i j k} (h : 0<D i j k) : 0<area (p i) (p j) (p k) :=
    sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
  have neg {i j k} (h : D i j k<0) : area (p i) (p j) (p k)<0 :=
    sign_eq_neg_one_iff.mp ((signs i j k).symm.trans (sign_neg h))
  have sideZ (j : Fin 4) : area (p c) (p a) (V j)<0 := neg (zb j).2
  have sideP i : 0 < area (p c) (p a) (p (P i)) := pos (above i)
  have cross (i j) (h : j∈F i) : 0≤four (p c) (p a) (p (P i)) (V j) :=
    (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sideP i) (sideZ j))
      (neg ((reached i j).mp h).1)) (pos ((reached i j).mp h).2)).le
  have oldU : univ.map V ⊆ M := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    exact member (mem_erase.mp (zb j).1).1
  have below : ∀ z∈univ.map V, area (p c) (p a) z<0 := by
    intro z hz;obtain ⟨j,_,rfl⟩ := mem_map.mp hz;exact sideZ j
  have whole : E107AdjacentHull.Poly (insert (p c) (insert (p a) (univ.map V))) := by
    simpa only [ConvexSet,map_insert,map_map,V,insert_comm (p a) (p c)] using (old _).mp hex
  have ca := p.injective.ne (ab.trans bc).ne'
  have short (i : Fin 17) : (F i).card≤3 := by
    by_contra! many
    have full : F i=univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
    obtain ⟨H,sub,seven,poly⟩ := four_full gp (member bc.ne') (member ab.ne) ca oldU (member (pb i))
      (by simp) below (sideP i) whole (by
        intro z hz
        obtain ⟨j,_,rfl⟩ := mem_map.mp hz
        exact cross i j (full ▸ mem_univ j))
    exact impossible sub seven poly
  have atMostOne (T : Finset (Fin 4)) (three : T.card=3) :
      (A.filter fun i => T⊆F i).card≤1 := by
    have us : T.map V ⊆ univ.map V := map_subset_map.mpr (subset_univ _)
    have sub := insert_subset_insert (p c) (insert_subset_insert (p a) us)
    have tri : E107AdjacentHull.Poly (insert (p c) (insert (p a) (T.map V))) :=
      fun i hi j hj k hk l hl => whole i (sub hi) j (sub hj) k (sub hk) l (sub hl)
    have deny (i j : Fin 17) (ij : i<j) (hi : i∈A) (hj : j∈A) (ti : T⊆F i) (tj : T⊆F j) : False := by
      have covers {r : Fin 17} (hit : T⊆F r) (z : Point) (hz : z∈T.map V) : 0≤four (p c) (p a) (p (P r)) z := by
        obtain ⟨l,ml,rfl⟩:=mem_map.mp hz
        exact cross _ _ (hit ml)
      obtain ⟨H,sub,seven,poly⟩ := same_three gp (member bc.ne') (member ab.ne) ca (us.trans oldU)
        (member (pb i)) (member (pb j)) (by simpa using three) (fun z hz=>below _ (us hz)) (sideP i) (sideP j)
        tri (pos (pa _ _ ij)) (pos (pc _ _ (mem_erase.mp hi).1 (mem_erase.mp hj).1 ij)) (covers ti) (covers tj)
      exact impossible sub seven poly
    by_contra! h
    obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp h
    rcases lt_or_gt_of_ne diff with ij|ji
    · exact deny i j ij (mem_filter.mp hi).1 (mem_filter.mp hj).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
    · exact deny j i ji (mem_filter.mp hj).1 (mem_filter.mp hi).1 (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have three : (A.filter fun i => 3≤(F i).card).card≤2 := by
    have countL := atMostOne leftThree (by decide)
    have countR := atMostOne rightThree (by decide)
    have union : A.filter (fun i => 3≤(F i).card) ⊆
        (A.filter fun i => leftThree⊆F i) ∪ (A.filter fun i => rightThree⊆F i) := by
      intro i hi
      obtain ⟨inside,count⟩ := mem_filter.mp hi
      have convex (j k l : Fin 4) (jk : j<k) (kl : k<l) (hj : j∈F i) (hl : l∈F i) : k∈F i :=
        (reached _ _).mpr (reaches_middle Z za zc jk kl ((reached _ _).mp hj) ((reached _ _).mp hl))
      rcases three_interval (F i) count convex with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨inside,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨inside,h⟩)
    exact (card_le_card union).trans ((card_union_le ..).trans (by omega))
  have two : (A.filter fun i => 2≤(F i).card).card≤13 := by
    by_contra! h
    let G := A.filter fun i => 2≤(F i).card
    have missing : discard∉G := fun hd => (mem_erase.mp (mem_filter.mp hd).1).1 rfl
    have result := real_four_coverage order ab bc rise positive single P Z discard G (Or.inr ⟨h,missing⟩) pb
      (fun j => (mem_erase.mp (zb j).1).1) above (fun j => (zb j).2) pa pc za zc (by
        intro i hi
        obtain ⟨j,hj,k,hk,ne⟩:=one_lt_card.mp (mem_filter.mp hi).2
        rcases lt_or_gt_of_ne ne with jk|kj
        · exact ⟨j,k,jk,(reached _ _).mp hj,(reached _ _).mp hk⟩
        · exact ⟨k,j,kj,(reached _ _).mp hk,(reached _ _).mp hj⟩)
    rcases result with ⟨T,_,seven,was,still⟩|gained
    · exact no (Or.inl ⟨T,seven,was,still⟩)
    · exact no (Or.inr gained)
  exact ⟨short,two,three⟩

/-- Every anchored old hexagon supplies a budget of 34 incidences when a
flip has neither a survivor nor a replacement. The same budget applies to
each choice of four, so overlapping choices can be combined. -/
theorem four_incidence_bound {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (discard : Fin 17)
    (pb : ∀ i, P i≠b) (above : ∀ i, 0<turn b false (x,y,v) c a (P i))
    (pa : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (pc : ∀ i j, i≠discard → j≠discard → i<j → 0<turn b false (x,y,v) a (P i) (P j))
    (Z : Fin 4 ↪ Fin m) (ground : ∀j, Z j∈oldSide a b c (turn b false (x,y,v)))
    (za : ∀ i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j))
    (zc : ∀ i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j))
    (hex : Polygon b (x,y,v) (insert a (insert c (univ.map Z))))
    (no : ¬SurvivesOrGains a b c x y v) :
    ∑ i : Fin 17, (fourHits c a (turn b false (x,y,v)) (P i) Z).card ≤ 34 := by
  obtain ⟨short,two,three⟩ := four_row_bounds order ab bc rise positive single P discard pb above pa pc
    Z ground za zc hex no
  exact sum_34 _ discard short two three

/-- A heptagon surviving the flip or a newly convex heptagon is forced whenever
at least 188 of the 221 cross-side segments pass through the open anchor edge.
The angular order of the thirteen opposite vertices is unrestricted. -/
theorem total_crossing_bound {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (discard : Fin 17)
    (pb : ∀ i, P i≠b) (above : ∀ i, 0<turn b false (x,y,v) c a (P i))
    (pa : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (pc : ∀ i j, i≠discard → j≠discard → i<j → 0<turn b false (x,y,v) a (P i) (P j))
    (oldSize : (oldSide a b c (turn b false (x,y,v))).card=13)
    (many : 188 ≤ ∑ i, (neighbors a b c (turn b false (x,y,v)) (P i)).card)
    (prior : ∃ S, S.card=7 ∧ Polygon b (x,y,v) S) :
    SurvivesOrGains a b c x y v := by
  classical
  by_contra absent
  obtain ⟨S,sz,hept⟩ := prior
  by_cases inc : ({a,b,c}:Finset (Fin m))⊆S
  · obtain ⟨Z,ground,za,zc,hex⟩ := compulsory_old_four order ab bc rise positive single sz inc hept
    have small := four_incidence_bound order ab bc rise positive single P discard pb above pa pc
      Z ground za zc hex absent
    let D := turn b false (x,y,v)
    let N (i : Fin 17) := neighbors a b c D (P i)
    have eq (i : Fin 17) : fourHits c a D (P i) Z =
        univ.filter fun j => Z j∈N i := by
      ext j
      simp only [fourHits,N,neighbors,mem_filter,mem_univ,true_and]
      exact (and_iff_right (ground j)).symm
    have fit (i : Fin 17) : (N i).card ≤ 9+(fourHits c a D (P i) Z).card := by
      rw [eq]
      exact drop_nine _ oldSize Z ground _ (filter_subset _ _)
    have sum := sum_le_sum (s:=univ) (fun i _=>fit i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    change 188 ≤ ∑ i, (N i).card at many
    change ∑ i : Fin 17, (fourHits c a D (P i) Z).card ≤ 34 at small
    omega
  · obtain ⟨p,q,wall,_,old,new⟩ := rational_model order ab bc rise positive single
    exact absent (Or.inl ⟨S,sz,hept,(new S).mpr ((convex_unchanged wall.single (subset_univ S) inc).mp
      ((old S).mp hept))⟩)

#print axioms reaches_middle
#print axioms four_row_bounds
#print axioms four_incidence_bound
#print axioms total_crossing_bound
end
end E107TotalOldCrossings
