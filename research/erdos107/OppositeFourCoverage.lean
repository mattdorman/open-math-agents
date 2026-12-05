import ThreePositiveIntervals
import CrossWallChains
import SkewWallBlocks

/-! # Covering aligned rays by three pairs across the anchor line

Four old points have the same angular order at both ends of the anchor
edge. An opposite point whose segments to two of them cross the edge also
crosses a consecutive pair. The first such pair varies monotonically in
any commonly ordered list of opposite points. Three separated positive
turns therefore force a seven-set using an old pair.
-/

namespace E107OppositeFour
open Finset E107AdjacentHull E107EdgeChainChart E107ThreeIntervals
open E107ChainForcing (Angular)
open scoped Classical

/-- Either four upper vertices and the endpoints form a supporting
hexagon, or seven vertices of the stationary ground set are convex. -/
def Outcome (M : Finset Point) (a c : Point) : Prop :=
  (∃ H ⊆ M, H.card=6 ∧ Poly H ∧ Edge H a c) ∨ ∃ H ⊆ M, H.card=7 ∧ Poly H

private theorem support {n} {p : Fin n → Point} {M : Finset Point} (pm : ∀ i, p i ∈ M) :
    points p ⊆ M := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact pm i

private theorem three_spans {v : I → Fin 3} (mono : Monotone v)
    {a b c d e f g h i : I} (ab : a<b) (bc : b<c) (cd : c≤d) (de : d<e)
    (ef : e < f) (fg : f ≤ g) (gh : g < h) (hi : h < i) :
    v a = v c ∨ v d = v f ∨ v g = v i := by
  have ac := mono (ab.trans bc).le
  have df := mono (de.trans ef).le
  have gi := mono (gh.trans hi).le
  have cd' := mono cd
  have fg' := mono fg
  omega

/-- A three-valued increasing pair label cannot increase strictly over
each of the three positive intervals. If a positive turn in a single
class gives a stationary seven, fourteen aligned points suffice. -/
theorem three_classes {p : I → Point} {a c : Point} {M : Finset Point}
    (gp : GP M) (am : a∈M) (cm : c∈M) (ac : a≠c) (pm : ∀i,p i∈M)
    (height : ∀i,0<area a c (p i)) (ap : Angular a p) (cp : Angular c p)
    (v : I → Fin 3) (mono : Monotone v)
    (mixed : ∀ i j k, i<j → j<k → v i=v k → 0≤area (p i) (p j) (p k) →
      ∃ H ⊆ M, H.card=7 ∧ Poly H) : Outcome M a c := by
  let sign : Word := fun i j k => 0 ≤ area (p i) (p j) (p k)
  have view {n} {f : Fin n → I} (inc : StrictMono f) : Angular a (p ∘ f) :=
    fun i j ij => ap _ _ (inc ij)
  have ground {n} (f : Fin n → I) : points (p ∘ f) ⊆ M := support (fun i => pm (f i))
  obtain ⟨r,ordered,witness⟩ := unavoidable sign
  cases r with
  | cup x y z t =>
    obtain ⟨xy,yz,zt⟩ := of_decide_eq_true ordered
    obtain ⟨one,two⟩ := witness
    let f : Fin 4 → I := ![x,y,z,t]
    have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
      intro i; fin_cases i <;> first | exact xy | exact yz | exact zt)
    apply Or.inl
    refine ⟨_,insert_subset am (insert_subset cm (ground f)),
      E107SkewWallBlocks.supported ac (fun i => height (f i)) (view inc)
        (fun i j ij => cp _ _ (inc ij)) ?_⟩
    intro i j k ij jk
    have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact one
    · exact two
  | cap x y z t u h l =>
    obtain ⟨xy,yz,zt,tu,uh,hl⟩ := of_decide_eq_true ordered
    obtain ⟨one,two,three,four,five⟩ := witness
    let f : Fin 7 → I := ![x,y,z,t,u,h,l]
    have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
      intro i; fin_cases i <;> first | exact xy | exact yz | exact zt | exact tu | exact uh | exact hl)
    apply Or.inr
    refine ⟨_,ground f,E107ChainForcing.size_of_angular (view inc),E107ChainForcing.cap_poly ?_⟩
    apply E107ChainForcing.cap_of_consecutive (view inc)
    intro i
    fin_cases i <;> apply lt_of_not_ge <;> first | exact one | exact two | exact three | exact four | exact five
  | chord x y z t u h m =>
    obtain ⟨xy,yz,zt,tu,uh,xm,mh⟩ := of_decide_eq_true ordered
    obtain ⟨one,two,three,four,up⟩ := witness
    let f : Fin 6 → I := ![x,y,z,t,u,h]
    have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
      intro i; fin_cases i <;> first | exact xy | exact yz | exact zt | exact tu | exact uh)
    have down : E107ChainForcing.StrictCap (p ∘ f) := by
      apply E107ChainForcing.cap_of_consecutive (view inc)
      intro i
      fin_cases i <;> apply lt_of_not_ge <;> first | exact one | exact two | exact three | exact four
    have localGP : GP (insert a (points p)) := fun _ h _ h' _ h'' =>
      gp _ ((insert_subset am (support pm)) h) _ ((insert_subset am (support pm)) h') _ ((insert_subset am (support pm)) h'')
    have inj := E107ChainForcing.inj_of_angular ap
    have nz := gp _ (pm x) _ (pm m) _ (pm h) (inj.ne xm.ne) (inj.ne (xm.trans mh).ne) (inj.ne mh.ne)
    obtain ⟨size,poly⟩ := E107ChainForcing.cap_with_three_cup (k:=4) ap localGP f inc m
      (show f 0 < m from xm) (show m < f 5 from mh) (lt_of_le_of_ne up nz.symm) down
    exact Or.inr ⟨_,insert_subset (pm m) (ground f),size,poly⟩
  | pack a' b' c' d e f g h i =>
    obtain ⟨ab,bc,cd,de,ef,fg,gh,hi⟩ := of_decide_eq_true ordered
    obtain ⟨one,two,three⟩ := witness
    apply Or.inr
    rcases three_spans mono ab bc cd de ef fg gh hi with eq|eq|eq
    · exact mixed _ _ _ ab bc eq one
    · exact mixed _ _ _ de ef eq two
    · exact mixed _ _ _ gh hi eq three

private def firstPair (x : Fin 4 → ℚ) (t : ℚ) : Fin 3 :=
  if t ≤ x 0 then 0 else if t ≤ x 1 then 1 else 2

private theorem first_mono (x : Fin 4 → ℚ) : Monotone (firstPair x) := by
  intro t u tu
  unfold firstPair
  split_ifs <;> first | decide | order

private theorem covers_pair {x y : Fin 4 → ℚ} (xm : Monotone x) (ym : Monotone y)
    {t u : ℚ} (two : ∃ j k, j<k ∧ t≤x j ∧ y k≤u) :
    let v := firstPair x t
    (t ≤ x v.castSucc ∧ y v.castSucc ≤ u) ∧ (t ≤ x v.succ ∧ y v.succ ≤ u) := by
  obtain ⟨j,k,jk,lo,hi⟩ := two
  let v := firstPair x t
  have start : v.castSucc ≤ j := by
    dsimp [v,firstPair]
    split_ifs with left mid
    · exact Fin.zero_le _
    · by_contra! before
      change j.val < 1 at before
      have e : j=0 := Fin.ext (by change j.val=0; omega)
      exact left (e ▸ lo)
    · by_contra! before
      change j.val < 2 at before
      exact mid (lo.trans (xm (show j≤1 by change j.val≤1; omega)))
  have next : v.succ ≤ k := by change v.val+1≤k.val; change v.val≤j.val at start; omega
  have lt : v.castSucc<v.succ := Fin.castSucc_lt_succ
  have low : t ≤ x v.castSucc := by
    dsimp [v,firstPair]
    split_ifs with left mid
    · exact left
    · exact mid
    · exact lo.trans (xm (show j≤2 by omega))
  exact ⟨⟨low,(ym (lt.le.trans next)).trans hi⟩,⟨low.trans (xm lt.le),(ym next).trans hi⟩⟩

private theorem pair_angles {n} {s : Point} {z : Fin n → Point} (zang : Angular s z)
    {j k : Fin n} (jk : j<k) : Angular s ![z j,z k] := by
  intro a b ab
  fin_cases a <;> fin_cases b <;> first | exact zang _ _ jk | (exfalso; revert ab; decide)

/-- Crossing the open edge is equivalent in general position to the
nonnegative four-determinant test on one vertex from either side. -/
def Cross (a c u z : Point) : Prop := 0 ≤ four a c u z

theorem opposite_four {p : I → Point} {z : Fin 4 → Point} {a c : Point} {M : Finset Point}
    (gp : GP M) (am : a∈M) (cm : c∈M) (ac : a≠c) (pm : ∀i,p i∈M) (zm : ∀j,z j∈M)
    (height : ∀i,0<area a c (p i)) (below : ∀j,area a c (z j)<0)
    (pa : Angular a p) (pc : Angular c p) (za : Angular a z) (zc : Angular c z)
    (cover : ∀ i, ∃ j k, j<k ∧ Cross a c (p i) (z j) ∧ Cross a c (p i) (z k)) :
    Outcome M a c := by
  let coord := chart a c (p 0)
  let x := fun j => (coord (z j)).1
  let y := fun j => (coord (z j)).2
  have plus := height 0
  have orderP : StrictMono (fun i => (coord (p i)).1) :=
    fun i j ij => (ray_orders plus (height i) (height j)).1.mpr (pa i j ij)
  have xm : StrictMono x := by
    intro i j ij
    have eq := (E107CrossWallChains.nonzero_gaps (o:=p 0) (below i).ne (below j).ne).1
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg (below i) (below j))).mp
      (eq.symm ▸ mul_pos plus (za i j ij)))
  have ym : StrictMono y := by
    intro i j ij
    have eq := (E107CrossWallChains.nonzero_gaps (o:=p 0) (below i).ne (below j).ne).2
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg (below i) (below j))).mp
      (eq.symm ▸ mul_pos plus (zc i j ij)))
  let color := fun i => firstPair x (coord (p i)).1
  have crosses (i j) : Cross a c (p i) (z j) ↔ (coord (p i)).1≤x j ∧ y j≤(coord (p i)).2 :=
    E107CrossWallChains.cross_in_chart plus (height i) (below j)
  have assigned (i) : Cross a c (p i) (z (color i).castSucc) ∧ Cross a c (p i) (z (color i).succ) := by
    obtain ⟨j,k,jk,first,last⟩ := cover i
    have both := covers_pair xm.monotone ym.monotone
      ⟨j,k,jk,((crosses i j).mp first).1,((crosses i k).mp last).2⟩
    exact ⟨(crosses _ _).mpr both.1,(crosses _ _).mpr both.2⟩
  have mono : Monotone color := (first_mono x).comp orderP.monotone
  apply three_classes gp am cm ac pm height pa pc color mono
  intro i j k ij jk eq positive
  have mid : color i=color j := le_antisymm (mono ij.le) (eq ▸ mono jk.le)
  let f : Fin 3 → I := ![i,j,k]
  have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by intro t; fin_cases t <;> first | exact ij | exact jk)
  let U := points (p ∘ f)
  have angular : Angular a (p ∘ f) := fun _ _ h => pa _ _ (inc h)
  have viewC : Angular c (p ∘ f) := fun _ _ h => pc _ _ (inc h)
  have turns : Turns (p ∘ f) := by
    intro x y z xy yz
    have first : x=0 := by omega
    have second : y=1 := by omega
    have third : z=2 := by omega
    subst x; subst y; subst z; exact positive
  let old : Fin 2 → Point := ![z (color i).castSucc,z (color i).succ]
  have groundOld : ∀ u, old u∈M := by intro u; fin_cases u <;> apply zm
  have sideOld : ∀ u, area a c (old u)<0 := by intro u; fin_cases u <;> apply below
  have coverOld (t : Fin 3) : color (f t)=color i := by
    fin_cases t <;> first | rfl | exact mid.symm | exact eq.symm
  apply E107CrossWallChains.two_over_three gp am cm ac (support (fun t => pm (f t))) groundOld
    (E107ChainForcing.size_of_angular angular) _ sideOld
    ((polygon_iff_turns (fun t => height (f t)) angular viewC).mpr turns)
    (pair_angles za Fin.castSucc_lt_succ) (pair_angles zc Fin.castSucc_lt_succ)
  · intro u hu t
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    have both := assigned (f v)
    rw [coverOld v] at both
    fin_cases t <;> first | exact both.1 | exact both.2
  · intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact height (f v)

#print axioms three_classes
#print axioms opposite_four
end E107OppositeFour
