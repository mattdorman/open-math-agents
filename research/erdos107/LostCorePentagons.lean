import OppositePentagonPair
import ManyWedgeWall
import ArbitraryOldCoverage

/-! # The four vertices of a disappearing heptagon

At a single vertical wall the seven labels that cease to be convex must
contain all three changing labels. The four remaining labels are on the
old side, and each pair has the same angular order at both anchors.
If two such labels cross to both endpoint flanks of any positive anchored
pentagon, the two anchors, its three flanks and this very pair are a
stationary convex seven, independent of the mover's height.
-/

namespace E107LostCorePentagons
open Finset E107RationalWall E107RealWallEdge E107RealWallGeometry E107MutationWall
open E107WallInterpolation (place old_turn fixed)
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)
open E107RealIntervalCoverage (Reaches)
open E107ArbitraryOldCoverage (oldSide SurvivesOrGains)
open scoped Classical
noncomputable section

def core {m : ℕ} (S : Finset (Fin m)) (a b c : Fin m) := S \ {a,b,c}

/-- Crossing both extreme flank segments to the open chord. -/
def EndHits {m : ℕ} (D : Fin m → Fin m → Fin m → ℝ) (c a r t z : Fin m) : Prop :=
  Reaches D c a r z ∧ Reaches D c a t z

def labels {m : ℕ} (c a r s t u w : Fin m) : Finset (Fin m) :=
  {c,a,r,s,t,u,w}

/-- These exact seven labels omit the moving point and remain geometrically
convex at every ordinate of the mover. -/
def Stationary {m : ℕ} (b : Fin m) (x y : Fin m → ℝ) (V : Finset (Fin m)) : Prop :=
  b∉V ∧ V.card=7 ∧ InConvexPosition x y V ∧
    ∀ h : ℝ, InConvexPosition x (height b true (x,y,h)) V

/-- Geometry of the specified lost set's four nonchanging labels, without
an existential choice of an unrelated old hexagon. -/
theorem lost_core {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    {S : Finset (Fin m)} (seven : S.card=7) (hept : Polygon b (x,y,v) S)
    (lost : ¬Polygon b (x,height b true (x,y,v),v) S) :
    ({a,b,c}:Finset (Fin m)) ⊆ S ∧ (core S a b c).card=4 ∧
    core S a b c ⊆ oldSide a b c (turn b false (x,y,v)) ∧
    Polygon b (x,y,v) (insert a (insert c (core S a b c))) ∧
    ∀ i∈core S a b c, ∀ j∈core S a b c, i≠j →
      0 < turn b false (x,y,v) c i j * turn b false (x,y,v) a i j := by
  classical
  let D := turn b false (x,y,v)
  let T : Finset (Fin m) := {a,b,c}
  let K := core S a b c
  have contained : T⊆S := by
    by_contra away
    obtain ⟨p,q,wall,_,old,new⟩ := rational_model order ab bc rise positive single
    exact lost ((new S).mpr ((convex_unchanged wall.single (subset_univ S) away).mp ((old S).mp hept)))
  have cardT : T.card=3 := by simp [T,ab.ne,(ab.trans bc).ne,bc.ne]
  have ks : K⊆S := sdiff_subset
  have restrict {U : Finset (Fin m)} (sub : U⊆S) : Polygon b (x,y,v) U :=
    fun i hi j hj k hk l hl => hept i (sub hi) j (sub hj) k (sub hk) l (sub hl)
  have off {z} (hz : z∈K) : z≠a ∧ z≠b ∧ z≠c := by
    have notin := (mem_sdiff.mp hz).2
    simpa only [mem_insert,mem_singleton,not_or] using notin
  have acmem : a∈S ∧ c∈S := ⟨contained (by simp [T]),contained (by simp [T])⟩
  have below {z} (hz : z∈K) : D c a z<0 := by
    obtain ⟨za,_,zc⟩ := off hz
    have nz := (E107ManyWedgeWall.regular single a c z (ab.trans bc).ne za.symm zc.symm).1
    have pos : 0<D a c z := by
      by_contra! nonpos
      have sz : ({z}:Finset (Fin m))⊆S := singleton_subset_iff.mpr (ks hz)
      have sep : Disjoint ({z}:Finset (Fin m)) T := by
        rw [disjoint_singleton_left];exact (mem_sdiff.mp hz).2
      have notConvex := ((E107RealWallEdge.competing_core_iff order ab bc rise positive single sep (singleton_nonempty z)).mpr
        ⟨restrict (insert_subset acmem.1 (insert_subset acmem.2 sz)),
          fun i hi => (mem_singleton.mp hi) ▸ lt_of_le_of_ne nonpos nz⟩).2
      exact notConvex (restrict (union_subset sz contained))
    have reverse : D c a z = -D a c z := by dsimp [D,turn];ring
    exact reverse ▸ neg_lt_zero.mpr pos
  refine ⟨contained,?_,?_,restrict (insert_subset acmem.1 (insert_subset acmem.2 ks)),?_⟩
  · change (S\T).card=4
    rw [card_sdiff_of_subset contained,seven,cardT]
  · intro z hz
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(off hz).2.1,mem_univ _⟩,below hz⟩
  · intro i hi j hj ij
    have pos := hept c acmem.2 a acmem.1 i (ks hi) j (ks hj)
    change 0 ≤ D c a i * D c a j * D c i j * D a i j at pos
    rw [mul_assoc _ (D c i j)] at pos
    have nonneg := (mul_nonneg_iff_of_pos_left (mul_pos_of_neg_of_neg (below hi) (below hj))).mp pos
    have nzc := (E107ManyWedgeWall.regular single c i j (off hi).2.2.symm (off hj).2.2.symm ij).1
    have nza := (E107ManyWedgeWall.regular single a i j (off hi).1.symm (off hj).1.symm ij).1
    exact lt_of_le_of_ne nonneg (mul_ne_zero nzc nza).symm

private theorem stationary_named {m : ℕ} {b c a r s t u w : Fin m} {x y : Fin m → ℝ}
    (pos : ConvexIndependent ℝ ((place x y) ∘ ![c,u,w,a,r,s,t]))
    (away : ∀ i∈labels c a r s t u w, i≠b) :
    Stationary b x y (labels c a r s t u w) := by
  classical
  let f : Fin 7 → Fin m := ![c,u,w,a,r,s,t]
  have ranges : univ.image f = labels c a r s t u w := by
    ext j
    simp only [mem_image,mem_univ,true_and,labels,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [f]
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ |
        exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩
  have inj : Function.Injective f := fun _ _ eq => pos.injective (congrArg (place x y) eq)
  have geometric (h : Fin m → ℝ) (same : ∀ i,place x h (f i)=place x y (f i)) :
      InConvexPosition x h (labels c a r s t u w) := by
    have img : (vertices x h (labels c a r s t u w) : Set Point) = Set.range ((place x y) ∘ f) := by
      change (((labels c a r s t u w).image (place x h) : Finset Point) : Set Point) = _
      rw [←ranges]
      simp [Finset.image_image,Function.comp_def,same]
    unfold InConvexPosition;rw [img];exact pos.range
  refine ⟨fun h=>away b h rfl,?_,geometric y (fun _=>rfl),fun h=>geometric _ (fun i=>fixed x y h (away (f i) ?_))⟩
  · rw [←ranges,card_image_of_injective _ inj];rfl
  · exact ranges ▸ mem_image_of_mem f (mem_univ i)

/-- The two old witnesses need only pass the final near-anchor test and the
first far-anchor test in their common angular order. -/
theorem named_survivor {m : ℕ} {b c a r s t u w : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (pent : Positive ![place x y c, place x y a, place x y r, place x y s, place x y t])
    (oldU : turn b false (x,y,v) c a u<0) (oldW : turn b false (x,y,v) c a w<0)
    (orderC : 0<turn b false (x,y,v) c u w) (orderA : 0<turn b false (x,y,v) a u w)
    (near : turn b false (x,y,v) c t u<0) (far : 0<turn b false (x,y,v) a r w)
    (away : ∀ i∈labels c a r s t u w, i≠b) : Stationary b x y (labels c a r s t u w) := by
  simp only [old_turn] at oldU oldW orderC orderA near far
  let p := place x y
  have swap (e f g : Fin m) : orient (p e) (p g) (p f) = -orient (p e) (p f) (p g) := by unfold orient;ring
  have cycle (e f g : Fin m) : orient (p e) (p f) (p g) = orient (p f) (p g) (p e) := by unfold orient;ring
  have ind := E107OppositePentagonPair.convex_of_tests pent
    ((swap c a u).trans_gt (neg_pos.mpr oldU)) ((swap c a w).trans_gt (neg_pos.mpr oldW))
    orderC ((cycle a u w).symm ▸ orderA) ((swap c t u).trans_gt (neg_pos.mpr near)) ((cycle w a r) ▸ far)
  apply stationary_named (b:=b) (u:=u) (w:=w) (x:=x) (y:=y) _ away
  convert ind using 1
  funext i;fin_cases i <;> rfl

private theorem excludes_stationary {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (single : Single b (x,y,v) {a,b,c})
    (absent : ¬SurvivesOrGains a b c x y v) {V : Finset (Fin m)} (h : Stationary b x y V) : False :=
  absent ((survives_or_gains_iff a b c x y v order single).mpr <|
    Or.inl ⟨V,h.2.1,h.2.2.1,h.2.2.2 v⟩)

private theorem away_named {m : ℕ} {b c a r s t u w : Fin m}
    (cb : c≠b) (ab : a≠b) (flanks : r≠b ∧ s≠b ∧ t≠b) (ub : u≠b) (wb : w≠b) :
    ∀ i∈labels c a r s t u w, i≠b := by
  intro i hi
  simp only [labels,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [cb,ab,flanks.1,flanks.2.1,flanks.2.2,ub,wb]

/-- For two named members of the actual disappearing core, agreeing at
the near anchor automatically implies agreement at the far one. The
survivor retains precisely the two anchors and the given two old vertices
of the disappearing seven. -/
theorem exact_core_pair {m : ℕ} {a b c r s t u w : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    {S : Finset (Fin m)} (seven : S.card=7) (hept : Polygon b (x,y,v) S)
    (lost : ¬Polygon b (x,height b true (x,y,v),v) S)
    (pent : Positive ![place x y c, place x y a, place x y r, place x y s, place x y t])
    (flanks : r≠b ∧ s≠b ∧ t≠b) (hu : u∈core S a b c) (hw : w∈core S a b c) (uw : u≠w)
    (uHits : EndHits (turn b false (x,y,v)) c a r t u)
    (wHits : EndHits (turn b false (x,y,v)) c a r t w) :
    Stationary b x y (labels c a r s t u w) ∧ labels c a r s t u w ∩ S = {c,a,u,w} := by
  obtain ⟨inside,_,ground,_,same⟩ := lost_core order ab bc rise positive single seven hept lost
  have oldU := mem_filter.mp (ground hu)
  have oldW := mem_filter.mp (ground hw)
  let D := turn b false (x,y,v)
  have reverse (l i j : Fin m) : D l j i = -D l i j := by dsimp [D,turn];ring
  constructor
  · rcases mul_pos_iff.mp (same _ hu _ hw uw) with ⟨pos,yes⟩|⟨neg,back⟩
    · exact named_survivor pent oldU.2 oldW.2 pos yes uHits.2.1 wHits.1.2
        (away_named bc.ne' ab.ne flanks (mem_erase.mp oldU.1).1 (mem_erase.mp oldW.1).1)
    · have swapped : labels c a r s t u w = labels c a r s t w u := by
        ext h;simp only [labels,mem_insert,mem_singleton];tauto
      rw [swapped]
      exact named_survivor pent oldW.2 oldU.2 ((reverse c u w).trans_gt (neg_pos.mpr neg))
        ((reverse a u w).trans_gt (neg_pos.mpr back)) wHits.2.1 uHits.1.2
        (away_named bc.ne' ab.ne flanks (mem_erase.mp oldW.1).1 (mem_erase.mp oldU.1).1)
  · have outside (q : Fin m) (off : q≠b) (above : 0 < orient (place x y c) (place x y a) (place x y q)) : q∉S := by
      intro h
      have qc : q≠c := by rintro rfl;simp [orient] at above
      have qa : q≠a := by rintro rfl;simp [orient,mul_comm] at above
      have member : q∈core S a b c := mem_sdiff.mpr ⟨h,by simp [qa,qc,off]⟩
      have below := (mem_filter.mp (ground member)).2
      rw [old_turn] at below
      exact above.not_gt below
    have nr := outside r flanks.1 (pent 0 1 2 (by decide) (by decide))
    have ns := outside s flanks.2.1 (pent 0 1 3 (by decide) (by decide))
    have nt := outside t flanks.2.2 (pent 0 1 4 (by decide) (by decide))
    have cm := inside (show c∈({a,b,c}:Finset _) by simp)
    have am := inside (show a∈({a,b,c}:Finset _) by simp)
    have um := (mem_sdiff.mp hu).1
    have wm := (mem_sdiff.mp hw).1
    ext k
    simp only [mem_inter,labels,mem_insert,mem_singleton]
    grind

/-- In ambient general position, a positive anchored pentagon has at most one
doubly crossing member of any aligned old four if the move loses the last seven.
No signs outside the five pentagon vertices, two anchors, and selected old points
need agree with a seed reference. -/
theorem capacity_for_pentagon {m : ℕ} {a b c r s t : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (single : Single b (x,y,v) {a,b,c})
    (pent : Positive ![place x y c, place x y a, place x y r, place x y s, place x y t])
    (flanks : r≠b ∧ s≠b ∧ t≠b) (Z : Fin 4 → Fin m)
    (ground : ∀ j, Z j∈oldSide a b c (turn b false (x,y,v)))
    (atC : ∀i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j))
    (atA : ∀i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j))
    (absent : ¬SurvivesOrGains a b c x y v) :
    (univ.filter fun j : Fin 4 => EndHits (turn b false (x,y,v)) c a r t (Z j)).card ≤ 1 := by
  classical
  by_contra! two
  obtain ⟨i,mi,j,mj,distinct⟩ := one_lt_card.mp two
  have build (i j : Fin 4) (ij : i<j) (hi : EndHits (turn b false (x,y,v)) c a r t (Z i))
      (hj : EndHits (turn b false (x,y,v)) c a r t (Z j)) : False := by
    have gi := mem_filter.mp (ground i)
    have gj := mem_filter.mp (ground j)
    apply excludes_stationary order single absent
    apply named_survivor pent gi.2 gj.2 (atC _ _ ij) (atA _ _ ij) hi.2.1 hj.1.2
    exact away_named bc.ne' ab.ne flanks (mem_erase.mp gi.1).1 (mem_erase.mp gj.1).1
  rcases lt_or_gt_of_ne distinct with ij|ji
  · exact build i j ij (mem_filter.mp mi).2 (mem_filter.mp mj).2
  · exact build j i ji (mem_filter.mp mj).2 (mem_filter.mp mi).2

#print axioms lost_core
#print axioms named_survivor
#print axioms exact_core_pair
#print axioms capacity_for_pentagon
end
end E107LostCorePentagons
