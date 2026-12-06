import JointInsertionRules
import WallSideInterpolation

/-! # Transferring an insertion certificate across a single real wall

The labels before `base` form a fixed seed. Its last label `b` moves
upward across the segment between stationary anchors `a` and `c`.
The other labels may occupy arbitrary locations on the opposite side.
The certificate prescribes only signs of stationary triples. To check
a requested turn ending in `b`, test the same stationary secant at
both anchors. A secant separating the anchors cannot pass this test.
-/
namespace E107ManyWedgeWall
open Finset E107WallInterpolation E107RealWallEdge E107RationalWall E107RealWallGeometry
open E107JointInsertion (Triple Literal Rule demands SideOK)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

variable {N : ℕ}

private def rotate (b : Fin N) (t : Triple N) : Triple N :=
  if t.1=b then (t.2.1,t.2.2,t.1) else if t.2.1=b then (t.2.2,t.1,t.2.1) else t

private theorem rotate_turn (p : Fin N → Point) (b : Fin N) (t : Triple N) :
    E107JointInsertion.turn p (rotate b t) = E107JointInsertion.turn p t := by
  unfold rotate
  split
  · unfold E107JointInsertion.turn orient; dsimp; ring
  split
  · unfold E107JointInsertion.turn orient; dsimp; ring
  · rfl

private def atAnchor (i j k : Fin N) (s : Bool) : List (Literal N) :=
  if i=k ∨ j=k then [] else [((i,j,k),s)]

/-- Replace a turn at the moving point by its two fixed-anchor tests. -/
def stationaryRows (c a b : Fin N) (d : Literal N) : List (Literal N) :=
  let t := rotate b d.1
  if t.2.2=b then atAnchor t.1 t.2.1 c d.2 ++ atAnchor t.1 t.2.1 a d.2 else [(t,d.2)]

def MatchesStationary (c a b : Fin N) (base : ℕ) (rules : List (Rule N)) (p : Fin N → Point) : Prop :=
  ∀ r ∈ rules, ∀ d ∈ demands base r, ∀ e ∈ stationaryRows c a b d,
    Signed e.2 (E107JointInsertion.turn p e.1)

private def header (c a b : Fin N) (t : Triple N) (s : Bool) : Bool :=
  decide (t.1≠t.2.1 ∧ t.1≠b ∧ t.2.1≠b ∧
    (t.2.2=b → t.1=c → t.2.1=a → s=false) ∧ (t.2.2=b → t.1=a → t.2.1=c → s=true))

private def correct (b : Fin N) (ref : Fin N → Fin N → Fin N → ℤ) (e : Literal N) : Bool :=
  let u := ref e.1.1 e.1.2.1 e.1.2.2
  decide (e.1.1.val<b.val ∧ e.1.2.1.val<b.val ∧ e.1.2.2.val<b.val) &&
    (if e.2 then decide (0<u) else decide (u<0))

/-- Check the stationary signs against integer reference determinants.
All three labels of each retained comparison must precede the hinge. -/
def audited (c a b : Fin N) (ref : Fin N → Fin N → Fin N → ℤ) (d : Literal N) : Bool :=
  header c a b (rotate b d.1) d.2 && (stationaryRows c a b d).all (correct b ref)

variable {c a b : Fin N} {ref : Fin N → Fin N → Fin N → ℤ} {base : ℕ} {rules : List (Rule N)}

abbrev Audit (c a b : Fin N) (ref : Fin N → Fin N → Fin N → ℤ) (base : ℕ) (rules : List (Rule N)) :=
  rules.all (fun r => (demands base r).all (audited c a b ref)) = true

/-- A rule list passes precisely when its two consecutive pieces pass. -/
theorem all_of_parts {α : Type} {xs : List α} {test : α → Bool} (n : ℕ)
    (left : (xs.take n).all test = true) (right : (xs.drop n).all test = true) : xs.all test = true := by
  simpa only [←List.all_append,List.take_append_drop] using (Bool.and_eq_true_iff.mpr ⟨left,right⟩)

open Lean in
private partial def chunkChecks (size : ℕ) : MacroM (TSyntax `tactic) := do
  if size ≤ 32 then return ← `(tactic| as_aux_lemma => decide +kernel)
  let smaller ← chunkChecks (size/2)
  let halfway := quote (size/2)
  `(tactic| (apply E107ManyWedgeWall.all_of_parts $halfway) <;> $smaller)

/-- Check small groups separately so the kernel can release the arithmetic
used in earlier groups. The size supplies a splitting schedule. -/
macro "check_wedge_rows " size:num : tactic => chunkChecks size.getNat

private theorem audited_of_mem (checked : Audit c a b ref base rules)
    {r : Rule N} (hr : r ∈ rules) {d : Literal N} (hd : d ∈ demands base r) :
    audited c a b ref d = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked r hr) d hd

/-- Every retained stationary comparison is realized by the integer data. -/
theorem stationary_checked (checked : Audit c a b ref base rules) {r : Rule N} (hr : r ∈ rules)
    {d : Literal N} (hd : d ∈ demands base r) {e : Literal N} (he : e ∈ stationaryRows c a b d) :
    e.1.1.val<b.val ∧ e.1.2.1.val<b.val ∧ e.1.2.2.val<b.val ∧
      (if e.2 then 0<ref e.1.1 e.1.2.1 e.1.2.2 else ref e.1.1 e.1.2.1 e.1.2.2<0) := by
  have data := (Bool.and_eq_true_iff.mp (audited_of_mem checked hr hd)).2
  obtain ⟨kept,signed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp data e he)
  obtain ⟨i,j,k⟩ := of_decide_eq_true kept
  refine ⟨i,j,k,?_⟩
  cases bit : e.2 <;> simpa only [bit,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq] using signed

/-- The three cyclic ways to write the same oriented triple. -/
def CyclicMatch (t : Triple N) (u v w : Fin N) : Prop :=
  t=(u,v,w) ∨ t=(w,u,v) ∨ t=(v,w,u)

/-- A stationary secant whose two anchor determinants have opposite
signs cannot occur in a checked fixed demand involving the hinge. -/
theorem omits_straddling_secant (checked : Audit c a b ref base rules) (u v : Fin N)
    (ub : u≠b) (vb : v≠b) (uc : u≠c) (vc : v≠c) (ua : u≠a) (va : v≠a)
    (straddles : ref u v c * ref u v a < 0) {r : Rule N} (hr : r∈rules)
    {d : Literal N} (hd : d∈demands base r) : ¬CyclicMatch d.1 u v b := by
  intro which
  have rotated : rotate b d.1=(u,v,b) := by
    rcases which with h|h|h <;> simp [h,rotate,ub,vb]
  have tested (k : Fin N) (hk : k=c ∨ k=a) (uk : u≠k) (vk : v≠k) :
      if d.2 then 0<ref u v k else ref u v k<0 := by
    have mem : (((u,v,k),d.2) : Literal N) ∈ stationaryRows c a b d := by
      rcases hk with rfl|rfl <;> simp [stationaryRows,rotated,atAnchor,uk,vk]
    exact (stationary_checked checked hr hd mem).2.2.2
  have right := tested c (Or.inl rfl) uc vc
  have left := tested a (Or.inr rfl) ua va
  cases bit : d.2
  · simp only [bit,Bool.false_eq_true,if_false] at right left
    exact (mul_nonneg_of_nonpos_of_nonpos right.le left.le).not_gt straddles
  · simp only [bit,if_true] at right left
    exact (mul_nonneg right.le left.le).not_gt straddles

/-- Matching the stationary order type suffices for the selected comparisons. -/
theorem matches_stationary_of_type (checked : Audit c a b ref base rules) (p : Fin N → Point)
    (agree : ∀ i j k : Fin N, i.val<b.val → j.val<b.val → k.val<b.val → ref i j k ≠ 0 →
      0 < (ref i j k : ℝ)*orient (p i) (p j) (p k)) : MatchesStationary c a b base rules p := by
  intro r hr d hd e he
  obtain ⟨i,j,k,sg⟩ := stationary_checked checked hr hd he
  cases bit : e.2
  · simp only [bit,Bool.false_eq_true,if_false] at sg
    have neg : (ref e.1.1 e.1.2.1 e.1.2.2 : ℝ)<0 := by exact_mod_cast sg
    exact ((mul_pos_iff.mp (agree _ _ _ i j k sg.ne)).resolve_left (fun h=>neg.not_gt h.1)).2
  · simp only [bit,if_true] at sg
    have pos : (0:ℝ)<ref e.1.1 e.1.2.1 e.1.2.2 := by exact_mod_cast sg
    exact (mul_pos_iff_of_pos_left pos).mp (agree _ _ _ i j k sg.ne')

/-- Interpret the fixed demands after any legal crossing of the anchor segment. -/
theorem after_signs (checked : Audit c a b ref base rules) {m} (f : Fin N ↪ Fin m)
    {x y : Fin m → ℝ} {v : ℝ} (order : StrictMono x) (ab : f a < f b) (bc : f b < f c)
    (rise : y (f b)<v) (positive : 0 < turn (f b) false (x,y,v) (f a) (f b) (f c))
    (single : Single (f b) (x,y,v) {f a,f b,f c})
    (pattern : MatchesStationary c a b base rules (place x y ∘ f)) :
    ∀ r ∈ rules, ∀ d ∈ demands base r,
      Signed d.2 (E107JointInsertion.turn (place x (height (f b) true (x,y,v)) ∘ f) d.1) := by
  intro r hr d hd
  let p := place x y ∘ f
  let q := place x (height (f b) true (x,y,v)) ∘ f
  let t := rotate b d.1
  have shape := (Bool.and_eq_true_iff.mp (audited_of_mem checked hr hd)).1
  obtain ⟨ij,ib,jb,sca,sac⟩ := of_decide_eq_true (show header c a b t d.2 = true from shape)
  have fixedAt (i : Fin N) (other : i≠b) : q i = p i := fixed x y v (f.injective.ne other)
  rw [←rotate_turn _ b]
  change Signed d.2 (E107JointInsertion.turn q t)
  by_cases moving : t.2.2=b
  · change Signed d.2 (orient (q t.1) (q t.2.1) (q t.2.2))
    rw [moving]
    change Signed d.2 (orient (place x (height (f b) true (x,y,v)) (f t.1))
      (place x (height (f b) true (x,y,v)) (f t.2.1)) (place x (height (f b) true (x,y,v)) (f b)))
    rw [←new_turn]
    have neg := post_negative ab bc positive single
    by_cases hca : t.1=c ∧ t.2.1=a
    · rw [hca.1,hca.2,sca moving hca.1 hca.2]
      change turn (f b) true (x,y,v) (f c) (f a) (f b)<0
      rwa [show turn (f b) true (x,y,v) (f c) (f a) (f b) =
        turn (f b) true (x,y,v) (f a) (f b) (f c) by unfold turn; ring]
    by_cases hac : t.1=a ∧ t.2.1=c
    · rw [hac.1,hac.2,sac moving hac.1 hac.2]
      change 0<turn (f b) true (x,y,v) (f a) (f c) (f b)
      rw [show turn (f b) true (x,y,v) (f a) (f c) (f b) =
        -turn (f b) true (x,y,v) (f a) (f b) (f c) by unfold turn; ring]
      exact neg_pos.mpr neg
    have others : ¬(f t.1=f a ∧ f t.2.1=f c ∨ f t.1=f c ∧ f t.2.1=f a) := by
      simpa only [EmbeddingLike.apply_eq_iff_eq,not_or] using And.intro hac hca
    have atEnd (k : Fin N) (hk : k=a ∨ k=c) (hi : f t.1≠f k) (hj : f t.2.1≠f k) :
        Signed d.2 (turn (f b) false (x,y,v) (f t.1) (f t.2.1) (f k)) := by
      have ik : t.1≠k := fun eq => hi (congrArg f eq)
      have jk : t.2.1≠k := fun eq => hj (congrArg f eq)
      have mem : (((t.1,t.2.1,k),d.2) : Literal N) ∈ stationaryRows c a b d := by
        change _∈(if t.2.2=b then atAnchor t.1 t.2.1 c d.2 ++ atAnchor t.1 t.2.1 a d.2 else [(t,d.2)])
        rcases hk with rfl|rfl <;> simp [moving,atAnchor,ik,jk]
      simpa only [old_turn,E107JointInsertion.turn,Function.comp_apply] using pattern _ hr _ hd _ mem
    exact anchor_side order ab bc rise positive single (f.injective.ne ij) (f.injective.ne ib)
      (f.injective.ne jb) others _ (atEnd a (Or.inl rfl)) (atEnd c (Or.inr rfl))
  · have mem : ((t,d.2) : Literal N) ∈ stationaryRows c a b d := by
      change _∈(if t.2.2=b then _ else [(t,d.2)])
      simp [moving]
    change Signed d.2 (orient (q t.1) (q t.2.1) (q t.2.2))
    rw [fixedAt _ ib,fixedAt _ jb,fixedAt _ moving]
    exact pattern _ hr _ hd _ mem

theorem regular {m} {b : Fin m} {x y : Fin m → ℝ} {v : ℝ} {T : Finset (Fin m)}
    (single : Single b (x,y,v) T) (i j k : Fin m) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      turn b false (x,y,v) i j k≠0 ∧ turn b true (x,y,v) i j k≠0 := by
    have h := single i j k ij ik jk
    have nz : turn b false (x,y,v) i j k * turn b true (x,y,v) i j k ≠ 0 := by
      change (if _ then _ else _) at h
      split at h <;> first | exact h.ne | exact h.ne'
    exact mul_ne_zero_iff.mp nz

/-- A refutation forces the same seven-label convex polygon before and
after the wall. One vertex is an arbitrary opposite-side insertion. -/
theorem survives_of_sides (checked : Audit c a b ref base rules)
    (valid : ∀ r ∈ rules, E107JointInsertion.valid base r = true)
    (refutation : ∀ d : Triple N → Bool, ¬∀ r ∈ rules, ∃ l ∈ E107JointInsertion.row base r, d l.1 = l.2)
    (hinge : b.val<base) {m} (f : Fin N ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f a < f b) (bc : f b < f c) (rise : y (f b)<v)
    (positive : 0 < turn (f b) false (x,y,v) (f a) (f b) (f c))
    (single : Single (f b) (x,y,v) {f a,f b,f c})
    (pattern : MatchesStationary c a b base rules (place x y ∘ f))
    (below : ∀ i : Fin N, base ≤ i.val → turn (f b) false (x,y,v) (f c) (f a) (f i)<0)
    (side : ∀ r ∈ rules, SideOK (place x (height (f b) true (x,y,v)) ∘ f) r) :
    ∃ S ⊆ univ.map f, (∃ i : Fin N, base ≤ i.val ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f b) true (x,y,v)) S := by
  classical
  let z := height (f b) true (x,y,v)
  let q := place x z
  have fresh (i : Fin N) (hi : base ≤ i.val) : f i≠f b :=
    f.injective.ne (fun eq => hinge.not_ge (eq ▸ hi))
  obtain ⟨g,_,newLabel,ind⟩ := E107JointInsertion.insertions_force base rules (q ∘ f)
    valid refutation (after_signs checked f order ab bc rise positive single pattern) (by
      intro i j k ij ik jk _
      exact (new_turn (f b) x y v _ _ _) ▸ (regular single _ _ _ (f.injective.ne ij) (f.injective.ne ik)
        (f.injective.ne jk)).2) side
  obtain ⟨T,sz,⟨i,im,hi⟩,convex⟩ := E107JointInsertion.label_witness newLabel ind
  let S := T.map f
  have count : S.card=7 := by simpa only [S,card_map] using sz
  have imageEq : vertices x z S = T.image (q ∘ f) := by
    change (T.map f).image q = T.image (q ∘ f)
    simp only [map_eq_image,image_image,Function.comp_def]
  have afterGeom : InConvexPosition x z S := by
    unfold InConvexPosition
    rwa [imageEq]
  have afterPoly := (polygon_iff_convex (f b) x z v S count order (by
    intro i j k ij ik jk
    simpa [turn,height,z] using (regular single i j k ij ik jk).2)).mpr afterGeom
  have mem : f i∈S := mem_map_of_mem f im
  have before := survives_with_old order ab bc rise positive single (fresh _ hi) (below _ hi) mem afterPoly
  refine ⟨S,map_subset_map.mpr (subset_univ T),⟨i,hi,mem⟩,count,?_,afterGeom⟩
  exact (polygon_iff_convex (f b) x y v S count order
    (fun i j k ij ik jk => (regular single i j k ij ik jk).1)).mp before

#print axioms stationary_checked
#print axioms omits_straddling_secant
#print axioms matches_stationary_of_type
#print axioms after_signs
#print axioms survives_of_sides
end E107ManyWedgeWall
