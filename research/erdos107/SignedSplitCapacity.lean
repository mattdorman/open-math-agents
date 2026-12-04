import Mathlib

/-! # Attained capacities for recursively separated planar drawings

At a cut all left labels precede all right labels. The two mixed signs
specify the turns of left-left-right and left-right-right triples.
Concatenating the appropriate extremal chains gives actual witnesses of
the recursively computed cup, cap and polygon sizes.
-/
namespace E107SignedSplit
open Finset
open scoped Classical

inductive Tree where
  | leaf
  | cut (s t : Bool) (L R : Tree)
  deriving DecidableEq, Repr

structure Caps where
  up : ℕ
  down : ℕ
  poly : ℕ
  deriving DecidableEq, Repr

def Caps.chain (c : Caps) (b : Bool) := if b then c.up else c.down

def combine (s t : Bool) (l r : Caps) : Caps :=
  ⟨max (max l.up r.up) ((if s then l.up else 1) + (if t then r.up else 1)),
   max (max l.down r.down) ((if s then 1 else l.down) + (if t then 1 else r.down)),
   max (max l.poly r.poly) (l.chain s + r.chain t)⟩

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .cut _ _ L R => L.size + R.size

def Tree.capacities : Tree → Caps
  | .leaf => ⟨1,1,1⟩
  | .cut s t L R => combine s t L.capacities R.capacities

def Tree.span (T : Tree) (start : ℕ) : Finset ℕ := Ico start (start+T.size)

abbrev Color := ℕ → ℕ → ℕ → Bool

/-- True records a positive turn in increasing label order. -/
def Mixed (C : Color) (A B : Finset ℕ) (s t : Bool) : Prop :=
  (∀ i∈A,∀ j∈A,∀ k∈B,i<j → C i j k=s) ∧
  (∀ i∈A,∀ j∈B,∀ k∈B,j<k → C i j k=t)

def Tree.Consistent (C : Color) : Tree → ℕ → Prop
  | .leaf, _ => True
  | .cut s t L R, start =>
    Mixed C (L.span start) (R.span (start+L.size)) s t ∧
      L.Consistent C start ∧ R.Consistent C (start+L.size)

/-- Every increasing triple of the subset has the specified turn. -/
def Chain (C : Color) (b : Bool) (S : Finset ℕ) : Prop :=
  ∀ i∈S,∀ j∈S,∀ k∈S,i<j → j<k → C i j k=b

/-- The ordered four-point polygon test in the registered upper-bound reduction. -/
def Polygon (C : Color) (S : Finset ℕ) : Prop :=
  ∀ i∈S,∀ j∈S,∀ k∈S,∀ l∈S,i<j → j<k → k<l →
    C i j k=C i j l ∧ C i k l=C j k l

def area {F : Type*} [CommRing F] (a b c : F×F) : F :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def turnColor {F : Type*} [CommRing F] [LinearOrder F] (p : ℕ→F×F) : Color :=
  fun i j k => decide (0<area (p i) (p j) (p k))

def Realizes {F : Type*} [CommRing F] [LinearOrder F] (p : ℕ→F×F) (T : Tree) (start : ℕ) : Prop :=
  T.Consistent (turnColor p) start ∧
    (∀i∈T.span start,∀ j∈T.span start,i<j → (p i).1 < (p j).1) ∧
      ∀i∈T.span start,∀ j∈T.span start,∀ k∈T.span start,i<j → j<k → area (p i) (p j) (p k)≠0


theorem Tree.size_pos (T : Tree) : 0<T.size := by
  induction T with
  | leaf => decide
  | cut s t L R il ir => simp only [Tree.size];omega

theorem Tree.capacities_pos (T : Tree) :
    0<T.capacities.up ∧ 0<T.capacities.down ∧ 0<T.capacities.poly := by
  induction T with
  | leaf => decide
  | cut s t L R hl hr =>
    rcases hl with ⟨a,b,c⟩
    simp only [Tree.capacities,combine]
    omega

theorem Tree.chains_le_poly (T : Tree) :
    T.capacities.up ≤ T.capacities.poly ∧ T.capacities.down ≤ T.capacities.poly := by
  induction T with
  | leaf => decide
  | cut s t L R hl hr =>
    have lp := L.capacities_pos
    have rp := R.capacities_pos
    rcases hl with ⟨lu,ld⟩
    rcases hr with ⟨ru,rd⟩
    cases s <;> cases t <;> simp only [Tree.capacities,combine,Caps.chain,Bool.false_eq_true, if_false,if_true]
    all_goals omega

theorem Tree.span_nonempty (T : Tree) (z : ℕ) : (T.span z).Nonempty :=
  ⟨z,mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right T.size_pos⟩⟩

theorem Tree.span_cut (s t : Bool) (L R : Tree) (z : ℕ) :
    (Tree.cut s t L R).span z = L.span z ∪ R.span (z+L.size) := by
  ext i
  simp only [Tree.span,Tree.size,mem_Ico,mem_union]
  omega

private def HasSize (P : Finset ℕ → Prop) (M : Finset ℕ) (n : ℕ) : Prop :=
  ∃ S⊆M,S.card=n ∧ P S

private theorem mono_size {P A B n} (h : HasSize P A n) (ab : A⊆B) : HasSize P B n := by
  obtain ⟨S,sub,sz,good⟩ := h
  exact ⟨S,sub.trans ab,sz,good⟩

private theorem larger {P M i j} (hi : HasSize P M i) (hj : HasSize P M j) : HasSize P M (max i j) := by
  rcases le_total i j with h|h
  · simpa only [max_eq_right h] using hj
  · simpa only [max_eq_left h] using hi

private theorem chain_poly {C b S} (h : Chain C b S) : Polygon C S := by
  intro i hi j hj k hk l hl ij jk kl
  simp only [h i hi j hj k hk ij jk,h i hi j hj l hl ij (jk.trans kl),
    h i hi k hk l hl (ij.trans jk) kl,h j hj k hk l hl jk kl,and_self]

private theorem singleton_chain (C : Color) (b : Bool) (i : ℕ) : Chain C b {i} := by
  intro x hx y hy z hz xy
  have xe := mem_singleton.mp hx
  have ye := mem_singleton.mp hy
  omega

private theorem sub_mixed {C A B L R s t} (h : Mixed C L R s t) (asub : A⊆L) (bsub : B⊆R) :
    Mixed C A B s t :=
  ⟨fun i hi j hj k hk => h.1 i (asub hi) j (asub hj) k (bsub hk),
   fun i hi j hj k hk => h.2 i (asub hi) j (bsub hj) k (bsub hk)⟩

private theorem chain_join {C A B b} (ord : ∀i∈A,∀j∈B,i<j) (mixed : Mixed C A B b b)
    (left : Chain C b A) (right : Chain C b B) : Chain C b (A∪B) := by
  intro i hi j hj k hk ij jk
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj <;> rcases mem_union.mp hk with hk|hk
  all_goals first | exact left _ hi _ hj _ hk ij jk | exact right _ hi _ hj _ hk ij jk |
    exact mixed.1 _ hi _ hj _ hk ij | exact mixed.2 _ hi _ hj _ hk jk |
    exact ((ord _ hj _ hi).not_gt ij).elim | exact ((ord _ hk _ hj).not_gt jk).elim

private theorem poly_join {C A B s t} (ord : ∀i∈A,∀j∈B,i<j) (mixed : Mixed C A B s t)
    (left : Chain C s A) (right : Chain C t B) : Polygon C (A∪B) := by
  intro i hi j hj k hk l hl ij jk kl
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj <;>
    rcases mem_union.mp hk with hk|hk <;> rcases mem_union.mp hl with hl|hl
  all_goals first | exact chain_poly left _ hi _ hj _ hk _ hl ij jk kl |
    exact chain_poly right _ hi _ hj _ hk _ hl ij jk kl |
    exact ((ord _ hj _ hi).not_gt ij).elim | exact ((ord _ hk _ hj).not_gt jk).elim |
    exact ((ord _ hl _ hk).not_gt kl).elim | skip
  all_goals constructor
  all_goals first
    | exact (left _ hi _ hj _ hk ij jk).trans (mixed.1 _ hi _ hj _ hl ij).symm
    | exact (mixed.1 _ hi _ hj _ hk ij).trans (mixed.1 _ hi _ hj _ hl ij).symm
    | exact (mixed.1 _ hi _ hk _ hl (ij.trans jk)).trans (mixed.1 _ hj _ hk _ hl jk).symm
    | exact (mixed.2 _ hi _ hk _ hl kl).trans (mixed.2 _ hj _ hk _ hl kl).symm
    | exact (mixed.2 _ hi _ hj _ hk jk).trans (mixed.2 _ hi _ hj _ hl (jk.trans kl)).symm
    | exact (mixed.2 _ hi _ hk _ hl kl).trans (right _ hj _ hk _ hl jk kl).symm

private theorem union_card {A B : Finset ℕ} (ord : ∀i∈A,∀j∈B,i<j) :
    (A∪B).card=A.card+B.card :=
  card_union_of_disjoint (disjoint_left.mpr (fun i ha hb => (ord i ha i hb).false))

private theorem small_choice {C A d} (b s : Bool) (w : HasSize (Chain C b) A d) (ne : A.Nonempty) :
    ∃ X⊆A,X.card=(if s=b then d else 1) ∧ Chain C b X ∧ (s≠b → X.card≤1) := by
  by_cases same : s=b
  · obtain ⟨X,sub,sz,chain⟩ := w
    exact ⟨X,sub,by rw [if_pos same];exact sz,chain,fun bad => (bad same).elim⟩
  · obtain ⟨i,hi⟩ := ne
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp [same],singleton_chain C b i,by simp⟩

private theorem mixed_chain_size {C L R s t l r} (b : Bool)
    (ord : ∀i∈L,∀j∈R,i<j) (mixed : Mixed C L R s t) (ln : L.Nonempty) (rn : R.Nonempty)
    (left : HasSize (Chain C b) L l) (right : HasSize (Chain C b) R r) :
    HasSize (Chain C b) (L∪R) ((if s=b then l else 1)+(if t=b then r else 1)) := by
  obtain ⟨A,al,asize,achain,smallA⟩ := small_choice b s left ln
  obtain ⟨B,br,bsize,bchain,smallB⟩ := small_choice b t right rn
  have sep i hi j hj := ord i (al hi) j (br hj)
  refine ⟨A∪B,union_subset_union al br,by rw [union_card sep,asize,bsize],chain_join sep ?_ achain bchain⟩
  constructor
  · intro i hi j hj k hk ij
    by_cases h : s=b
    · exact (mixed.1 i (al hi) j (al hj) k (br hk) ij).trans h
    · exact (ij.ne ((card_le_one.mp (smallA h)) i hi j hj)).elim
  · intro i hi j hj k hk jk
    by_cases h : t=b
    · exact (mixed.2 i (al hi) j (br hj) k (br hk) jk).trans h
    · exact (jk.ne ((card_le_one.mp (smallB h)) j hj k hk)).elim

/-- The three sizes are attained on actual ordered subsets. -/
theorem Tree.attains {C : Color} (T : Tree) (z : ℕ) (ok : T.Consistent C z) :
    (∀ b, ∃ A⊆T.span z,A.card=T.capacities.chain b ∧ Chain C b A) ∧
    ∃ P⊆T.span z,P.card=T.capacities.poly ∧ Polygon C P := by
  induction T generalizing z with
  | leaf =>
    have inside : ( {z} : Finset ℕ) ⊆ Tree.leaf.span z :=
      singleton_subset_iff.mpr (mem_Ico.mpr ⟨le_rfl,by simp [Tree.size]⟩)
    constructor
    · intro b
      exact ⟨{z},inside,by cases b <;> rfl,singleton_chain C b z⟩
    · exact ⟨{z},inside,rfl,chain_poly (singleton_chain C true z)⟩
  | cut s t L R ihl ihr =>
    obtain ⟨mixed,ol,orr⟩ := ok
    obtain ⟨lc,lp⟩ := ihl z ol
    obtain ⟨rc,rp⟩ := ihr _ orr
    rw [Tree.span_cut]
    have ord (i) (hi : i∈L.span z) (j) (hj : j∈R.span (z+L.size)) : i<j :=
      (mem_Ico.mp hi).2.trans_le (mem_Ico.mp hj).1
    constructor
    · intro b
      have both := mixed_chain_size b ord mixed (L.span_nonempty _) (R.span_nonempty _) (lc b) (rc b)
      have maxed := larger (larger (mono_size (lc b) subset_union_left) (mono_size (rc b) subset_union_right)) both
      cases b <;> cases s <;> cases t <;> exact maxed
    · obtain ⟨A,al,sa,ca⟩ := lc s
      obtain ⟨B,br,sb,cb⟩ := rc t
      have sep i hi j hj := ord i (al hi) j (br hj)
      have both : HasSize (Polygon C) ((L.span z)∪R.span (z+L.size)) (L.capacities.chain s+R.capacities.chain t) :=
        ⟨A∪B,union_subset_union al br,by rw [union_card sep,sa,sb],poly_join sep (sub_mixed mixed al br) ca cb⟩
      exact larger (larger (mono_size lp subset_union_left) (mono_size rp subset_union_right)) both

theorem Tree.poly_le_six_of_no_seven {C : Color} (T : Tree) (z : ℕ) (ok : T.Consistent C z)
    (avoid : ¬∃ S⊆T.span z,S.card=7 ∧ Polygon C S) : T.capacities.poly≤6 := by
  by_contra! large
  obtain ⟨P,sub,size,poly⟩ := (T.attains z ok).2
  obtain ⟨S,sp,sz⟩ := P.exists_subset_card_eq (show 7≤P.card by omega)
  exact avoid ⟨S,sp.trans sub,sz,
    fun i hi j hj k hk l hl => poly i (sp hi) j (sp hj) k (sp hk) l (sp hl)⟩


/-- Product of the four ordered three-point determinants. It vanishes with
a repeated point and is invariant under permutation of its four points. -/
def four {F : Type*} [CommRing F] (a b c d : F×F) : F :=
  area a b c * area a b d * area a c d * area b c d

/-- The ordinary four-point test, taken over all vertices without an order. -/
def GeometricPolygon {F : Type*} [CommRing F] [LinearOrder F] (S : Finset (F×F)) : Prop :=
  ∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S,0≤four a b c d

private theorem swap12 {F : Type*} [CommRing F] (a b c d : F×F) : four b a c d=four a b c d := by
  unfold four
  rw [show area b a c= -area a b c by unfold area;ring,show area b a d= -area a b d by unfold area;ring]
  ring

private theorem swap23 {F : Type*} [CommRing F] (a b c d : F×F) : four a c b d=four a b c d := by
  unfold four
  rw [show area a c b= -area a b c by unfold area;ring,show area c b d= -area b c d by unfold area;ring]
  ring

private theorem swap34 {F : Type*} [CommRing F] (a b c d : F×F) : four a b d c=four a b c d := by
  unfold four
  rw [show area a d c= -area a c d by unfold area;ring,show area b d c= -area b c d by unfold area;ring]
  ring

-- Sort four labels by adjacent transpositions (as in EdgeChainChart).
private theorem sort_quad {F ι : Type*} [CommRing F] [LinearOrder F] [LinearOrder ι] (p : ι→F×F)
    (good : ∀i j k l,i≤j → j≤k → k≤l → 0≤four (p i) (p j) (p k) (p l))
    (i j k l : ι) : 0≤four (p i) (p j) (p k) (p l) := by
  have insert_last (u v w t : ι) (uv : u≤v) (vw : v≤w) : 0≤four (p u) (p v) (p w) (p t) := by
    rcases le_total w t with wt|tw
    · exact good u v w t uv vw wt
    rcases le_total v t with vt|tv
    · simpa only [swap12,swap23,swap34] using good u v t w uv vt tw
    rcases le_total u t with ut|tu
    · simpa only [swap12,swap23,swap34] using good u t v w ut tv vw
    · simpa only [swap12,swap23,swap34] using good t u v w tu uv vw
  wlog ij : i≤j generalizing i j
  · simpa only [swap12,swap23,swap34] using this j i (le_of_not_ge ij)
  rcases le_total j k with jk|kj
  · exact insert_last i j k l ij jk
  rcases le_total i k with ik|ki
  · simpa only [swap12,swap23,swap34] using insert_last i k j l ik kj
  · simpa only [swap12,swap23,swap34] using insert_last k i j l ki ij

private theorem pair_agrees {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x y : F}
    (same : decide (0<x)=decide (0<y)) : 0≤x*y := by
  by_cases pos : 0<x
  · have pos' : 0<y := by simpa [pos] using same
    exact (mul_pos pos pos').le
  · have neg' : y≤0 := by simpa [pos,not_lt] using same
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt pos) neg'

/-- Convert an attained combinatorial polygon to the geometric test on its
actual image. This direction even tolerates repeated indices. -/
theorem image_polygon {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : ℕ→F×F) {S : Finset ℕ} (good : Polygon (turnColor p) S) :
    GeometricPolygon (S.image p) := by
  intro a ha b hb c hc d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
  apply sort_quad (fun t : S => p t) _ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩
  intro u v w t uv vw wt
  rcases uv.eq_or_lt with rfl|uv
  · simp [four,area]
  rcases vw.eq_or_lt with rfl|vw
  · simp [four,area,mul_comm]
  rcases wt.eq_or_lt with rfl|wt
  · simp [four,area,mul_comm]
  obtain ⟨one,two⟩ := good _ u.property _ v.property _ w.property _ t.property uv vw wt
  simpa only [four,mul_assoc] using mul_nonneg (pair_agrees one) (pair_agrees two)

private theorem card_image_on_span {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ→F×F} {T : Tree} {z : ℕ} (ok : Realizes p T z) {S : Finset ℕ} (sub : S⊆T.span z) :
    (S.image p).card=S.card := by
  apply card_image_of_injOn
  intro i hi j hj eq
  have xeq : (p i).1=(p j).1 := congrArg Prod.fst eq
  rcases lt_trichotomy i j with ij|e|ji
  · exact ((ok.2.1 _ (sub hi) _ (sub hj) ij).ne xeq).elim
  · exact e
  · exact ((ok.2.1 _ (sub hj) _ (sub hi) ji).ne xeq.symm).elim

/-- Both physical chain capacities are attained with strict turns in the
drawing's x-order. General position rules out zero on the negative branch. -/
theorem Tree.attains_chain {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ→F×F} (T : Tree) (z : ℕ) (ok : Realizes p T z) (b : Bool) :
    ∃ S⊆T.span z,(S.image p).card=T.capacities.chain b ∧
      ∀ i∈S,∀ j∈S,∀ k∈S,i<j → j<k →
        if b then 0<area (p i) (p j) (p k) else area (p i) (p j) (p k)<0 := by
  obtain ⟨S,sub,size,chain⟩ := (T.attains z ok.1).1 b
  refine ⟨S,sub,(card_image_on_span ok sub).trans size,?_⟩
  intro i hi j hj k hk ij jk
  have color := chain i hi j hj k hk ij jk
  cases b with
  | true => exact of_decide_eq_true color
  | false =>
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false color))
      (ok.2.2 i (sub hi) j (sub hj) k (sub hk) ij jk)

/-- The physical polygon of the computed size, over the rationals or reals. -/
theorem Tree.attains_polygon {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ→F×F} (T : Tree) (z : ℕ) (ok : Realizes p T z) :
    ∃ H⊆(T.span z).image p,H.card=T.capacities.poly ∧ GeometricPolygon H := by
  obtain ⟨P,sub,size,poly⟩ := (T.attains z ok.1).2
  exact ⟨P.image p,image_subset_image sub,(card_image_on_span ok sub).trans size,image_polygon p poly⟩

theorem Tree.poly_le_six_of_drawing {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : ℕ→F×F} (T : Tree) (z : ℕ) (ok : Realizes p T z)
    (avoid : ¬∃H⊆(T.span z).image p,H.card=7 ∧ GeometricPolygon H) : T.capacities.poly≤6 := by
  apply T.poly_le_six_of_no_seven z ok.1
  rintro ⟨S,sub,size,poly⟩
  exact avoid ⟨S.image p,image_subset_image sub,(card_image_on_span ok sub).trans size,image_polygon p poly⟩

/-- The recurrence's two child maxima and selected mixed sum all obey the
parent's polygon budget. -/
theorem cut_budgets {s t : Bool} {L R : Tree} {h : ℕ} (bound : (Tree.cut s t L R).capacities.poly ≤ h) :
    L.capacities.poly≤h ∧ R.capacities.poly≤h ∧ L.capacities.chain s+R.capacities.chain t≤h := by
  change max (max _ _) _ ≤ _ at bound
  obtain ⟨lr,mix⟩ := max_le_iff.mp bound
  exact ⟨(max_le_iff.mp lr).1,(max_le_iff.mp lr).2,mix⟩

#print axioms Tree.attains
#print axioms Tree.attains_chain
#print axioms Tree.attains_polygon
#print axioms Tree.poly_le_six_of_drawing
#print axioms cut_budgets
#print axioms Tree.poly_le_six_of_no_seven
end E107SignedSplit
