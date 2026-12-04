import FixedSwapGate
import StationaryChainSemantics

/-! # Ordered seed data and arbitrary real completions

A Boolean obstruction to the stationary chain model applies to any thirteen
distinct points on the other side of the anchor line. The seed realization
may vary while retaining its ordered triple signs and the projection order.
The added points are sorted in the proof. Ties in the normal coordinate are
broken by the tangential coordinate before a strictly order-preserving shear.
-/

namespace E107FixedSwapStationary
open Finset E107MutationSaturation E107StationaryChains
open E107FixedSwapGate (point intTurn)

def seedOrder : Fin 19 → Fin 19 := ![0,1,18,17,16,15,14,13,12,11,10,9,8,6,7,5,4,3,2]

def reference : Word 19 := fun i j k => decide (0 < intTurn (seedOrder i) (seedOrder j) (seedOrder k))

/-- For zero-based labels the suffix is 13 through 31 and the two anchors
are 13 and 14. The thirteen prefix labels are across the oriented anchor line. -/
def SeedCondition (base : Word 19) (w : Word 32) : Prop :=
  (∀ i j k : Fin 19, i < j → j < k →
    w (Fin.natAdd 13 i) (Fin.natAdd 13 j) (Fin.natAdd 13 k) = base i j k) ∧
  ∀ i : Fin 13, w (i.castAdd 19) (Fin.natAdd 13 (0 : Fin 19)) (Fin.natAdd 13 (1 : Fin 19)) = false

def NoModel (base : Word 19) : Prop :=
  ∀ w : Word 32, SeedCondition base w → Packet w → ¬Nonempty (ChainModel w)

private def dx (a c : Point) := c.1-a.1
private def dy (a c : Point) := c.2-a.2

/-- The two coordinates are the normal projection and the negative tangential
projection. The determinant is the squared anchor distance. -/
def normalChart (a c : Point) : Point →ₗ[ℝ] Point where
  toFun z := (-dy a c*z.1+dx a c*z.2,-dx a c*z.1-dy a c*z.2)
  map_add' p q := Prod.ext (by dsimp; ring) (by dsimp; ring)
  map_smul' s p := Prod.ext (by dsimp; ring) (by dsimp; ring)

def key (a c z : Point) : Lex (ℝ × ℝ) :=
  let t := normalChart a c z
  toLex (t.1,-t.2)

def NormalOrder (p : Fin 19 → Point) : Prop := StrictMono (fun i => key (p 0) (p 1) (p i))

private theorem norm_pos {a c : Point} (ac : a ≠ c) : 0 < (dx a c)^2+(dy a c)^2 := by
  by_cases zero : dx a c = 0
  · have ne : dy a c ≠ 0 := fun h => ac (Prod.ext (by dsimp [dx] at zero;linarith) (by dsimp [dy] at h;linarith))
    simpa only [zero,zero_pow (by decide : 2≠0),zero_add] using sq_pos_of_ne_zero ne
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero zero) (sq_nonneg _)

private theorem norm_turn (a c x y z : Point) :
    orient (normalChart a c x) (normalChart a c y) (normalChart a c z) =
      ((dx a c)^2+(dy a c)^2)*orient x y z := by
  dsimp [normalChart,orient]
  ring

private theorem key_injective {a c : Point} (ac : a≠c) : Function.Injective (key a c) := by
  intro p q eq
  have x := congrArg (fun v : Lex (ℝ × ℝ) => (ofLex v).1) eq
  have y := congrArg (fun v : Lex (ℝ × ℝ) => (ofLex v).2) eq
  change -dy a c*p.1+dx a c*p.2 = -dy a c*q.1+dx a c*q.2 at x
  change -(-dx a c*p.1-dy a c*p.2) = -(-dx a c*q.1-dy a c*q.2) at y
  have pos := norm_pos ac
  apply Prod.ext
  · have eqx : ((dx a c)^2+(dy a c)^2)*(p.1-q.1)=0 := by linear_combination -dy a c*x + dx a c*y
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqx).resolve_left pos.ne')
  · have eqy : ((dx a c)^2+(dy a c)^2)*(p.2-q.2)=0 := by linear_combination dx a c*x + dy a c*y
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqy).resolve_left pos.ne')

private theorem normal_below {a c z : Point} (below : orient a c z < 0) :
    (normalChart a c z).1 < (normalChart a c a).1 := by
  have id : (normalChart a c z).1 - (normalChart a c a).1 = orient a c z := by
    change (-dy a c*z.1 + dx a c*z.2)-(-dy a c*a.1 + dx a c*a.2) = _
    unfold orient dx dy
    ring
  linarith

private theorem sorted_points (X : Finset Point) {a c : Point} (ac : a≠c) (size : X.card = 13) :
    ∃ f : Fin 13 → Point, (∀ i, f i ∈ X) ∧ StrictMono (key a c ∘ f) := by
  classical
  let T := X.image (key a c)
  have count : T.card=13 := (card_image_of_injective X (key_injective ac)).trans size
  let e := T.orderEmbOfFin count
  have members (i : Fin 13) : ∃ z ∈ X, key a c z=e i := mem_image.mp (T.orderEmbOfFin_mem count i)
  choose f mem values using members
  refine ⟨f,mem,?_⟩
  intro i j ij
  change key a c (f i) < key a c (f j)
  rw [values,values]
  exact e.strictMono ij

/-- Every three distinct points of the physical drawing make a nonzero turn. -/
def GeneralOn (S : Set Point) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
  a≠b → a≠c → b≠c → orient a b c ≠ 0

private theorem original_independent (L : Point →ₗ[ℝ] Point) {f : Fin 7 → Point}
    (h : ConvexIndependent ℝ (L ∘ f)) : ConvexIndependent ℝ f := by
  intro S j inside
  apply h S j
  have eq : (⇑L ∘ f) '' S = L '' (f '' S) := by rw [Set.image_image];rfl
  rw [eq,←L.image_convexHull]
  exact Set.mem_image_of_mem _ inside

/-- The prefix is an arbitrary finset, with no sorting or labeling assumed.
Only the seed's ordered sign word and its orientation-relative normal order
are fixed. The finite Boolean refutation is an explicit premise. -/
theorem completion_of_refutation {base : Word 19} (refutation : NoModel base)
    (p : Fin 19 → Point) (X : Finset Point) (size : X.card=13)
    (ac : p 0 ≠ p 1) (ordered : NormalOrder p)
    (fixed : ∀ i j k, i < j → j < k → word p i j k = base i j k)
    (side : ∀ z ∈ X, orient (p 0) (p 1) z < 0)
    (gp : GeneralOn ((X : Set Point) ∪ Set.range p)) :
    ∃ H : Finset Point, H ⊆ X ∪ univ.image p ∧ H.card=7 ∧ ConvexIndependent ℝ ((↑) : H → Point) := by
  classical
  let a := p 0
  let c := p 1
  let L := normalChart a c
  let K := key a c
  have delta : 0 < (dx a c)^2+(dy a c)^2 := norm_pos ac
  obtain ⟨old,oldMem,oldOrder⟩ := sorted_points X ac size
  let q : Fin 32 → Point := fun i => Fin.addCases (m:=13) (n:=19) (motive:=fun _ => Point) old p i
  have ql (i : Fin 13) : q (i.castAdd 19)=old i := Fin.addCases_left ..
  have qr (i : Fin 19) : q (Fin.natAdd 13 i)=p i := Fin.addCases_right ..
  have inside (j : Fin 32) : q j ∈ (X : Set Point) ∪ Set.range p := by
    induction j using Fin.addCases (m:=13) (n:=19) with
    | left i => rw [ql]; exact Or.inl (oldMem i)
    | right i => rw [qr]; exact Or.inr ⟨i,rfl⟩
  have strictly : StrictMono (K ∘ q) := by
    intro i j
    induction i using Fin.addCases (m:=13) (n:=19) <;> induction j using Fin.addCases (m:=13) (n:=19)
    all_goals intro ij
    all_goals simp only [Function.comp_apply,ql,qr]
    case left.left i j => exact oldOrder ij
    case right.right i j => exact ordered ((Fin.natAdd_lt_natAdd_iff 13).mp ij)
    case right.left i j => exact False.elim (by simp [Fin.lt_def] at ij;omega)
    case left.right i j =>
      apply Prod.Lex.toLex_lt_toLex.mpr
      apply Or.inl
      have below : (L (old i)).1 < (L a).1 := normal_below (side _ (oldMem i))
      by_cases zero : j=0
      · subst j; exact below
      have oj := Prod.Lex.toLex_lt_toLex.mp (ordered (Fin.pos_iff_ne_zero.mpr zero))
      exact below.trans_le (oj.elim (fun e => e.le) (fun e => e.1.le))
  have inj : Function.Injective q := fun _ _ e => strictly.injective (congrArg K e)
  have regular (i j k : Fin 32) (ij : i < j) (jk : j < k) :
      orient (L (q i)) (L (q j)) (L (q k)) ≠ 0 := by
    rw [norm_turn]
    exact mul_ne_zero delta.ne' (gp _ (inside i) _ (inside j) _ (inside k)
      (inj.ne ij.ne) (inj.ne (ij.trans jk).ne) (inj.ne jk.ne))
  have hasSeed : SeedCondition base (word (L ∘ q)) := by
    constructor
    · intro i j k ij jk
      simp only [word,Function.comp_apply,qr]
      rw [norm_turn,←fixed i j k ij jk]
      simp only [word,mul_pos_iff_of_pos_left delta]
    · intro i
      simp only [word,Function.comp_apply,ql,qr]
      change decide (0 < orient (L (old i)) (L a) (L c))=false
      rw [norm_turn]
      have neg := side _ (oldMem i)
      have cy : orient (old i) a c = orient a c (old i) := by unfold orient; ring
      simp only [cy,mul_pos_iff_of_pos_left delta,decide_eq_false_iff_not]
      exact neg.not_gt
  obtain ⟨f,physical⟩ := of_no_model_lex (SeedCondition base) refutation (L ∘ q) (-1)
    (fun i j ij => by
      have h := Prod.Lex.toLex_lt_toLex.mp (strictly ij)
      simpa only [Function.comp_apply,neg_one_mul] using h) regular hasSeed
  have truePoly : ConvexIndependent ℝ (q ∘ f) := original_independent L physical
  let H := univ.image (q ∘ f)
  have hset : (H : Set Point) = Set.range (q ∘ f) := by simp [H,Function.comp_def]
  refine ⟨H,?_,by simp [H,card_image_of_injective _ truePoly.injective],?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rcases inside (f i) with mem|⟨j,eq⟩
    · exact mem_union_left _ mem
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  · have lifted : ConvexIndependent ℝ (fun u : ↥(H : Set Point) => u.val) := by
      rw [hset]
      exact truePoly.range
    exact lifted

def referencePoints : Fin 19 → Point := point ∘ seedOrder

private def realize (z : Fin 19 → ℤ × ℤ) (i : Fin 19) : Point := ((z i).1,(z i).2)

private def integerWord (z : Fin 19 → ℤ × ℤ) : Word 19 := fun i j k =>
  decide (0 < ((z j).1-(z i).1)*((z k).2-(z i).2) - ((z j).2-(z i).2)*((z k).1-(z i).1))

private def integerKey (z : Fin 19 → ℤ × ℤ) (i : Fin 19) : ℤ × ℤ :=
  let x := (z 1).1-(z 0).1
  let y := (z 1).2-(z 0).2
  (-y*(z i).1+x*(z i).2,x*(z i).1+y*(z i).2)

private def IntegerOrder (z : Fin 19 → ℤ × ℤ) : Prop := ∀ i : Fin 18,
    let p := integerKey z i.castSucc
    let q := integerKey z i.succ
    p.1 < q.1 ∨ (p.1=q.1 ∧ p.2 < q.2)
private instance (z : Fin 19 → ℤ × ℤ) : Decidable (IntegerOrder z) := by unfold IntegerOrder;infer_instance

private theorem integer_key (z : Fin 19 → ℤ × ℤ) (i : Fin 19) :
    key (realize z 0) (realize z 1) (realize z i) =
      toLex (((integerKey z i).1 : ℝ), ((integerKey z i).2 : ℝ)) := by
  let a := realize z 0
  let c := realize z 1
  change ((-dy a c*(realize z i).1 + dx a c*(realize z i).2,
      -(-dx a c*(realize z i).1 - dy a c*(realize z i).2)) : ℝ×ℝ) =
    (((integerKey z i).1 : ℝ),((integerKey z i).2 : ℝ))
  dsimp [integerKey,dx,dy,realize,a,c]
  push_cast
  exact Prod.ext rfl (by dsimp;ring)

private theorem order_of_integer (z : Fin 19 → ℤ × ℤ) (checked : IntegerOrder z) :
    NormalOrder (realize z) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change key (realize z 0) (realize z 1) (realize z i.castSucc) <
    key (realize z 0) (realize z 1) (realize z i.succ)
  rw [integer_key,integer_key]
  apply Prod.Lex.toLex_lt_toLex.mpr
  dsimp only [Prod.fst,Prod.snd]
  rcases checked i with h|⟨h,h'⟩
  · left;exact_mod_cast h
  · right;constructor <;> first | exact_mod_cast h | exact_mod_cast h'

private theorem word_of_integer (z : Fin 19 → ℤ × ℤ) (i j k : Fin 19) :
    word (realize z) i j k = integerWord z i j k := by
  let d := ((z j).1-(z i).1)*((z k).2-(z i).2) - ((z j).2-(z i).2)*((z k).1-(z i).1)
  change decide (0 < orient (realize z i) (realize z j) (realize z k)) = decide (0 < d)
  have transfer : 0 < orient (realize z i) (realize z j) (realize z k) ↔ 0 < d := by
    dsimp [orient,realize,d]
    norm_cast
  by_cases h : 0 < d
  · simp [h,transfer.mpr h]
  · simp [h,mt transfer.mp h]

theorem reference_order : NormalOrder referencePoints :=
  order_of_integer (fun i => E107FixedSwapGate.seed (seedOrder i)) (by decide +kernel)

theorem reference_turn (i j k : Fin 19) : word referencePoints i j k = reference i j k :=
  word_of_integer (fun i => E107FixedSwapGate.seed (seedOrder i)) i j k

/-- The twin is moved one position to the right for the second interior
swap. All integer coordinates other than labels 7 and 8 agree with the
first seed. -/
def secondSeed (i : Fin 19) : ℤ × ℤ :=
  if i=7 then (10240,19537920) else if i=8 then (10241,19537919) else E107FixedSwapGate.seed i

def secondOrder : Fin 19 → Fin 19 := ![0,1,18,17,16,15,14,13,12,11,10,9,7,8,6,5,4,3,2]
def secondReference : Word 19 := integerWord (secondSeed ∘ secondOrder)
def secondPoints : Fin 19 → Point := realize (secondSeed ∘ secondOrder)

theorem second_reference_order : NormalOrder secondPoints :=
  order_of_integer (secondSeed ∘ secondOrder) (by decide +kernel)

theorem second_reference_turn (i j k : Fin 19) : word secondPoints i j k = secondReference i j k :=
  word_of_integer (secondSeed ∘ secondOrder) i j k

private theorem anchors_differ {p : Fin 19 → Point} (ord : NormalOrder p) : p 0 ≠ p 1 :=
  fun eq => (ord (show (0 : Fin 19) < 1 by decide)).ne (congrArg (key (p 0) (p 1)) eq)

theorem second_completion (refutation : NoModel secondReference) (X : Finset Point) (size : X.card=13)
    (side : ∀ z ∈ X, orient (point 0) (point 1) z < 0)
    (gp : GeneralOn ((X : Set Point) ∪ Set.range secondPoints)) :
    ∃ H : Finset Point, H ⊆ X ∪ univ.image secondPoints ∧ H.card=7 ∧ ConvexIndependent ℝ ((↑) : H → Point) :=
  completion_of_refutation refutation secondPoints X size (anchors_differ second_reference_order)
    second_reference_order (fun i j k _ _ => second_reference_turn i j k) side gp

/-- Specialization to the integer seed, with thirteen arbitrary real points.
No projection ordering or chain facts are assumed of those points. -/
theorem literal_completion (refutation : NoModel reference) (X : Finset Point) (size : X.card=13)
    (side : ∀ z ∈ X, orient (point 0) (point 1) z < 0)
    (gp : GeneralOn ((X : Set Point) ∪ Set.range referencePoints)) :
    ∃ H : Finset Point, H ⊆ X ∪ univ.image referencePoints ∧ H.card=7 ∧ ConvexIndependent ℝ ((↑) : H → Point) := by
  have ac : referencePoints 0 ≠ referencePoints 1 := by
    intro eq
    have diff := reference_order (show (0 : Fin 19) < 1 by decide)
    exact diff.ne (congrArg (key (referencePoints 0) (referencePoints 1)) eq)
  exact completion_of_refutation refutation referencePoints X size ac reference_order
    (fun i j k _ _ => reference_turn i j k) side gp

private def cross (u v : Point) : ℝ := u.1*v.2-u.2*v.1

private theorem linear_cross (L : Point →ₗ[ℝ] Point) (u v : Point) :
    cross (L u) (L v) = cross (L (1,0)) (L (0,1)) * cross u v := by
  have expand (z : Point) : L z = z.1 • L (1,0) + z.2 • L (0,1) := by
    rw [←L.map_smul,←L.map_smul,←L.map_add]
    congr 1
    ext <;> simp
  rw [expand u,expand v]
  dsimp [cross]
  ring

private theorem affine_turn (A : Point ≃ᵃ[ℝ] Point) (a b c : Point) :
    orient (A a) (A b) (A c) =
      cross (A.linear (1,0)) (A.linear (0,1)) * orient a b c := by
  let L := A.toAffineMap.linear
  have diff (x y : Point) : A x - A y = L (x-y) := (A.toAffineMap.linearMap_vsub x y).symm
  change cross (A b-A a) (A c-A a) = _ * cross (b-a) (c-a)
  rw [diff,diff,linear_cross]
  rfl

private theorem affine_independent {J : Type*} (A : Point ≃ᵃ[ℝ] Point) {v : J → Point}
    (old : ConvexIndependent ℝ v) : ConvexIndependent ℝ (A ∘ v) := by
  intro S j inside
  apply old S j
  have eq : (⇑A ∘ v) '' S = A.toAffineMap '' (v '' S) := by rw [Set.image_image];rfl
  rw [eq,←A.toAffineMap.image_convexHull] at inside
  obtain ⟨z,hz,e⟩ := inside
  exact A.injective e ▸ hz

/-- This form allows either orientation of an invertible affine copy.
Each physical added point must pull back strictly below the original
anchor line. General position is assumed in the physical drawing. -/
theorem affine_completion_of_order {base : Word 19} (refutation : NoModel base)
    (p : Fin 19 → Point) (ordered : NormalOrder p)
    (fixed : ∀ i j k, i < j → j < k → word p i j k = base i j k) (A : Point ≃ᵃ[ℝ] Point)
    (X : Finset Point) (size : X.card=13)
    (side : ∀ z ∈ X, orient (p 0) (p 1) (A.symm z) < 0)
    (gp : GeneralOn ((X : Set Point) ∪ Set.range (A ∘ p))) :
    ∃ H : Finset Point, H ⊆ X ∪ univ.image (A ∘ p) ∧ H.card=7 ∧
      ConvexIndependent ℝ ((↑) : H → Point) := by
  classical
  let inv := A.symm.toEquiv.toEmbedding
  let X' := X.map inv
  have imageMember {z : Point} (hz : z ∈ (X' : Set Point) ∪ Set.range p) :
      A z ∈ (X : Set Point) ∪ Set.range (A ∘ p) := by
    rcases hz with h|⟨j,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      apply Or.inl
      change A (A.symm x) ∈ X
      rwa [A.apply_symm_apply]
    · exact Or.inr ⟨j,rfl⟩
  have sourceGP : GeneralOn ((X' : Set Point) ∪ Set.range p) := by
    intro a ha b hb c hc ab ac bc zero
    have nonzero := gp _ (imageMember ha) _ (imageMember hb) _ (imageMember hc)
      (A.injective.ne ab) (A.injective.ne ac) (A.injective.ne bc)
    apply nonzero
    rw [affine_turn,zero,mul_zero]
  obtain ⟨K,sub,seven,old⟩ := completion_of_refutation refutation p X' (by simpa [X'] using size) (anchors_differ ordered) ordered fixed
    (fun z hz => by obtain ⟨w,hw,rfl⟩ := mem_map.mp hz;exact side w hw) sourceGP
  let H := K.map A.toEquiv.toEmbedding
  have hset : (H : Set Point) = Set.range (fun v : K => A v.val) := by
    ext z
    constructor
    · intro h
      obtain ⟨v,hv,e⟩ := mem_map.mp h
      exact ⟨⟨v,hv⟩,e⟩
    · rintro ⟨v,rfl⟩
      exact mem_map_of_mem _ v.property
  refine ⟨H,?_,by simpa only [H,card_map] using seven,?_⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    rcases mem_union.mp (sub hv) with left|right
    · exact mem_union_left _ (by
        obtain ⟨x,hx,e⟩ := mem_map.mp left
        rw [←e]
        simpa [inv] using hx)
    · obtain ⟨j,_,e⟩ := mem_image.mp right
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,congrArg A e⟩)
  · have transformed : ConvexIndependent ℝ (fun v : K => A v.val) := affine_independent A old
    have lifted : ConvexIndependent ℝ (fun v : ↥(H : Set Point) => v.val) := by
      rw [hset]
      exact transformed.range
    exact lifted

theorem affine_completion (refutation : NoModel reference) (A : Point ≃ᵃ[ℝ] Point)
    (X : Finset Point) (size : X.card=13)
    (side : ∀ z ∈ X, orient (point 0) (point 1) (A.symm z) < 0)
    (gp : GeneralOn ((X : Set Point) ∪ Set.range (A ∘ referencePoints))) :
    ∃ H : Finset Point, H ⊆ X ∪ univ.image (A ∘ referencePoints) ∧ H.card=7 ∧
      ConvexIndependent ℝ ((↑) : H → Point) :=
  affine_completion_of_order refutation referencePoints reference_order
    (fun i j k _ _ => reference_turn i j k) A X size side gp

theorem second_affine_completion (refutation : NoModel secondReference) (A : Point ≃ᵃ[ℝ] Point)
    (X : Finset Point) (size : X.card=13)
    (side : ∀ z ∈ X, orient (point 0) (point 1) (A.symm z) < 0)
    (gp : GeneralOn ((X : Set Point) ∪ Set.range (A ∘ secondPoints))) :
    ∃ H : Finset Point, H ⊆ X ∪ univ.image (A ∘ secondPoints) ∧ H.card=7 ∧
      ConvexIndependent ℝ ((↑) : H → Point) :=
  affine_completion_of_order refutation secondPoints second_reference_order
    (fun i j k _ _ => second_reference_turn i j k) A X size side gp

#print axioms completion_of_refutation
#print axioms reference_order
#print axioms second_reference_order
#print axioms second_reference_turn
#print axioms second_completion
#print axioms second_affine_completion
#print axioms reference_turn
#print axioms literal_completion
#print axioms affine_completion
end E107FixedSwapStationary
