import FormalConjectures.Arxiv.«0805.3777».TensorRank

/-! # General pure rectangular spanning from cyclic roots, Cauchy systems and scalar first-axis extension. -/

/- Perfect complex tensor ranks from addition of middle-axis widths. -/

namespace FriedlandPeriodCore

namespace CriticalAugmented

/-- Coordinates for ordinary rank-one tensors and the pairs that define full coordinate fibers. -/
structure Factors (A B C R U V W K : Type) where
  x : R → A → K
  y : R → B → K
  z : R → C → K
  ay : U → B → K
  az : U → C → K
  bx : V → A → K
  bz : V → C → K
  cx : W → A → K
  cy : W → B → K

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ, Detect F

end CriticalAugmented

namespace CriticalAugmented

variable {A B C R U V W K L : Type}

def Factors.map (F : Factors A B C R U V W K) (p : K → L) : Factors A B C R U V W L :=
  ⟨fun t i => p (F.x t i), fun t j => p (F.y t j), fun t k => p (F.z t k),
   fun t j => p (F.ay t j), fun t k => p (F.az t k), fun t i => p (F.bx t i),
   fun t k => p (F.bz t k), fun t i => p (F.cx t i), fun t j => p (F.cy t j)⟩

abbrev Row (A B C R U V W : Type) := ((R ⊕ U) × A) ⊕ (((R ⊕ V) × B) ⊕ ((R ⊕ W) × C))

/-- Each row tests a single coordinate direction in an ordinary tangent or extra fiber. -/
def rows [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Matrix (Row A B C R U V W) (A × B × C) K :=
  fun row d => row.elim
    (fun q => if d.1=q.2 then q.1.elim F.y F.ay d.2.1 * q.1.elim F.z F.az d.2.2 else 0)
    (Sum.elim (fun q => if d.2.1=q.2 then q.1.elim F.x F.bx d.1 * q.1.elim F.z F.bz d.2.2 else 0)
      (fun q => if d.2.2=q.2 then q.1.elim F.x F.cx d.1 * q.1.elim F.y F.cy d.2.1 else 0))

theorem rows_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (F : Factors A B C R U V W K) (p : K →+* L) : (rows F).map p = rows (F.map p) := by
  ext q d
  rcases q with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩ <;> simp [Matrix.map_apply,rows,Factors.map,apply_ite] <;> split <;> simp_all

theorem injective_rows_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (F : Factors A B C R U V W K) : Function.Injective (rows F).mulVec ↔ Detect F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (rows F).mulVec (pack H) (.inl (t,i)) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inl (t,i)) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (rows F).mulVec (pack H) (.inr (.inl (t,j))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inl (t,j))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (rows F).mulVec (pack H) (.inr (.inr (t,k))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inr (t,k))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c'
    have zero : (rows F).mulVec (pack H)=0 := by
      funext row
      rcases row with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
    have vanish := inject (zero.trans (Matrix.mulVec_zero (rows F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (rows F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (rows F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_rows_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((rows (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect (names.map p) := by
  rw [rows_map, injective_rows_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

end CriticalAugmented

namespace LastSliceBatch

open MvPolynomial

/-- A left inverse at one point gives a polynomial sufficient for injectivity at other points. -/
private lemma injectivity_polynomial {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p : V → ℂ) (hi : Function.Injective (M.map (eval p)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q≠0 ∧ ∀ u : V → ℂ, eval u Q≠0 → Function.Injective (M.map (eval u)).mulVec := by
  classical
  let A := M.map (eval p)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hL
  let P := B.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ)
  have spec (u : V → ℂ) : eval u (P*M).det = (B*M.map (eval u)).det := by
    have hP : P.map (eval u)=B := by ext; simp [P,Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hP]
  have one : eval p (P*M).det=1 := (spec p).trans ((congrArg Matrix.det left).trans Matrix.det_one)
  refine ⟨(P*M).det,fun h => zero_ne_one (by simpa only [h,map_zero] using one),?_⟩
  intro u hu
  have nz : (B*M.map (eval u)).det≠0 := (spec u) ▸ hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x y he
  apply hinj
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

/-- A finite family of injectivity conditions on a common parameter space holds simultaneously
when each is realized separately. Both matrix index types may depend on the family member. -/
lemma common_injective {G V : Type*} [Fintype G] {U W : G → Type*}
    [∀ g,Fintype (U g)] [∀ g,Fintype (W g)]
    (M : ∀ g,Matrix (U g) (W g) (MvPolynomial V ℂ))
    (h : ∀ g, ∃ u : V → ℂ, Function.Injective ((M g).map (eval u)).mulVec) :
    ∃ u : V → ℂ, ∀ g,Function.Injective ((M g).map (eval u)).mulVec := by
  classical
  choose u hu using h
  choose Q hn hgood using fun g => injectivity_polynomial (M g) (u g) (hu g)
  have hprod : (∏ g,Q g)≠0 := Finset.prod_ne_zero_iff.mpr fun g _ => hn g
  obtain ⟨z,hz⟩ : ∃ z : V → ℂ,eval z (∏ g,Q g)≠0 := by
    by_contra! he
    exact hprod (MvPolynomial.funext fun z => by rw [he z,map_zero])
  have hval : (∏ g, eval z (Q g))≠0 := by simpa only [map_prod] using hz
  exact ⟨z,fun g => hgood g z (Finset.prod_ne_zero_iff.mp hval g (Finset.mem_univ g))⟩

end LastSliceBatch

namespace CriticalAugmented

/-- Coordinates belonging to just one side of a first-axis splitting. -/
inductive SideCoord (a b c r β γ : ℕ) where
  | x (t : Fin r) (i : Fin a)
  | y (t : Fin r) (j : Fin b)
  | z (t : Fin r) (k : Fin c)
  | bx (t : Fin β) (i : Fin a)
  | bz (t : Fin β) (k : Fin c)
  | cx (t : Fin γ) (i : Fin a)
  | cy (t : Fin γ) (j : Fin b)

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

abbrev Scalars (a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ) :=
  SideCoord a₁ b c r₁ β₁ γ₁ ⊕ (SideCoord a₂ b c r₂ β₂ γ₂ ⊕ (Fin α × (Fin b ⊕ Fin c)))

local notation "Ω" => Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂

/-- The additional A-fibers on the first side share their second and third
factors with exactly the ordinary points on the second side, including their labels. -/
def leftNames : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) Ω :=
  ⟨fun t i => .inl (.x t i), fun t j => .inl (.y t j), fun t k => .inl (.z t k),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inr (.inl (.y t j))),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inr (.inl (.z t k))),
   fun t i => .inl (.bx t i), fun t k => .inl (.bz t k),
   fun t i => .inl (.cx t i), fun t j => .inl (.cy t j)⟩

def rightNames : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) Ω :=
  ⟨fun t i => .inr (.inl (.x t i)), fun t j => .inr (.inl (.y t j)), fun t k => .inr (.inl (.z t k)),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inl (.y t j)),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inl (.z t k)),
   fun t i => .inr (.inl (.bx t i)), fun t k => .inr (.inl (.bz t k)),
   fun t i => .inr (.inl (.cx t i)), fun t j => .inr (.inl (.cy t j))⟩

def SideCoord.read {a b c r α β γ : ℕ} {K : Type}
    (F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) K) :
    SideCoord a b c r β γ → K
  | .x t i => F.x t i
  | .y t j => F.y t j
  | .z t k => F.z t k
  | .bx t i => F.bx t i
  | .bz t k => F.bz t k
  | .cx t i => F.cx t i
  | .cy t j => F.cy t j

def extendLeft (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    Ω → ℂ
  | .inl q => SideCoord.read F q
  | .inr (.inl (.y t j)) => F.ay (Fin.natAdd α t) j
  | .inr (.inl (.z t k)) => F.az (Fin.natAdd α t) k
  | .inr (.inl _) => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₂ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₂ t) k

def extendRight (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    Ω → ℂ
  | .inr (.inl q) => SideCoord.read F q
  | .inl (.y t j) => F.ay (Fin.natAdd α t) j
  | .inl (.z t k) => F.az (Fin.natAdd α t) k
  | .inl _ => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₁ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₁ t) k

theorem left_realizes
    (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    leftNames.map (extendLeft (a₂:=a₂) (β₂:=β₂) (γ₂:=γ₂) (α:=α) F) = F := by
  cases F
  unfold Factors.map leftNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendLeft]

theorem right_realizes
    (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    rightNames.map (extendRight (a₁:=a₁) (β₁:=β₁) (γ₁:=γ₁) (α:=α) F) = F := by
  cases F
  unfold Factors.map rightNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendRight]

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  let I : Bool → Type := fun g => Bool.rec I₁ I₂ g
  let J : Bool → Type := fun g => Bool.rec J₁ J₂ g
  let fi (g : Bool) : Fintype (I g) := by cases g <;> dsimp only [I] <;> infer_instance
  let fj (g : Bool) : Fintype (J g) := by cases g <;> dsimp only [J] <;> infer_instance
  let M (g : Bool) : Matrix (I g) (J g) (MvPolynomial Z ℂ) := by cases g; exact M₁; exact M₂
  let good (g : Bool) (p : Z → ℂ) : Prop := by
    let _ := fj g
    exact Function.Injective ((M g).map (MvPolynomial.eval p)).mulVec
  have each (g : Bool) : ∃ p : Z → ℂ, good g p := by
    cases g
    · exact h₁
    · exact h₂
  obtain ⟨p,hp⟩ := @LastSliceBatch.common_injective Bool Z _ I J fi fj M each
  exact ⟨p,hp false,hp true⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : Ω → ℂ, Detect (leftNames.map p) ∧ Detect (rightNames.map p) := by
  let X : Ω → MvPolynomial Ω ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) Ω := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) Ω := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : Ω → ℂ, Function.Injective ((rows (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_rows_iff L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : Ω → ℂ, Function.Injective ((rows (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_rows_iff R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (rows (L.map X)) (rows (R.map X)) hL hR
  exact ⟨p,(eval_rows_iff L p).mp l,(eval_rows_iff R p).mp r⟩

end CriticalAugmented

namespace CriticalAugmented

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

local notation "Ω" => Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂

/-- Place each ordinary mark and each B- or C-fiber on its own summand of the first axis.
The A-fibers retain both first-axis summands. -/
def parentFactors (p : Ω → ℂ) :
    Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂)) (Fin α) (Fin (β₁+β₂)) (Fin (γ₁+γ₂)) ℂ :=
  ⟨Fin.append (fun t => Fin.append (fun i => p (.inl (.x t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.x t i))))),
   Fin.append (fun t j => p (.inl (.y t j))) (fun t j => p (.inr (.inl (.y t j)))),
   Fin.append (fun t k => p (.inl (.z t k))) (fun t k => p (.inr (.inl (.z t k)))),
   (fun t j => p (.inr (.inr (t,.inl j)))), (fun t k => p (.inr (.inr (t,.inr k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.bx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.bx t i))))),
   Fin.append (fun t k => p (.inl (.bz t k))) (fun t k => p (.inr (.inl (.bz t k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.cx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.cx t i))))),
   Fin.append (fun t j => p (.inl (.cy t j))) (fun t j => p (.inr (.inl (.cy t j))))⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent (p : Ω → ℂ) (left : Detect (leftNames.map p)) (right : Detect (rightNames.map p)) :
    Detect (parentFactors p) := by
  intro H ha hb hc hα hβ hγ
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

end CriticalTensor

namespace CriticalAugmented

/-- The primal augmented tangent expression with unrestricted coefficients in every tangent direction. -/
def Full {A B C R U V W K : Type} [Fintype R] [Fintype U] [Fintype V] [Fintype W] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ T : A → B → C → K,
    ∃ u : R → A → K, ∃ v : R → B → K, ∃ w : R → C → K,
    ∃ a : U → A → K, ∃ b : V → B → K, ∃ c : W → C → K, ∀ i j k,
      T i j k = (∑ t, (u t i*(F.y t j*F.z t k) + F.x t i*(v t j*F.z t k) +
        F.x t i*(F.y t j*w t k))) + (∑ t,a t i*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(b t j*F.bz t k)) + (∑ t,F.cx t i*(F.cy t j*c t k))

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

/-- Finite-dimensional duality identifies the six annihilation tests with
the actual primal spans of ordinary tangents and of all three kinds of extra fibers. -/
theorem detect_iff_full {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype U] [Fintype V] [Fintype W] [Field K]
    (F : Factors A B C R U V W K) : Detect F ↔ Full F := by
  classical
  rw [← injective_rows_iff,← transpose_onto_iff]
  let E := Row A B C R U V W
  let pack (u : R → A → K) (v : R → B → K) (w : R → C → K)
      (a : U → A → K) (b : V → B → K) (c : W → C → K) (q : E) :=
    q.elim (fun p => p.1.elim u a p.2) (Sum.elim (fun p => p.1.elim v b p.2) (fun p => p.1.elim w c p.2))
  have action (f : E → K) (i : A) (j : B) (k : C) :
      (rows F).transpose.mulVec f (i,j,k) =
      (∑ t, (f (.inl (.inl t,i))*(F.y t j*F.z t k) + F.x t i*(f (.inr (.inl (.inl t,j)))*F.z t k) +
        F.x t i*(F.y t j*f (.inr (.inr (.inl t,k)))))) +
        (∑ t,f (.inl (.inr t,i))*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(f (.inr (.inl (.inr t,j)))*F.bz t k)) +
        (∑ t,F.cx t i*(F.cy t j*f (.inr (.inr (.inr t,k))))) := by
    change (∑ q : Row A B C R U V W,rows F q (i,j,k)*f q)=_
    simp only [Row,Fintype.sum_sum_type,Fintype.sum_prod_type,rows,Sum.elim_inl,Sum.elim_inr,ite_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_add_distrib]
    simp only [mul_left_comm,mul_comm]
    abel
  constructor
  · intro onto T
    obtain ⟨f,hf⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
    exact ⟨fun t i => f (.inl (.inl t,i)),fun t j => f (.inr (.inl (.inl t,j))),
      fun t k => f (.inr (.inr (.inl t,k))),fun t i => f (.inl (.inr t,i)),
      fun t j => f (.inr (.inl (.inr t,j))),fun t k => f (.inr (.inr (.inr t,k))),
      fun i j k => (congrFun hf (i,j,k)).symm.trans (action f i j k)⟩
  · intro full T
    obtain ⟨u,v,w,a,b,c,eq⟩ := full fun i j k => T (i,j,k)
    refine ⟨pack u v w a b c,?_⟩
    funext ⟨i,j,k⟩
    exact (action _ i j k).trans (eq i j k).symm

theorem zero_iff_spans {a b c r : ℕ} :
    Aug a b c r 0 0 0 ↔ CriticalTensor.Spans a b c r := by
  constructor
  · rintro ⟨F,detect⟩
    refine ⟨F.x,F.y,F.z,fun T => ?_⟩
    obtain ⟨u,v,w,_,_,_,eq⟩ := (detect_iff_full F).mp detect T
    exact ⟨u,v,w,fun i j k => by simpa using eq i j k⟩
  · rintro ⟨x,y,z,onto⟩
    let F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) ℂ :=
      ⟨x,y,z,0,0,0,0,0,0⟩
    refine ⟨F,(detect_iff_full F).mpr (fun T => ?_)⟩
    obtain ⟨u,v,w,eq⟩ := onto T
    exact ⟨u,v,w,0,0,0,fun i j k => by simpa [F] using eq i j k⟩

end CriticalAugmented

namespace CriticalAugmented

/-- Interchange the first and second axes, together with their partial tangent counts. -/
theorem swap_first_second {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug b a c r β α γ := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T j i k)
  refine ⟨v,u,w,m,l,n,fun j i k => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  abel

/-- Interchange the last two axes, together with their partial tangent counts. -/
theorem swap_last_two {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug a c b r α γ β := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T i k j)
  refine ⟨u,w,v,l,n,m,fun i k j => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm]
  abel

theorem split_second {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug a b₁ c r₁ α₁ (β+r₂) γ₁) (two : Aug a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug a b c₁ r₁ α₁ β₁ (γ+r₂)) (two : Aug a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented

namespace CriticalAugmented

/-- On a one-dimensional first factor, the ordinary points and the extra
row and column fibers cover the matrix outside one rectangle. One first-axis
fiber for each position of the remaining rectangle suffices. -/
theorem matrix_leaf {b c r α β γ : ℕ} (room : (b-r-γ)*(c-r-β)≤α) :
    Aug 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord t.val
      z := fun t => coord t.val
      ay := fun t => coord (r+γ+t.val/cols)
      az := fun t => coord (r+β+t.val%cols)
      bx := fun _ _ => 1
      bz := fun t => coord (r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0
  by_cases jr : j.val<r
  · exact (row j k).symm.trans (ordinaryRow ⟨j.val,jr⟩ k)
  by_cases jg : j.val<r+γ
  · let t : Fin γ := ⟨j.val-r,by omega⟩
    have index : r+t.val=j.val := by dsimp [t]; omega
    have h := extraRow t k
    change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (r+t.val) x*H i x k)=0 at h
    rwa [index,row] at h
  by_cases kr : k.val<r
  · exact (col j k).symm.trans (ordinaryCol ⟨k.val,kr⟩ j)
  by_cases kb : k.val<r+β
  · let t : Fin β := ⟨k.val-r,by omega⟩
    have index : r+t.val=k.val := by dsimp [t]; omega
    have h := extraCol t j
    change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (r+t.val) x*H i j x)=0 at h
    rwa [index,col] at h
  let y : Fin rows := ⟨j.val-(r+γ),by have := j.isLt; dsimp [rows]; omega⟩
  let z : Fin cols := ⟨k.val-(r+β),by have := k.isLt; dsimp [cols]; omega⟩
  let t : Fin α := ⟨(finProdFinEquiv (y,z)).val,(finProdFinEquiv (y,z)).isLt.trans_le room⟩
  have positive : 0<cols := Nat.zero_lt_of_lt z.isLt
  have ri : r+γ+t.val/cols=j.val := by
    change r+γ+(z.val+cols*y.val)/cols=j.val
    rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt z.isLt,Nat.zero_add]
    dsimp [y]
    omega
  have ci : r+β+t.val%cols=k.val := by
    change r+β+(z.val+cols*y.val)%cols=k.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]
    dsimp [z]
    omega
  have h := remaining t 0
  change (∑ x : Fin b,∑ q : Fin c,coord (r+γ+t.val/cols) x*coord (r+β+t.val%cols) q*H 0 x q)=0 at h
  rwa [ri,ci,cell] at h

end CriticalAugmented

namespace CriticalReduction

open Arxiv.«0805.3777» Set Filter
open scoped Topology

lemma interior_polynomial_zero_locus {J : Type} (P : MvPolynomial J ℂ) (hP : P ≠ 0) :
    interior {y : J → ℂ | MvPolynomial.eval y P = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hn := mem_interior_iff_mem_nhds.mp ha
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, _, box, hin, hsub⟩ := hn
  apply hP
  apply MvPolynomial.funext_set box (fun j => infinite_of_mem_nhds (a j) (hin j))
  intro y hy
  have hyI : y ∈ I.pi box := fun j _ => hy j (Set.mem_univ _)
  have hzero : MvPolynomial.eval y P = 0 := hsub hyI
  simpa only [map_zero] using hzero

lemma eval_substitution {I J : Type} (F : J → MvPolynomial I ℂ) (x : I → ℂ)
    (P : MvPolynomial J ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) P := by
  have he : (MvPolynomial.aeval x).comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (F j)) := by
    ext j
    simp [MvPolynomial.aeval_eq_eval]
  exact DFunLike.congr_fun he P

lemma vanishing_on_polynomial_image {I J : Type} [Fintype I] [Fintype J]
    (hd : Fintype.card I < Fintype.card J) (F : J → MvPolynomial I ℂ) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ x : I → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) P = 0 := by
  classical
  have hn : ¬ AlgebraicIndependent ℂ F := by
    intro h
    have hc := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at hc
    have : Fintype.card J ≤ Fintype.card I := by simpa [Cardinal.mk_fintype] using hc
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, ha, hP⟩ := hn
  refine ⟨P, hP, ?_⟩
  intro x
  rw [← eval_substitution F x P, ha, map_zero]

/-- Agreement with a lower-dimensional chart on a product of infinite subsets
extends to a polynomial identity on the entire parameter space. -/
lemma generic_chart_relation {I J K : Type} [Fintype I] [Fintype J]
    (hd : Fintype.card I < Fintype.card J) (chart : J → MvPolynomial I ℂ)
    (full : J → MvPolynomial K ℂ)
    (hnormal : ∀ x : K → ℂ, (∀ i, x i ≠ 0) →
      ∃ y : I → ℂ, ∀ j, MvPolynomial.eval x (full j) = MvPolynomial.eval y (chart j)) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ x : K → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval x (full j)) P = 0 := by
  classical
  obtain ⟨P, hP, hvanish⟩ := vanishing_on_polynomial_image hd chart
  have hpoly : MvPolynomial.aeval full P = 0 := by
    apply MvPolynomial.funext_set (fun _ : K => ({0}ᶜ : Set ℂ))
      (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl)
    intro x hx
    have hx0 (i : K) : x i ≠ 0 := hx i (Set.mem_univ _)
    obtain ⟨y, hy⟩ := hnormal x hx0
    rw [eval_substitution full x P, funext hy, map_zero]
    exact hvanish y
  refine ⟨P, hP, fun x => ?_⟩
  rw [← eval_substitution full x P, hpoly, map_zero]

lemma zero_is_simple (ds : List ℕ) : Holor.CPRankMax1 (0 : Holor ℂ ds) := by
  induction ds with
  | nil => exact .nil _
  | cons n ds ih =>
    have h := Holor.CPRankMax1.cons (0 : Holor ℂ [n]) (0 : Holor ℂ ds) ih
    have he : Holor.mul (0 : Holor ℂ [n]) (0 : Holor ℂ ds) = (0 : Holor ℂ (n :: ds)) := by
      funext i
      change (0 : ℂ) * 0 = 0
      simp
    rwa [he] at h

lemma decomposition_of_rank_bound {ds : List ℕ} (T : Holor ℂ ds) (r : ℕ) (hr : T.cprank ≤ r) :
    Holor.CPRankMax r T := by
  classical
  have hmin : Holor.CPRankMax T.cprank T :=
    Nat.find_spec (p := fun k => Holor.CPRankMax k T) ⟨ds.prod, Holor.cprankMax_upper_bound T⟩
  induction r, hr using Nat.le_induction with
  | base => exact hmin
  | succ k _ ih => simpa using Holor.CPRankMax.succ k 0 T (zero_is_simple ds) ih

lemma finite_sum_of_simple {ds : List ℕ} {r : ℕ} {T : Holor ℂ ds} (h : Holor.CPRankMax r T) :
    ∃ u : Fin r → Holor ℂ ds, (∀ i, Holor.CPRankMax1 (u i)) ∧ ∑ i, u i = T := by
  induction h with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | succ k x y hx hy ih =>
    obtain ⟨u, hu, hs⟩ := ih
    refine ⟨Fin.cons x u, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hu j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]

/-- The explicit triple of natural-number indices in a rectangular holor. -/
lemma rectangular_indices (d e f : ℕ) :
    ∃ E : HolorIndex [d,e,f] ≃ Fin d × Fin e × Fin f, ∀ (i : Fin d) (j : Fin e) (k : Fin f),
      E.symm (i,j,k) = ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩ := by
  let mk (z : Fin d × Fin e × Fin f) : HolorIndex [d,e,f] :=
    ⟨[z.1.val,z.2.1.val,z.2.2.val],.cons z.1.isLt (.cons z.2.1.isLt (.cons z.2.2.isLt .nil))⟩
  have hb : Function.Bijective mk := by
    constructor
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
      have he := congrArg Subtype.val h
      simp [mk] at he
      exact Prod.ext (Fin.ext he.1) (Prod.ext (Fin.ext he.2.1) (Fin.ext he.2.2))
    · rintro ⟨is,h⟩
      cases h with | cons hi h =>
        cases h with | cons hj h =>
          cases h with | cons hk h =>
            cases h
            exact ⟨(⟨_,hi⟩,⟨_,hj⟩,⟨_,hk⟩),rfl⟩
  exact ⟨(Equiv.ofBijective mk hb).symm, fun _ _ _ => rfl⟩

/-- Absorb the trailing scalar of a simple holor into its last vector. -/
lemma simple_coordinates {d e f : ℕ} {T : Holor ℂ [d,e,f]} (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin d → ℂ) (b : Fin e → ℂ) (c : Fin f → ℂ), ∀ i j k,
      T ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩ = a i * b j * c k := by
  cases h with
  | cons a yz hyz =>
    cases hyz with
    | cons b zs hzs =>
      cases hzs with
      | cons c z hz =>
        refine ⟨fun i => a ⟨[i.val],.cons i.isLt .nil⟩,
          fun j => b ⟨[j.val],.cons j.isLt .nil⟩,
          fun k => c ⟨[k.val],.cons k.isLt .nil⟩ * z ⟨[],.nil⟩, ?_⟩
        intro i j k
        change a _ * (b _ * (c _ * z _)) = a _ * b _ * (c _ * z _)
        rw [mul_assoc]
        rfl

/-- A low-rank holor is a coordinatewise sum of products of vector entries. -/
lemma sum_coordinates {d e f : ℕ} (E : HolorIndex [d,e,f] ≃ Fin d × Fin e × Fin f)
    (hE : ∀ (i : Fin d) (j : Fin e) (k : Fin f),
      E.symm (i,j,k) = ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩)
    (T : Holor ℂ [d,e,f]) (r : ℕ) (hr : T.cprank ≤ r) :
    ∃ (a : Fin r → Fin d → ℂ) (b : Fin r → Fin e → ℂ) (c : Fin r → Fin f → ℂ),
      ∀ q, (∑ t, a t (E q).1 * b t (E q).2.1 * c t (E q).2.2) = T q := by
  classical
  obtain ⟨u,hu,hT⟩ := finite_sum_of_simple (decomposition_of_rank_bound T r hr)
  choose a b c habc using fun t => simple_coordinates (hu t)
  refine ⟨a,b,c,fun q => ?_⟩
  have term (t : Fin r) := habc t (E q).1 (E q).2.1 (E q).2.2
  have at_q := Finset.sum_apply (M := fun _ : HolorIndex [d,e,f] => ℂ) q
    (Finset.univ : Finset (Fin r)) (fun t => fun v => u t v)
  refine (Finset.sum_congr rfl (fun t _ => ?_)).trans (at_q.symm.trans (congrFun hT q))
  simpa only [← hE,Prod.mk.eta,Equiv.symm_apply_apply] using (term t).symm

/-- Scaling the first two factors to first coordinate one removes two
parameters per summand. Their product is absorbed into the third factor. -/
lemma rectangular_polynomial {J : Type} [Fintype J] (d e f r : ℕ)
    (E : J ≃ Fin (d+1) × Fin (e+1) × Fin f) (hd : r*(d+(e+f)) < Fintype.card J) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧
      ∀ (a : Fin r → Fin (d+1) → ℂ) (b : Fin r → Fin (e+1) → ℂ) (c : Fin r → Fin f → ℂ),
        MvPolynomial.eval (fun q => ∑ t, a t (E q).1 * b t (E q).2.1 * c t (E q).2.2) P = 0 := by
  classical
  let Raw := Fin r × (Fin (d+1) ⊕ (Fin (e+1) ⊕ Fin f))
  let Chart := Fin r × (Fin d ⊕ (Fin e ⊕ Fin f))
  let raw (q : J) : MvPolynomial Raw ℂ :=
    ∑ t : Fin r, MvPolynomial.X (t,Sum.inl (E q).1) * MvPolynomial.X (t,Sum.inr (Sum.inl (E q).2.1)) *
      MvPolynomial.X (t,Sum.inr (Sum.inr (E q).2.2))
  let chart (q : J) : MvPolynomial Chart ℂ :=
    ∑ t : Fin r, Fin.cases 1 (fun i => MvPolynomial.X (t,Sum.inl i)) (E q).1 *
      Fin.cases 1 (fun j => MvPolynomial.X (t,Sum.inr (Sum.inl j))) (E q).2.1 *
      MvPolynomial.X (t,Sum.inr (Sum.inr (E q).2.2))
  have hnorm (x : Raw → ℂ) (hx : ∀ j, x j ≠ 0) :
      ∃ y : Chart → ℂ, ∀ q, MvPolynomial.eval x (raw q) = MvPolynomial.eval y (chart q) := by
    let y : Chart → ℂ := fun (t,s) => match s with
      | .inl i => x (t,.inl i.succ) / x (t,.inl 0)
      | .inr (.inl j) => x (t,.inr (.inl j.succ)) / x (t,.inr (.inl 0))
      | .inr (.inr k) => x (t,.inr (.inr k)) * x (t,.inl 0) * x (t,.inr (.inl 0))
    refine ⟨y,fun q => ?_⟩
    simp only [raw,chart,map_sum,map_mul,MvPolynomial.eval_X]
    apply Finset.sum_congr rfl
    intro t _
    have ha (i : Fin (d+1)) :
        MvPolynomial.eval y (Fin.cases 1 (fun i : Fin d => MvPolynomial.X (t,Sum.inl i)) i) =
          x (t,.inl i) / x (t,.inl 0) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hx]
      · simp [y]
    have hb (j : Fin (e+1)) :
        MvPolynomial.eval y (Fin.cases 1 (fun j : Fin e => MvPolynomial.X (t,Sum.inr (Sum.inl j))) j) =
          x (t,.inr (.inl j)) / x (t,.inr (.inl 0)) := by
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [hx]
      · simp [y]
    rw [ha,hb]
    dsimp only [y]
    field_simp [hx]
  have hcard : Fintype.card Chart < Fintype.card J := by
    simpa only [Chart,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using hd
  obtain ⟨P,hP,hzero⟩ := generic_chart_relation hcard chart raw hnorm
  refine ⟨P,hP,fun a b c => ?_⟩
  let x : Raw → ℂ := fun (t,s) => match s with
    | .inl i => a t i
    | .inr (.inl j) => b t j
    | .inr (.inr k) => c t k
  simpa only [raw,x,map_sum,map_mul,MvPolynomial.eval_X] using hzero x

/-- For any rectangular format, ranks whose normalized parameter count falls
below the number of tensor entries have nowhere dense closure. -/
theorem lower_of_count (a b c r : ℕ) (hdim : (a+b+c-2)*r < a*b*c) :
    interior (closure {T : Holor ℂ [a,b,c] | T.cprank ≤ r}) = ∅ := by
  classical
  obtain _|d := a
  · simp at hdim
  obtain _|e := b
  · simp at hdim
  obtain ⟨E,hE⟩ := rectangular_indices (d+1) (e+1) c
  let _ : Fintype (HolorIndex [d+1,e+1,c]) := Fintype.ofEquiv _ E.symm
  have hd : r*(d+(e+c)) < Fintype.card (HolorIndex [d+1,e+1,c]) := by
    rw [Fintype.card_congr E]
    have h : d.succ+e.succ+c-2 = d+(e+c) := by omega
    simpa only [Fintype.card_prod,Fintype.card_fin,h,Nat.mul_comm (d+(e+c)) r,Nat.mul_assoc,
      Nat.succ_eq_add_one] using hdim
  obtain ⟨P,hP,hzero⟩ := rectangular_polynomial d e c r E hd
  let Z := {T : Holor ℂ [d+1,e+1,c] | MvPolynomial.eval T P = 0}
  have hclosed : IsClosed Z := isClosed_eq (MvPolynomial.continuous_eval P) continuous_const
  have hsub : {T : Holor ℂ [d+1,e+1,c] | T.cprank ≤ r} ⊆ Z := by
    intro T hT
    obtain ⟨x,y,z,h⟩ := sum_coordinates E hE T r hT
    change MvPolynomial.eval T P = 0
    simpa only [funext h] using hzero x y z
  have hempty : interior Z = ∅ := interior_polynomial_zero_locus P hP
  apply Set.subset_empty_iff.mp
  simpa only [hempty] using interior_mono (closure_minimal hsub hclosed)

end CriticalReduction

namespace CriticalReduction.Dominance

open Set Filter
open scoped Topology Classical

lemma vector_is_simple {n : ℕ} (v : Holor ℂ [n]) : Holor.CPRankMax1 v := by
  let oneScalar : Holor ℂ [] := fun _ => 1
  have he : Holor.mul v oneScalar = v := by
    funext t
    change v t.take * (1 : ℂ) = v t
    rw [mul_one]
    congr 1
    apply Subtype.ext
    exact List.take_of_length_le t.property.length_eq.le
  rw [← he]
  exact Holor.CPRankMax1.cons _ _ (.nil _)

lemma tensor_sum_rank {d e f r : ℕ} (a : Fin r → Holor ℂ [d])
    (b : Fin r → Holor ℂ [e]) (c : Fin r → Holor ℂ [f]) :
    Holor.CPRankMax r (∑ i, Holor.mul (a i) (Holor.mul (b i) (c i))) := by
  have hs (i : Fin r) : Holor.CPRankMax1 (Holor.mul (a i) (Holor.mul (b i) (c i))) :=
    .cons _ _ (.cons _ _ (vector_is_simple (c i)))
  simpa using Holor.cprankMax_sum (n := 1) Finset.univ
    (fun i => Holor.mul (a i) (Holor.mul (b i) (c i))) (fun i _ => Holor.cprankMax_1 (hs i))

lemma interior_polynomial_zero_locus {J : Type} (P : MvPolynomial J ℂ) (hP : P ≠ 0) :
    interior {y : J → ℂ | MvPolynomial.eval y P = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hn := mem_interior_iff_mem_nhds.mp ha
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I, _, box, hin, hsub⟩ := hn
  apply hP
  apply MvPolynomial.funext_set box (fun j => infinite_of_mem_nhds (a j) (hin j))
  intro y hy
  have hyI : y ∈ I.pi box := fun j _ => hy j (Set.mem_univ _)
  have hzero : MvPolynomial.eval y P = 0 := hsub hyI
  simpa only [map_zero] using hzero

lemma eval_substitution {I J : Type} (F : J → MvPolynomial I ℂ) (x : I → ℂ)
    (P : MvPolynomial J ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) P := by
  have he : (MvPolynomial.aeval x).comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (F j)) := by
    ext j
    simp [MvPolynomial.aeval_eq_eval]
  exact DFunLike.congr_fun he P

/-- A constructible spectral image containing the generic point contains a
principal open neighborhood of it. -/
lemma open_in_spectral_image {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hfp : φ.FinitePresentation) :
    ∃ f : A, f ≠ 0 ∧ ∀ q : PrimeSpectrum A, f ∉ q.asIdeal →
      q ∈ Set.range (PrimeSpectrum.comap φ) := by
  classical
  let z : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  let w : PrimeSpectrum B := ⟨⊥, inferInstance⟩
  have hg : PrimeSpectrum.comap φ w = z := by
    apply PrimeSpectrum.ext
    change Ideal.comap φ ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot φ).mp hinj
  obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hfp)
  have hz : z ∈ T.toSet := by rw [hT]; exact ⟨w, hg⟩
  obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
  change z ∈ PrimeSpectrum.zeroLocus (Set.range C.g) ∧
    z ∉ PrimeSpectrum.zeroLocus {C.f} at hzC
  have hg0 (i : Fin C.n) : C.g i = 0 := by
    have h := (PrimeSpectrum.mem_zeroLocus z _).mp hzC.1 (Set.mem_range_self i)
    exact (Ideal.mem_bot : C.g i ∈ (⊥ : Ideal A) ↔ _).mp h
  have hf0 : C.f ≠ 0 := by
    intro e
    apply hzC.2
    exact (PrimeSpectrum.mem_zeroLocus z _).mpr (Set.singleton_subset_iff.mpr (e ▸ z.asIdeal.zero_mem))
  refine ⟨C.f, hf0, ?_⟩
  intro q hq
  rw [← hT]
  apply Set.mem_iUnion₂.mpr
  refine ⟨C, hC, ?_⟩
  constructor
  · apply (PrimeSpectrum.mem_zeroLocus q _).mpr
    rintro _ ⟨i, rfl⟩
    rw [hg0 i]
    exact q.asIdeal.zero_mem
  · intro e
    exact hq ((PrimeSpectrum.mem_zeroLocus q _).mp e (Set.mem_singleton _))

/-- Hilbert's Nullstellensatz converts the principal open in the spectral image
to actual complex points in the image of the polynomial map. -/
lemma principal_open_in_image {I J : Type} [Finite I] [Finite J] (F : J → MvPolynomial I ℂ)
    (hinj : Function.Injective (MvPolynomial.aeval F : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ)) :
    ∃ P : MvPolynomial J ℂ, P ≠ 0 ∧ ∀ y : J → ℂ, MvPolynomial.eval y P ≠ 0 →
      ∃ x : I → ℂ, ∀ j, MvPolynomial.eval x (F j) = y j := by
  classical
  let φ : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ := MvPolynomial.aeval F
  have hfp : φ.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial J ℂ))
    have he : φ.toRingHom.comp (algebraMap ℂ (MvPolynomial J ℂ)) =
        algebraMap ℂ (MvPolynomial I ℂ) :=
      RingHom.ext (fun a => φ.commutes a)
    rw [he]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨P, hP, hU⟩ := open_in_spectral_image φ.toRingHom hinj hfp
  refine ⟨P, hP, ?_⟩
  intro y hy
  let m := MvPolynomial.pointToPoint (k := ℂ) y
  have hy' : P ∉ m.asIdeal := fun h => hy ((MvPolynomial.mem_vanishingIdeal_singleton_iff y P).mp h)
  obtain ⟨q, hq⟩ := hU m hy'
  obtain ⟨M, hM, hle⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, ?_⟩
  intro j
  let v : MvPolynomial J ℂ := MvPolynomial.X j - MvPolynomial.C (y j)
  have hv : v ∈ m.asIdeal := by
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff y _).mpr
    simp [v]
  have hvq : φ v ∈ q.asIdeal := by
    change v ∈ (PrimeSpectrum.comap φ.toRingHom q).asIdeal
    rwa [hq]
  have hMx := hle hvq
  rw [hx] at hMx
  have he := (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).mp hMx
  simpa [φ, v, MvPolynomial.aeval_eq_eval, sub_eq_zero] using he

lemma dense_image_interior_of_nonempty {I J : Type} [Finite I] [Finite J] (F : J → MvPolynomial I ℂ)
    (h : (interior (Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j)))).Nonempty) :
    Dense (interior (Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j)))) := by
  classical
  let image := Set.range (fun x : I → ℂ => fun j => MvPolynomial.eval x (F j))
  have hinj : Function.Injective (MvPolynomial.aeval F : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ) := by
    apply algebraicIndependent_iff_injective_aeval.mp
    apply algebraicIndependent_iff.mpr
    intro Q hQ
    by_contra hne
    have hs : image ⊆ {y : J → ℂ | MvPolynomial.eval y Q = 0} := by
      rintro _ ⟨x, rfl⟩
      change MvPolynomial.eval (fun j => MvPolynomial.eval x (F j)) Q = 0
      rw [← eval_substitution F x Q, hQ, map_zero]
    obtain ⟨y, hy⟩ := h
    have bad := interior_mono hs hy
    rw [interior_polynomial_zero_locus Q hne] at bad
    exact bad
  obtain ⟨P, hP, hsurj⟩ := principal_open_in_image F hinj
  let Z := {y : J → ℂ | MvPolynomial.eval y P = 0}
  have ho : IsOpen Zᶜ := (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).isOpen_compl
  have hd : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp (interior_polynomial_zero_locus P hP)
  apply hd.mono
  apply interior_maximal _ ho
  intro y hy
  obtain ⟨x, hx⟩ := hsurj y hy
  exact ⟨x, funext hx⟩

/-- The derivative of each coordinate is the sum of its three factor variations. -/
lemma trilinear_image_has_interior {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (a b c : S → J → I) (base : I → ℂ)
    (hspan : ∀ y : J → ℂ, ∃ z : I → ℂ, ∀ j,
      y j = ∑ t : S, (z (a t j) * (base (b t j) * base (c t j)) +
        base (a t j) * (z (b t j) * base (c t j)) +
        base (a t j) * (base (b t j) * z (c t j)))) :
    (interior (Set.range (fun x : I → ℂ => fun j : J =>
      ∑ t : S, x (a t j) * (x (b t j) * x (c t j))))).Nonempty := by
  classical
  let φ (x : I → ℂ) (j : J) := ∑ t : S, x (a t j) * (x (b t j) * x (c t j))
  let pr (i : I) : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let D : (I → ℂ) →L[ℂ] (J → ℂ) := ContinuousLinearMap.pi fun j =>
    ∑ t : S, (base (a t j) • (base (b t j) • pr (c t j) + base (c t j) • pr (b t j)) +
      (base (b t j) * base (c t j)) • pr (a t j))
  have hder : HasStrictFDerivAt φ D base := by
    apply hasStrictFDerivAt_pi.mpr
    intro j
    apply HasStrictFDerivAt.fun_sum
    intro t _
    exact (pr (a t j)).hasStrictFDerivAt.fun_mul
      ((pr (b t j)).hasStrictFDerivAt.fun_mul (pr (c t j)).hasStrictFDerivAt)
  have hsurj : Function.Surjective D := by
    intro y
    obtain ⟨z, hz⟩ := hspan y
    refine ⟨z, funext fun j => ?_⟩
    rw [hz j]
    simp only [D, ContinuousLinearMap.pi_apply, _root_.sum_apply,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul, pr,
      ContinuousLinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hN : Set.range φ ∈ 𝓝 (φ base) := by
    rw [← hder.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)]
    exact Filter.range_mem_map
  exact ⟨φ base, mem_interior_iff_mem_nhds.mpr hN⟩

lemma eval_holor_sum {ds : List ℕ} {r : ℕ} (u : Fin r → Holor ℂ ds) (j : HolorIndex ds) :
    (∑ i, u i) j = ∑ i, u i j :=
  Finset.sum_apply (M := fun _ : HolorIndex ds => ℂ) j Finset.univ (fun i x => u i x)

end CriticalReduction.Dominance

namespace CriticalReduction

open Dominance
open Arxiv.«0805.3777»

/-- If the derivative of the sum of simple tensors is surjective at one
configuration, a dense open set has CP rank at most the number of summands. -/
theorem upper_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let consIdx (n : ℕ) (ds : List ℕ) : HolorIndex (n :: ds) ≃ Fin n × HolorIndex ds := {
    toFun := fun
      | ⟨i :: is, h⟩ => (⟨i, (List.forall₂_cons.mp h).1⟩, ⟨is, (List.forall₂_cons.mp h).2⟩)
      | ⟨[], h⟩ => nomatch h
    invFun := fun q => ⟨q.1.val :: q.2.val, List.Forall₂.cons q.1.isLt q.2.property⟩
    left_inv := by
      rintro ⟨l, hl⟩
      cases l with
      | nil => cases hl
      | cons i is => rfl
    right_inv := by rintro ⟨⟨i, hi⟩, ⟨is, his⟩⟩; rfl }
  let nilIdx : HolorIndex [] ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨[], .nil⟩
    left_inv := by rintro ⟨l, hl⟩; cases hl; rfl
    right_inv := by intro q; cases q; rfl }
  let point (i : Fin a) (j : Fin b) (k : Fin c) : HolorIndex [a,b,c] :=
    ⟨[i.val,j.val,k.val], .cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩
  have triple (q : HolorIndex [a,b,c]) : ∃ i j k, q = point i j k := by
    obtain ⟨⟨i,q⟩,rfl⟩ := (consIdx a [b,c]).symm.surjective q
    obtain ⟨⟨j,q⟩,rfl⟩ := (consIdx b [c]).symm.surjective q
    obtain ⟨⟨k,q⟩,rfl⟩ := (consIdx c []).symm.surjective q
    obtain ⟨⟨⟩,rfl⟩ := nilIdx.symm.surjective q
    exact ⟨i,j,k,rfl⟩
  let _ : Finite (HolorIndex [a,b,c]) := Finite.of_surjective
    (fun q : Fin a × Fin b × Fin c => point q.1 q.2.1 q.2.2) (by
      intro q
      obtain ⟨i,j,k,rfl⟩ := triple q
      exact ⟨(i,j,k),rfl⟩)
  let _ : Fintype (HolorIndex [a,b,c]) := Fintype.ofFinite _
  let P := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let entry {n : ℕ} (q : HolorIndex [n]) : Fin n := (consIdx n [] q).1
  let first (t : Fin r) (q : HolorIndex [a,b,c]) : P :=
    (t, Sum.inl (entry (HolorIndex.take (ds₁ := [a]) (ds₂ := [b,c]) q)))
  let second (t : Fin r) (q : HolorIndex [a,b,c]) : P :=
    (t, Sum.inr (.inl (entry (HolorIndex.take (ds₁ := [b]) (ds₂ := [c])
      (HolorIndex.drop (ds₁ := [a]) (ds₂ := [b,c]) q)))))
  let third (t : Fin r) (q : HolorIndex [a,b,c]) : P :=
    (t, Sum.inr (.inr (entry (HolorIndex.drop (ds₁ := [b]) (ds₂ := [c])
      (HolorIndex.drop (ds₁ := [a]) (ds₂ := [b,c]) q)))))
  let pack (A : Fin r → Fin a → ℂ) (B : Fin r → Fin b → ℂ) (C : Fin r → Fin c → ℂ) (q : P) : ℂ :=
    q.2.elim (A q.1) (Sum.elim (B q.1) (C q.1))
  let φ (v : P → ℂ) (q : HolorIndex [a,b,c]) :=
    ∑ t : Fin r, v (first t q) * (v (second t q) * v (third t q))
  have hopen : (interior (Set.range φ)).Nonempty := by
    apply trilinear_image_has_interior first second third (pack x y z)
    intro Y
    obtain ⟨u,v,w,hw⟩ := hspan fun i j k => Y (point i j k)
    refine ⟨pack u v w, ?_⟩
    intro q
    obtain ⟨i,j,k,rfl⟩ := triple q
    exact hw i j k
  let F (q : HolorIndex [a,b,c]) : MvPolynomial P ℂ :=
    ∑ t : Fin r, MvPolynomial.X (first t q) *
      (MvPolynomial.X (second t q) * MvPolynomial.X (third t q))
  have he : (fun v : P → ℂ => fun q => MvPolynomial.eval v (F q)) = φ := by
    funext v q
    simp [F, φ]
  have hd := dense_image_interior_of_nonempty F (by rw [he]; exact hopen)
  rw [he] at hd
  refine ⟨interior (Set.range φ),isOpen_interior,hd,?_⟩
  intro T hT
  obtain ⟨v,rfl⟩ := interior_subset hT
  let fa (t : Fin r) (i : HolorIndex [a]) := v (t, Sum.inl (entry i))
  let fb (t : Fin r) (j : HolorIndex [b]) := v (t, Sum.inr (.inl (entry j)))
  let fc (t : Fin r) (k : HolorIndex [c]) := v (t, Sum.inr (.inr (entry k)))
  have hv : (φ v : Holor ℂ [a,b,c]) = ∑ t, Holor.mul (fa t) (Holor.mul (fb t) (fc t)) := by
    funext q
    rw [eval_holor_sum]
    rfl
  rw [hv]
  exact Nat.find_min' _ (tensor_sum_rank fa fb fc)

end CriticalReduction

namespace CriticalReduction.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end CriticalReduction.Grid

namespace CriticalReduction

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end CriticalReduction

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1
open Arxiv.«0805.3777» Set
open scoped Topology

/-- A spanning configuration at the dimension-count ceiling proves generic
rank equality by intersecting the open upper- and lower-bound loci. -/
lemma generic_of_bounded (a b c : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (finite_witness :
      let r := a*b*c ⌈/⌉ (a+b+c-2)
      let D := 2*(a*b*c)+1
      ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
        ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
          ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
            T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
              ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
              ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))) :
    IsGenericRank [a,b,c] (a*b*c ⌈/⌉ (a+b+c-2)) := by
  classical
  let d := a+b+c-2
  let r := a*b*c ⌈/⌉ d
  have hd : 0<d := by dsimp only [d]; omega
  have habc : 0<a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hrpos : 0<r := by
    by_contra! hz
    have he : a*b*c≤d*0 := (ceilDiv_le_iff_le_mul hd).mp hz
    rw [Nat.mul_zero] at he
    omega
  have hcost : d*(r-1)<a*b*c := by
    by_contra! he
    have hsmall : r≤r-1 := (ceilDiv_le_iff_le_mul hd).mpr he
    omega
  obtain ⟨x,y,z,h⟩ := finite_witness
  have upper := @CriticalReduction.upper_of_witness a b c r
    ⟨fun t i => ((x t i).val : ℂ),fun t j => ((y t j).val : ℂ),fun t k => ((z t k).val : ℂ),h⟩
  obtain ⟨U,hu,hU,hi⟩ := upper
  let K := closure {T : Holor ℂ [a,b,c] | T.cprank ≤ r-1}
  have hl : Dense Kᶜ := interior_eq_empty_iff_dense_compl.mp (CriticalReduction.lower_of_count a b c (r-1) hcost)
  refine ⟨U ∩ Kᶜ,hu.inter isClosed_closure.isOpen_compl,hU.inter_of_isOpen_left hl hu,?_⟩
  intro T ht
  have hup := hi T ht.1
  have hlo : ¬ T.cprank≤r-1 := fun he => ht.2 (subset_closure he)
  change T.cprank=r
  omega

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1

namespace CriticalLastSlice.TwoPlanes
open Arxiv.«0805.3777»

/-- A spanning witness at the parameter-count ceiling gives the original
complex generic-rank conclusion in balanced dimensions. -/
theorem generic_rank_of_witness {a b n r : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (count : r = a*b*n ⌈/⌉ (a+b+n-2))
    (witness : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
      ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    IsGenericRank [a,b,n] r := by
  subst r
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded a b n ha hab hbn
    (CriticalReduction.bounded_of_witness witness)

end CriticalLastSlice.TwoPlanes

namespace CriticalFourGap

open CriticalAugmented

theorem empty_middle (a c r α β γ : ℕ) : Aug a 0 c r α β γ := by
  refine ⟨⟨0,0,0,0,0,0,0,0,0⟩,?_⟩
  intro H _ _ _ _ _ _
  funext i j
  exact Fin.elim0 j

theorem middle_leaf {a c r α β γ : ℕ} (room : (a-r-γ)*(c-r-α)≤β) :
    Aug a 1 c r α β γ :=
  swap_first_second (matrix_leaf (b:=a) (c:=c) room)

theorem third_leaf {a b r α β γ : ℕ} (room : (a-r-β)*(b-r-α)≤γ) :
    Aug a b 1 r α β γ :=
  swap_last_two (middle_leaf (a:=a) (c:=b) room)

/-- Repeat a middle-axis summand while keeping the combined number of ordinary
points and middle-axis fibres constant. -/
theorem repeat_middle {a c e w r₀ m L G g : ℕ}
    (base : Aug a e c r₀ 0 (L-r₀) G) (tile : Aug a w c m 0 (L-m) g)
    (p : ℕ) (fit : r₀+p*m≤L) :
    Aug a (e+p*w) c (r₀+p*m) 0 (L-(r₀+p*m)) (G+p*g) := by
  induction p with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using base
  | succ p ih =>
    simp only [Nat.succ_mul] at fit ⊢
    let β:=L-(r₀+(p*m+m))
    have left : Aug a (e+p*w) c (r₀+p*m) 0 (β+m) (G+p*g) := by
      have eq : β+m=L-(r₀+p*m) := by dsimp only [β];omega
      rw [eq]
      exact ih (by omega)
    have right : Aug a w c m 0 (β+(r₀+p*m)) g := by
      have eq : β+(r₀+p*m)=L-m := by dsimp only [β];omega
      rwa [eq]
    simpa only [Nat.zero_add,Nat.add_assoc,β] using split_second left right

theorem repeat_third {a b e w r₀ m L G g : ℕ}
    (base : Aug a b e r₀ 0 G (L-r₀)) (tile : Aug a b w m 0 g (L-m))
    (p : ℕ) (fit : r₀+p*m≤L) :
    Aug a b (e+p*w) (r₀+p*m) 0 (G+p*g) (L-(r₀+p*m)) :=
  swap_last_two (repeat_middle (swap_last_two base) (swap_last_two tile) p fit)

end CriticalFourGap

namespace CriticalHigher.CauchyPulses

open Polynomial

/-- A Cauchy matrix with distinct row nodes, distinct column poles and at
least as many rows as columns has trivial kernel. -/
theorem cauchy_separates {K J L : Type*} [Field K] [Fintype J] [Fintype L]
    (row : J → K) (col : L → K) (row_inj : Function.Injective row) (col_inj : Function.Injective col)
    (disjoint : ∀ j l, row j ≠ col l) (room : Fintype.card L ≤ Fintype.card J)
    (f : L → K) (zero : ∀ j, (∑ l, f l/(row j-col l))=0) : f=0 := by
  classical
  funext p
  have positive : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨p⟩
  let Q (l : L) : K[X] := ∏ k ∈ Finset.univ.erase l, (X-C (col k))
  let N : K[X] := ∑ l, C (f l)*Q l
  have degree : N.natDegree ≤ Fintype.card L-1 := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    apply (natDegree_C_mul_le _ _).trans
    change (∏ k ∈ Finset.univ.erase l, (X-C (col k))).natDegree ≤ _
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ l),Finset.card_univ]
  have evaluate (t : K) : N.eval t = ∑ l, f l*∏ k ∈ Finset.univ.erase l, (t-col k) := by
    simp only [N,Q,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  have roots (j : J) : N.eval (row j)=0 := by
    rw [evaluate]
    calc
      _ = (∑ l, f l/(row j-col l))*(∏ k, (row j-col k)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        let P := ∏ k ∈ Finset.univ.erase l, (row j-col k)
        have factor : P*(row j-col l) = ∏ k, (row j-col k) :=
          Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ l)
        rw [← factor]
        change f l*P=(f l/(row j-col l))*(P*(row j-col l))
        calc
          _ = (f l/(row j-col l)*(row j-col l))*P := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (disjoint j l))]
          _ = _ := by ring
      _ = 0 := by rw [zero,zero_mul]
  have ident := eq_zero_of_natDegree_lt_card_of_eval_eq_zero N row_inj roots (by omega)
  have pole := congrArg (Polynomial.eval (col p)) ident
  rw [evaluate,eval_zero,Finset.sum_eq_single p] at pole
  · have product : (∏ k ∈ Finset.univ.erase p, (col p-col k)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      exact sub_ne_zero.mpr (fun eq => Finset.ne_of_mem_erase hk (col_inj eq).symm)
    exact (mul_eq_zero.mp pole).resolve_right product
  · intro l _ hl
    have mem : p ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨Ne.symm hl,Finset.mem_univ p⟩
    rw [Finset.prod_eq_zero mem (sub_self (col p)),mul_zero]
  · simp

end CriticalHigher.CauchyPulses

namespace CriticalShiftedTiles

open CriticalAugmented

private def unit {n : ℕ} (i j : Fin n) : ℂ := if j=i then 1 else 0

private theorem pick {n : ℕ} (i : Fin n) (f : Fin n→ℂ) : ∑ j,unit i j*f j=f i := by
  simp [unit,ite_mul,Finset.sum_ite_eq']

/-- One last-axis fibre at each middle row fixes a plane of covectors.
The first middle-axis fibre and each successive pair give a Cauchy equation. -/
theorem cauchy_three (e t : ℕ) (room : e≤t+1) : Aug 3 e (t+1) 0 0 (2*t+1) (e+1) := by
  classical
  let S (i : Fin e) : ℂ := (i.val:ℂ)+1
  let T (j : Fin (t+1)) : ℂ := (j.val:ℂ)
  let V := Unit ⊕ (Fin t × Bool)
  let W := Fin e ⊕ Unit
  let ev : V ≃ Fin (2*t+1) := Fintype.equivOfCardEq (by simp [V];omega)
  let ew : W ≃ Fin (e+1) := Fintype.equivOfCardEq (by simp [W])
  let bx : V → Fin 3 → ℂ
    | .inl _ => ![0,1,0]
    | .inr (_,false) => ![0,0,1]
    | .inr (j,true) => ![1,T j.succ,0]
  let bz : V → Fin (t+1) → ℂ
    | .inl _ => unit 0
    | .inr (j,false) => unit j.succ
    | .inr (j,true) => fun k => unit j.succ k+unit 0 k
  let cx : W → Fin 3 → ℂ
    | .inl i => ![1,-S i,-1]
    | .inr _ => ![1,0,0]
  let cy : W → Fin e → ℂ
    | .inl i => unit i
    | .inr _ => fun _ => 1
  let F : Factors (Fin 3) (Fin e) (Fin (t+1)) (Fin 0) (Fin 0) (Fin (2*t+1)) (Fin (e+1)) ℂ :=
    ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,
       fun v => bx (ev.symm v),fun v => bz (ev.symm v),fun w => cx (ew.symm w),fun w => cy (ew.symm w)⟩
  refine ⟨F,?_⟩
  intro H _ _ _ _ B C
  have bv (v : V) (i : Fin e) : ∑ a,∑ j,bx v a*bz v j*H a i j=0 := by
    simpa only [F,Equiv.symm_apply_apply] using B (ev v) i
  have cv (w : W) (j : Fin (t+1)) : ∑ a,∑ i,cx w a*cy w i*H a i j=0 := by
    simpa only [F,Equiv.symm_apply_apply] using C (ew w) j
  have plane (i : Fin e) (j : Fin (t+1)) : H 0 i j=H 2 i j+S i*H 1 i j := by
    have h:=cv (.inl i) j
    simp [cx,cy,Fin.sum_univ_three,mul_assoc,←Finset.mul_sum,pick] at h
    linear_combination h
  have base (i : Fin e) : H 1 i 0=0 := by
    simpa [bx,bz,Fin.sum_univ_three,mul_assoc,←Finset.mul_sum,pick] using bv (.inl ()) i
  have regular (j : Fin t) (i : Fin e) : H 2 i j.succ=0 := by
    simpa [bx,bz,Fin.sum_univ_three,mul_assoc,←Finset.mul_sum,pick] using bv (.inr (j,false)) i
  have mixed (j : Fin t) (i : Fin e) : H 0 i j.succ+T j.succ*H 1 i j.succ+H 0 i 0=0 := by
    have h:=bv (.inr (j,true)) i
    simp [bx,bz,Fin.sum_univ_three,mul_assoc,←Finset.mul_sum,add_mul,Finset.sum_add_distrib,pick,base] at h
    linear_combination h
  have sum (j : Fin (t+1)) : ∑ i,H 0 i j=0 := by simpa [cx,cy,Fin.sum_univ_three] using cv (.inr ()) j
  have denom (j : Fin (t+1)) (i : Fin e) : T j+S i≠0 := by
    change (j.val:ℂ)+((i.val:ℂ)+1)≠0
    exact_mod_cast (show j.val+(i.val+1)≠0 by omega)
  have s0 (i : Fin e) : S i≠0 := by simpa only [T,Fin.val_zero,Nat.cast_zero,zero_add] using denom 0 i
  have values (j : Fin t) (i : Fin e) : H 1 i j.succ= -H 2 i 0/(T j.succ+S i) := by
    apply (eq_div_iff (denom _ _)).mpr
    have h:=mixed j i
    rw [plane i j.succ,regular,plane i 0,base,mul_zero,add_zero] at h
    linear_combination h
  let col (i : Fin e) := -S i
  let f (i : Fin e) := S i*H 2 i 0
  have zero (j : Fin (t+1)) : (∑ i,f i/(T j-col i))=0 := by
    refine Fin.cases ?_ (fun l => ?_) j
    · convert sum 0 using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [plane,base,mul_zero,add_zero]
      simp [f,col,T,s0]
    · have h:=sum l.succ
      have terms (i : Fin e) : f i/(T l.succ-col i)= -H 0 i l.succ := by
        rw [plane,regular,zero_add,values]
        simp only [f,col,sub_neg_eq_add,neg_div,mul_neg,neg_neg,mul_div_assoc]
      simp only [terms,Finset.sum_neg_distrib,h,neg_zero]
  have ti : Function.Injective T := by
    intro i j eq
    change (i.val:ℂ)=(j.val:ℂ) at eq
    exact Fin.ext (by exact_mod_cast eq)
  have si : Function.Injective col := by
    intro i j eq
    change -((i.val:ℂ)+1)= -((j.val:ℂ)+1) at eq
    exact Fin.ext (by exact_mod_cast add_right_cancel (neg_inj.mp eq))
  have disjoint (j : Fin (t+1)) (i : Fin e) : T j≠col i := by
    intro eq
    apply denom j i
    rw [eq]
    simp [col]
  have f0 := CriticalHigher.CauchyPulses.cauchy_separates T col ti si disjoint
    (by simpa only [Fintype.card_fin] using room) f zero
  have first (i : Fin e) : H 2 i 0=0 := (mul_eq_zero.mp (congrFun f0 i)).resolve_left (s0 i)
  have one (i : Fin e) (j : Fin (t+1)) : H 1 i j=0 :=
    Fin.cases (base i) (fun l => by rw [values,first,neg_zero,zero_div]) j
  have two (i : Fin e) (j : Fin (t+1)) : H 2 i j=0 := Fin.cases (first i) (fun l => regular l i) j
  funext a i j
  change H a i j=0
  fin_cases a
  · calc H 0 i j=H 2 i j+S i*H 1 i j := plane i j
         _=0 := by rw [one,two,mul_zero,add_zero]
  · exact one i j
  · exact two i j

/-- The transposed square room applies at every positive width. -/
theorem three_neutral (n : ℕ) (hn : 0<n) : Aug 3 n n 0 0 (n+1) (2*n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  simpa only [show 2*(k+1)-1=2*k+1 by omega] using swap_last_two (cauchy_three (k+1) k le_rfl)

end CriticalShiftedTiles

namespace CriticalBoundarySimplex

open CriticalAugmented

/-- A standard coordinate vector. -/
def axis {I K : Type*} [DecidableEq I] [Zero K] [One K] (i j : I) : K :=
  if j=i then 1 else 0

/-- The m coordinate vectors and the negative of their sum. -/
def frame {K : Type*} [Ring K] (m : ℕ) (j : Fin (m+1)) : Fin m → K :=
  Fin.lastCases (fun _ => -1) (fun i k => axis i k) j

theorem frame_coordinate {K : Type*} [Ring K] {m : ℕ} (f : Fin m → K) (j : Fin m) :
    (∑ k,frame m j.castSucc k*f k)=f j := by
  simp [frame,axis,ite_mul]

theorem sum_frame {K : Type*} [Ring K] {m : ℕ} (f : Fin m → K) :
    (∑ j : Fin (m+1),∑ k,frame m j k*f k)=0 := by
  have endValue : (∑ k,frame m (Fin.last m) k*f k)= -(∑ k,f k) := by simp [frame]
  rw [Fin.sum_univ_castSucc,endValue]
  simp only [frame_coordinate,add_neg_cancel]

/-- Any m of the m+1 frame vectors determine a linear functional on the coordinate space. -/
theorem frame_separates_off {K : Type*} [Ring K] {m : ℕ} (skip : Fin (m+1)) (f : Fin m → K)
    (away : ∀ j,j≠skip → (∑ k,frame m j k*f k)=0) : f=0 := by
  have last := sum_frame f
  rw [Fintype.sum_eq_single skip away] at last
  funext k
  have all (j : Fin (m+1)) : (∑ l,frame m j l*f l)=0 := by
    by_cases same : j=skip
    · exact same ▸ last
    · exact away j same
  exact (frame_coordinate f k).symm.trans (all k.castSucc)

private theorem axis_read {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Ring K]
    (i : I) (y : J → K) (f : I → J → K) : (∑ a,∑ j,axis i a*y j*f a j)=∑ j,y j*f i j := by
  rw [Fintype.sum_eq_single i]
  · simp [axis]
  · intro k ne
    simp [axis,ne]

private theorem difference_read {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Ring K]
    (i h : I) (y : J → K) (f : I → J → K) :
    (∑ a,∑ j,(axis i a-axis h a)*y j*f a j)=(∑ j,y j*f i j)-(∑ j,y j*f h j) := by
  simp only [sub_mul,Finset.sum_sub_distrib,axis_read]

/-- The first row different from j, and the remaining n rows different from j. -/
def base {n : ℕ} (j : Fin (n+2)) : Fin (n+2) := j.succAbove 0

def peer {n : ℕ} (j : Fin (n+2)) (l : Fin n) : Fin (n+2) := j.succAbove l.succ

/-- The second-factor fibers are (e_i,z_i). The third-factor fibers are
(e_peer−e_base,y_j), indexed by (j,l) in Fin(n+2) × Fin n. -/
def factors (K : Type) [CommRing K] (n : ℕ) :
    Factors (Fin (n+2)) (Fin (n+1)) (Fin (n+1)) (Fin 0) (Fin 0) (Fin (n+2)) (Fin ((n+2)*n)) K :=
  let indices := (finProdFinEquiv : Fin (n+2) × Fin n ≃ Fin ((n+2)*n)).symm
  ⟨0,0,0,0,0,axis,frame (n+1),
    (fun p i => axis (peer (indices p).1 (indices p).2) i - axis (base (indices p).1) i),
    (fun p => frame (n+1) (indices p).1)⟩

/-- The constructed fibers have zero common annihilator over every commutative ring. -/
theorem detects (K : Type) [CommRing K] (n : ℕ) : Detect (factors K n) := by
  classical
  intro H _ _ _ _ middle third
  let W (i j : Fin (n+2)) (k : Fin (n+1)) := ∑ b,frame (n+1) j b*H i b k
  have right (i : Fin (n+2)) (b : Fin (n+1)) : (∑ k,frame (n+1) i k*H i b k)=0 :=
    (axis_read i (frame (n+1) i) (fun a k => H a b k)).symm.trans (middle i b)
  have compare (j : Fin (n+2)) (l : Fin n) : W (peer j l) j=W (base j) j := by
    funext k
    have test := third (finProdFinEquiv (j,l)) k
    have diff : (∑ i,∑ b,(axis (peer j l) i-axis (base j) i)*frame (n+1) j b*H i b k)=0 := by
      simpa only [factors,Equiv.symm_apply_apply] using test
    exact sub_eq_zero.mp ((difference_read (peer j l) (base j) (frame (n+1) j) (fun i b => H i b k)).symm.trans diff)
  have agree (j i : Fin (n+2)) (ne : i≠j) : W i j=W (base j) j := by
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ne
    exact Fin.cases (motive:=fun t => W (j.succAbove t) j=W (base j) j) rfl (compare j) t
  have annihilate (i j : Fin (n+2)) : (∑ k,frame (n+1) i k*W i j k)=0 := by
    calc
      _ = ∑ b,frame (n+1) j b*(∑ k,frame (n+1) i k*H i b k) := by
        simp only [W,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro k _
        ac_rfl
      _ = 0 := by simp only [right,mul_zero,Finset.sum_const_zero]
  have commonZero (j : Fin (n+2)) : W (base j) j=0 := by
    apply frame_separates_off j
    intro i ne
    rw [← agree j i ne]
    exact annihilate i j
  funext i b k
  have row : (fun b => H i b k)=0 := by
    apply frame_separates_off i
    intro j ne
    exact congrFun ((agree j i ne.symm).trans (commonZero j)) k
  exact congrFun row b

theorem core_of_two_le {a : ℕ} (ha : 2≤a) : Aug a (a-1) (a-1) 0 0 a (a*(a-2)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,a=n+2 := ⟨a-2,by omega⟩
  exact ⟨factors ℂ n,detects ℂ n⟩

/-- A zero-point augmented simplex tile on the boundary rectangle. -/
theorem core {a : ℕ} (ha : 3≤a) : Aug a (a-1) (a-1) 0 0 a (a*(a-2)) :=
  core_of_two_le (by omega)

end CriticalBoundarySimplex

namespace CriticalBoundaryRay

open Arxiv.«0805.3777» CriticalAugmented CriticalFourGap

/-- A simplex of middle fibres and third fibres supplies the reusable neutral
block for first axis n+2. -/
theorem simplex_room (n : ℕ) (hn : 1≤n) :
    Aug (n+2) (n*(n+1)) (n+1) 0 0 (n+2) ((n+2)*n^2) := by
  have small : Aug (n+2) (n+1) (n+1) 0 0 (n+2) ((n+2)*n) := by
    simpa only [show n+2-1=n+1 by omega,Nat.add_sub_cancel] using
      CriticalBoundarySimplex.core (a:=n+2) (by omega)
  have base : Aug (n+2) 0 (n+1) 0 0 ((n+2)-0) 0 := empty_middle (n+2) (n+1) 0 0 ((n+2)-0) 0
  have hit := repeat_middle base (L:=n+2) (m:=0) (by simpa using small) n (by simp)
  have mul : n*((n+2)*n)=(n+2)*n^2 := by ring
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,mul] using hit

end CriticalBoundaryRay

namespace CriticalRectangleTransfer

open CriticalAugmented CriticalFourGap

private theorem extend_fibre {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) :
    Aug a b c r α β (γ+1) := by
  obtain ⟨F,det⟩ := h
  let E : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin (γ+1)) ℂ :=
    ⟨F.x,F.y,F.z,F.ay,F.az,F.bx,F.bz,Fin.lastCases 0 F.cx,Fin.lastCases 0 F.cy⟩
  refine ⟨E,?_⟩
  intro H x y z first middle last
  apply det H x y z first middle
  intro i k
  simpa [E] using last i.castSucc k

/-- The core at index j has g free fibres in each long direction. Once it
spans, one more period both maintains this property and gives ordinary
tangent spanning at the next index. -/
theorem step {a b c e l p g K J m : ℕ} (sum : g+J=m) (lower : K+1=J)
    (capCost : l+p+1=g) (neutral : Aug a b c 0 0 m m) (cap : Aug a b e 0 0 l m)
    (side : Aug a b c g 0 J K) (corner : Aug a b c J 0 p g) (j : ℕ)
    (core : Aug a (b+j*b) (e+(j+1)*c) (K+j*m) 0 g g) :
    Aug a (b+(j+1)*b) (e+(j+2)*c) (K+(j+1)*m) 0 g g ∧
    Aug a (b+(j+1)*b) (e+(j+2)*c) (K+(j+1)*m+g) 0 0 0 := by
  have rest : m-g=J := by omega
  have side' : Aug a b c g 0 (m-g) K := rest ▸ side
  have room := repeat_middle (L:=m) side' neutral j (by simp; omega)
  have grown : Aug a (b+j*b) c g 0 J (K+j*m) := by simpa only [Nat.mul_zero,Nat.add_zero,rest] using room
  have top : Aug a (b+j*b) ((e+(j+1)*c)+c) (K+j*m+g) 0 m 0 := by
    have z := split_third (γ:=0) (r₁:=K+j*m) (r₂:=g)
      (by simpa only [Nat.zero_add] using core) (by simpa only [Nat.zero_add] using grown)
    simpa only [sum] using z
  have flat := repeat_third (L:=m) cap neutral (j+1) (by simp)
  have flat' : Aug a b (e+(j+1)*c) 0 0 (l+(j+1)*m) (g+J) := by
    simpa only [sum,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using flat
  have base : Aug a b (c+e) g 0 (J+l) J := by
    apply split_third (a:=a) (b:=b) (c₁:=c) (c₂:=e) (γ:=J) (r₁:=g) (r₂:=0)
      (α₁:=0) (α₂:=0) (β₁:=J) (β₂:=l)
    · simpa only [Nat.add_zero,lower] using extend_fibre side
    · simpa only [show J+g=m by omega] using cap
  have base' : Aug a b (c+e) g 0 (J+l) (m-g) := rest ▸ base
  have gl := repeat_third (L:=m) base' neutral j (by simp;omega)
  have order : c+e+j*c=e+(j+1)*c := by rw [Nat.succ_mul];omega
  have lowerClosed : Aug a b (e+(j+1)*c) g 0 (J+l+j*m) J := by
    simpa only [order,Nat.mul_zero,Nat.add_zero,rest] using gl
  have openPair := split_third (γ:=g) (r₁:=0) (r₂:=J) flat' (by simpa using corner)
  have closedPair := split_third (γ:=0) (r₁:=g) (r₂:=J)
    (by simpa only [Nat.zero_add] using lowerClosed) (by simpa only [Nat.zero_add] using corner)
  have payO : l+(j+1)*m+p=g+(K+j*m+g) := by rw [Nat.succ_mul];omega
  have payC : J+l+j*m+p=0+(K+j*m+g) := by omega
  rw [payO,Nat.zero_add] at openPair
  rw [payC,sum] at closedPair
  have oc := split_second (β:=g) (r₁:=K+j*m+g) (r₂:=J) (by simpa [sum] using top) openPair
  have cc := split_second (β:=0) (r₁:=K+j*m+g) (r₂:=m) (by simpa only [Nat.zero_add] using top) closedPair
  have bb : b+j*b+b=b+(j+1)*b := by rw [Nat.succ_mul];omega
  have cv : e+(j+1)*c+c=e+(j+2)*c := by rw [show j+2=j+1+1 by omega,Nat.succ_mul (j+1)];omega
  have markO : K+j*m+g+J=K+(j+1)*m := by rw [Nat.succ_mul];omega
  have markC : K+j*m+g+m=K+(j+1)*m+g := by rw [Nat.succ_mul];omega
  exact ⟨by simpa only [bb,cv,markO,Nat.zero_add] using oc,
    by simpa only [bb,cv,markC,Nat.zero_add] using cc⟩

/-- Five fixed augmented blocks, including the initial core, control
ordinary spanning for every subsequent period. -/
theorem all_scales {a b c e l p g K J m base : ℕ} (sum : g+J=m) (lower : K+1=J)
    (capCost : l+p+1=g) (neutral : Aug a b c 0 0 m m) (cap : Aug a b e 0 0 l m)
    (side : Aug a b c g 0 J K) (corner : Aug a b c J 0 p g)
    (seed : Aug a (b+base*b) (e+(base+1)*c) (K+base*m) 0 g g) (k : ℕ) :
    Aug a (b+(base+k+1)*b) (e+(base+k+2)*c) (K+(base+k+1)*m+g) 0 0 0 := by
  have inductiveCore (i : ℕ) : Aug a (b+(base+i)*b) (e+(base+i+1)*c) (K+(base+i)*m) 0 g g := by
    induction i with
    | zero => simpa only [Nat.add_zero] using seed
    | succ i ih => exact (step sum lower capCost neutral cap side corner (base+i) ih).1
  exact (step sum lower capCost neutral cap side corner (base+k) (inductiveCore k)).2

end CriticalRectangleTransfer

namespace CriticalShiftedDimensions

open Arxiv.«0805.3777» CriticalAugmented CriticalFourGap

/-- Middle and third dimension increments per period. -/
def width (s : ℕ) := (s+2)*(s+3)
def depth (s : ℕ) := (s+2)*width s
/-- Ordinary marks per period and the final third-axis cap. -/
def marks (s : ℕ) := (s+4)*(s+2)^2
def tail (s : ℕ) := s*(s+3)+1
/-- Third fibres in the side tile, one fewer than the ordinary marks in the corner. -/
def sideFibres (s : ℕ) := s*(s*(s+7)+15)+9
def capFibres (s : ℕ) := s*(s+4)+2

private theorem sum_marks (s : ℕ) : width s+(sideFibres s+1)=marks s := by
  unfold width sideFibres marks
  ring

private theorem sum_cap (s : ℕ) : capFibres s+(s+3)+1=width s := by
  unfold capFibres width
  ring

/-- A simplex frame gives both point-free tiles in every dimension. -/
theorem neutral_and_cap (s : ℕ) :
    Aug (s+4) (width s) (depth s) 0 0 (marks s) (marks s) ∧
    Aug (s+4) (width s) (tail s) 0 0 (capFibres s) (marks s) := by
  have small : Aug (s+4) (width s) (s+3) 0 0 (s+4) (marks s) :=
    CriticalBoundaryRay.simplex_room (s+2) (by omega)
  have empty : Aug (s+4) (width s) 0 0 0 0 (marks s) :=
    swap_last_two (empty_middle (s+4) (width s) 0 0 (marks s) 0)
  have line : Aug (s+4) (width s) 1 0 0 2 (marks s) := by
    apply third_leaf
    simp only [Nat.sub_zero,show s+4-2=s+2 by omega]
    unfold width marks
    ring_nf
    omega
  have plane := repeat_third (L:=marks s) empty small ((s+2)^2) (by simp)
  have capped := repeat_third (L:=marks s) line small s (by simp)
  have d : (s+2)^2*(s+3)=depth s := by unfold depth width;ring
  have m : (s+2)^2*(s+4)=marks s := by unfold marks;ring
  have c : 1+s*(s+3)=tail s := Nat.add_comm _ _
  have f : 2+s*(s+4)=capFibres s := Nat.add_comm _ _
  exact ⟨by simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,d,m] using plane,
    by simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,c,f] using capped⟩

/-- The dimension count at the shifted endpoint loses one ordinary mark. -/
theorem count (s d : ℕ) (positive : 1≤d) :
    (s+4)*(width s*d)*(depth s*d+tail s) ⌈/⌉
      (s+4+width s*d+(depth s*d+tail s)-2)=marks s*d-1 := by
  obtain ⟨k,rfl⟩ : ∃ k,d=k+1 := ⟨d-1,by omega⟩
  let R:=sideFibres s+width s+k*marks s
  let D:=s+2+width s*(k+1)+(depth s*(k+1)+tail s)
  let V:=(s+4)*(width s*(k+1))*(depth s*(k+1)+tail s)
  let slack:=(s+3)*((s+2)*k+1)
  have exactRank : marks s*(k+1)-1=R := by
    have e : marks s*(k+1)=R+1 := by
      dsimp [R]
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (marks s) k]
      have sm := sum_marks s
      omega
    omega
  have denEq : s+4+width s*(k+1)+(depth s*(k+1)+tail s)-2=D := by dsimp [D];omega
  rw [denEq,exactRank]
  change V ⌈/⌉ D=R
  have den : 0<D := by dsimp [D];omega
  have pos : 1≤R := by dsimp [R,sideFibres];omega
  have volume : D*R=V+slack := by
    dsimp [D,R,V,slack,marks,depth,width,tail,sideFibres]
    ring
  have leftover : slack<D := by
    dsimp [slack,D,depth,width,tail]
    ring_nf
    omega
  have part := congrArg (D*·) (Nat.sub_add_cancel pos)
  rw [Nat.mul_add,Nat.mul_one] at part
  apply Nat.le_antisymm
  · exact (ceilDiv_le_iff_le_mul den).mpr (by omega)
  · by_contra! h
    have low := (ceilDiv_le_iff_le_mul den).mp (show V ⌈/⌉ D≤R-1 by omega)
    omega

/-- For fixed s, the three explicit tangent spaces suffice for every
d at least s+4. No endpoint indexed by d occurs in the hypotheses. -/
theorem shifted_rank_of_three (s : ℕ)
    (side : Aug (s+4) (width s) (depth s) (width s) 0 (sideFibres s+1) (sideFibres s))
    (corner : Aug (s+4) (width s) (depth s) (sideFibres s+1) 0 (s+3) (width s))
    (core : Aug (s+4) (width s+(s+2)*width s) (tail s+(s+3)*depth s)
      (sideFibres s+(s+2)*marks s) 0 (width s) (width s))
    (d : ℕ) (hd : s+4≤d) :
    IsGenericRank [s+4,width s*d,depth s*d+tail s] (marks s*d-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,d=s+4+k := ⟨d-(s+4),by omega⟩
  obtain ⟨neutral,cap⟩ := neutral_and_cap s
  have h := CriticalRectangleTransfer.all_scales (base:=s+2) (sum_marks s) rfl (sum_cap s)
    neutral cap side corner core k
  have B : width s+(s+2+k+1)*width s=width s*(s+4+k) := by ring
  have C : tail s+(s+2+k+2)*depth s=depth s*(s+4+k)+tail s := by ring
  have R : sideFibres s+(s+2+k+1)*marks s+width s=marks s*(s+4+k)-1 := by
    have z : sideFibres s+(s+2+k+1)*marks s+width s+1=marks s*(s+4+k) := by
      calc
        _=(s+2+k+1)*marks s+(width s+(sideFibres s+1)) := by ring
        _=_ := by rw [sum_marks];ring
    omega
  rw [B,C,R] at h
  apply CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega)
  · unfold width
    ring_nf
    omega
  · unfold depth width tail
    ring_nf
    omega
  · exact (count s (s+4+k) (by omega)).symm
  · exact zero_iff_spans.mp h

end CriticalShiftedDimensions

namespace CriticalShiftedTiles

open CriticalAugmented CriticalFourGap CriticalShiftedDimensions

/-- An additional first-axis coordinate is covered by one scalar matrix leaf
with k last-axis fibres. -/
theorem all_squares (a k : ℕ) (ha : 3≤a) (hk : 0<k) :
    Aug a k k 0 0 (k+1) ((a-1)*k-1) := by
  obtain ⟨s,rfl⟩ : ∃ s,a=s+3 := ⟨a-3,by omega⟩
  clear ha
  induction s with
  | zero => exact three_neutral k hk
  | succ s ih =>
    have unit : Aug 1 k k 0 (0+0) 0 k := matrix_leaf (by simp)
    have base : Aug (s+3) k k 0 (0+0) (k+1) ((s+3-1)*k-1) := ih
    have h:=split_first (α:=0) (r₁:=0) (r₂:=0) base unit
    have pos : 0<(s+2)*k := Nat.mul_pos (by omega) hk
    have identity : (s+2)*k+k=(s+3)*k := by ring
    simpa only [Nat.add_zero,show s+3-1=s+2 by omega,
      show s+1+3-1=s+3 by omega,
      show (s+2)*k-1+k=(s+3)*k-1 by omega] using h

private theorem square (s k : ℕ) :
    Aug (s+4) (k+1) (k+1) 0 0 (k+2) ((s+3)*k+(s+2)) := by
  have identity : (s+3)*(k+1)=((s+3)*k+(s+2))+1 := by ring
  simpa only [show s+4-1=s+3 by omega,identity,Nat.add_sub_cancel] using
    all_squares (s+4) (k+1) (by omega) (by omega)

/-- Repeat the Cauchy square on the middle side. -/
private theorem pure_copies (s k p : ℕ) :
    Aug (s+4) (p*(k+1)) (k+1) 0 0 (k+2) (p*((s+3)*k+(s+2))) := by
  have empty : Aug (s+4) 0 (k+1) 0 0 (k+2-0) 0 := empty_middle _ _ _ _ _ _
  have tile : Aug (s+4) (k+1) (k+1) 0 0 (k+2-0) ((s+3)*k+(s+2)) := square s k
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] using
    repeat_middle empty tile p (by simp)

theorem pure (s : ℕ) : Aug (s+4) (width s) (s+2) 0 0 (s+3) (marks s-1) := by
  have dim : (s+3)*(s+1+1)=width s := by unfold width;ring
  have cap : (s+3)*((s+3)*(s+1)+(s+2))+1=marks s := by unfold marks;ring
  have fibres : (s+3)*((s+3)*(s+1)+(s+2))=marks s-1 := by omega
  simpa only [dim,fibres] using pure_copies s (s+1) (s+3)

/-- A (2n)-column block with n+1 ordinary points and n middle-axis fibres. -/
theorem marked (s : ℕ) :
    Aug (s+4) (width s) (2*(s+2)) (s+3) 0 (s+2) (marks s-1-(s+3)) := by
  let n:=s+2
  let w:=n*(s+1)
  let L:=n*((s+3)*s+(s+2))
  let rightF:=s*(s*(s+6)+9)+1
  let leftF:=(s+3)*(2*s+3)+(s+2)
  have wsize : w-1=s^2+3*s+1 := by
    have eq : w=(s^2+3*s+1)+1 := by dsimp only [w,n];ring
    omega
  have leafCost : (s+4-1)*(w-1)+1=L := by
    rw [show s+4-1=s+3 by omega,wsize]
    dsimp only [L,n]
    ring
  have pureStart : Aug (s+4) w (s+1) 0 0 n (L-0) := pure_copies s s n
  have matrix : Aug (s+4) w 1 1 0 0 (L-1) := by
    apply third_leaf
    simp only [Nat.sub_zero]
    omega
  have rf : rightF+(s+3)=L := by dsimp only [rightF,L,n];ring
  have right : Aug (s+4) w (2*n) (s+3) 0 (n+0) rightF := by
    have all := repeat_third pureStart matrix (s+3) (by simp only [Nat.mul_one,Nat.zero_add];omega)
    simpa only [Nat.mul_one,Nat.zero_add,Nat.mul_zero,Nat.add_zero,
      show s+1+(s+3)=2*n by dsimp only [n];omega,
      show L-(s+3)=rightF by omega] using all
  have big : Aug (s+4) (2*n) (2*n) 0 0 (n+(s+3)) leftF := by
    simpa only [show 2*s+3+1=2*n by dsimp only [n];omega,
      show 2*s+3+2=n+(s+3) by dsimp only [n];omega,leftF] using square s (2*s+3)
  have dims : 2*n+w=width s := by dsimp only [n,w,width];ring
  have fsum : leftF+rightF+(s+3)+1=marks s := by dsimp only [leftF,rightF,marks];ring
  have all:=split_second (β:=n) (r₁:=0) (r₂:=s+3) big right
  simpa only [Nat.zero_add,dims,show leftF+rightF=marks s-1-(s+3) by omega,n] using all

theorem side (s : ℕ) :
    Aug (s+4) (width s) (depth s) (width s) 0 (sideFibres s+1) (sideFibres s) := by
  let n:=s+2
  let p:=n*(s+1)
  let L:=marks s-1
  have accounting : sideFibres s+width s+1=marks s := by unfold sideFibres width marks;ring
  have empty : Aug (s+4) (width s) 0 0 0 0 (L-0) := swap_last_two (empty_middle _ _ _ _ _ _)
  have light : Aug (s+4) (width s) n 0 0 (s+3) (L-0) := pure s
  have start : Aug (s+4) (width s) (p*n) 0 0 (p*(s+3)) (L-0) := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] using repeat_third empty light p (by simp)
  have block : Aug (s+4) (width s) (2*n) (s+3) 0 n (L-(s+3)) := marked s
  have points : n*(s+3)=width s := rfl
  have axes : p*n+n*(2*n)=depth s := by unfold depth width;dsimp only [p,n];ring
  have middle : p*(s+3)+n*n=sideFibres s+1 := by unfold sideFibres;dsimp only [p,n];ring
  have outcome:=repeat_third start block n (by dsimp only [L];rw [points];omega)
  simpa only [Nat.zero_add,points,axes,middle,show L-width s=sideFibres s by dsimp only [L];omega] using outcome

theorem corner (s : ℕ) :
    Aug (s+4) (width s) (depth s) (sideFibres s+1) 0 (s+3) (width s) := by
  let J:=sideFibres s+1
  have accounting : J+width s=marks s := by dsimp only [J,sideFibres,width,marks];ring
  have positive : 1 ≤ marks s := by dsimp only [J] at accounting;omega
  have start : Aug (s+4) (width s) (s+2) 0 0 (s+3) (marks s-0) := by
    have p : Aug (s+4) (width s) (s+2) 0 0 ((s+3)+0) (marks s-1) := pure s
    have spare : Aug (s+4) 0 (s+2) 0 0 ((s+3)+0) 1 := empty_middle _ _ _ _ _ _
    simpa only [Nat.add_zero,Nat.sub_zero,Nat.sub_add_cancel positive] using
      split_second (β:=s+3) (r₁:=0) (r₂:=0) p spare
  have wDec : width s-1=s^2+5*s+5 := by
    have eq : width s=(s^2+5*s+5)+1 := by unfold width;ring
    omega
  have cap : (s+4-1)*(width s-1)+1=marks s := by
    rw [show s+4-1=s+3 by omega,wDec]
    unfold marks
    ring
  have matrix : Aug (s+4) (width s) 1 1 0 0 (marks s-1) := by
    apply third_leaf
    simp only [Nat.sub_zero]
    omega
  have shape : (s+2)+J=depth s := by dsimp only [J,sideFibres,depth,width];ring
  have full := repeat_third start matrix J (by simp only [Nat.mul_one,Nat.zero_add];omega)
  simpa only [Nat.mul_one,Nat.zero_add,Nat.mul_zero,Nat.add_zero,shape,
    show marks s-J=width s by omega,J] using full

end CriticalShiftedTiles

namespace CriticalShiftedDimensions

open CriticalAugmented Arxiv.«0805.3777»

/-- A single fixed augmented core per first-axis dimension settles all shifted
simplex ranks in the range d≥s+4. -/
theorem shifted_rank_of_core (s : ℕ)
    (core : Aug (s+4) (width s+(s+2)*width s) (tail s+(s+3)*depth s)
      (sideFibres s+(s+2)*marks s) 0 (width s) (width s))
    (d : ℕ) (hd : s+4≤d) :
    IsGenericRank [s+4,width s*d,depth s*d+tail s] (marks s*d-1) :=
  shifted_rank_of_three s (CriticalShiftedTiles.side s) (CriticalShiftedTiles.corner s) core d hd

end CriticalShiftedDimensions

namespace CriticalShiftedDimensions

open Arxiv.«0805.3777» CriticalAugmented CriticalFourGap

/-- The middle dimension of the finite core. -/
def baseWidth (s : ℕ) := width s+(s+2)*width s

/-- The number of ordinary marks in the shorter near-square block. -/
def shorterMarks (s : ℕ) := s*(s*(s+9)+24)+19

/-- Number of third-axis fibres plus ordinary marks before a third-axis split. -/
def outerCount (s : ℕ) := sideFibres s+(s+2)*marks s+width s

/-- With n=s+2, the two packs use n²+1 independent relations each. There
are n-1 copies of the longer pack and one copy of the shorter one. -/
theorem core_of_near_squares (s : ℕ)
    (longer : Aug (s+4) (baseWidth s) (baseWidth s+s+1) (shorterMarks s+(s+3))
      0 (s+2) (outerCount s-(shorterMarks s+(s+3))))
    (shorter : Aug (s+4) (baseWidth s) (baseWidth s+s) (shorterMarks s)
      0 (2*(s+2)) (outerCount s-shorterMarks s)) :
    Aug (s+4) (width s+(s+2)*width s) (tail s+(s+3)*depth s)
      (sideFibres s+(s+2)*marks s) 0 (width s) (width s) := by
  have ordinary : shorterMarks s+(s+1)*(shorterMarks s+(s+3))=sideFibres s+(s+2)*marks s := by
    unfold shorterMarks sideFibres marks
    ring
  have paid : shorterMarks s+(s+1)*(shorterMarks s+(s+3))≤outerCount s := by
    rw [ordinary]
    unfold outerCount
    omega
  have tall : (baseWidth s+s)+(s+1)*(baseWidth s+s+1)=tail s+(s+3)*depth s := by
    unfold baseWidth tail depth width
    ring
  have middle : 2*(s+2)+(s+1)*(s+2)=width s := by unfold width;ring
  have last : outerCount s-(sideFibres s+(s+2)*marks s)=width s := by
    unfold outerCount
    omega
  have joined := repeat_third shorter longer (s+1) paid
  change Aug (s+4) (baseWidth s) (tail s+(s+3)*depth s) (sideFibres s+(s+2)*marks s) 0 (width s) (width s)
  simpa only [tall,ordinary,middle,last] using joined

theorem shifted_rank_of_near_squares (s : ℕ)
    (longer : Aug (s+4) (baseWidth s) (baseWidth s+s+1) (shorterMarks s+(s+3))
      0 (s+2) (outerCount s-(shorterMarks s+(s+3))))
    (shorter : Aug (s+4) (baseWidth s) (baseWidth s+s) (shorterMarks s)
      0 (2*(s+2)) (outerCount s-shorterMarks s))
    (d : ℕ) (hd : s+4≤d) :
    IsGenericRank [s+4,width s*d,depth s*d+tail s] (marks s*d-1) :=
  shifted_rank_of_core s (core_of_near_squares s longer shorter) d hd

end CriticalShiftedDimensions

namespace ShiftedFirstCopy

namespace LastSliceBatch

/-- The stacked linear equations consist of all sampled-product conditions,
the two contractions at each marked point, and the unweighted sum of the tuple. -/
theorem stack_injective_iff {K A B S G : Type*} [Field K] [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (label : G → S) (x : S → A → K) (y : S → B → K)
    (M : Matrix ((G × (S ⊕ (A ⊕ B))) ⊕ (A × B)) (G × (A × B)) K)
    (entry : ∀ row col, M row col = row.elim
      (fun ge => if col.1=ge.1 then ge.2.elim
        (fun s => x s col.2.1*y s col.2.2)
        (Sum.elim (fun i => if col.2.1=i then y (label ge.1) col.2.2 else 0)
          (fun j => if col.2.2=j then x (label ge.1) col.2.1 else 0)) else 0)
      (fun ij => if col.2=ij then 1 else 0)) :
    Function.Injective M.mulVec ↔
      ∀ H : G → A × B → K, (∀ g s, ∑ ij : A × B, (x s ij.1*y s ij.2)*H g ij=0) →
        (∀ g i, ∑ j, y (label g) j*H g (i,j)=0) →
        (∀ g j, ∑ i, x (label g) i*H g (i,j)=0) → (∑ g, H g)=0 → H=0 := by
  classical
  have outer (H : G → A × B → K) (g : G) (s : S) :
      M.mulVec (Function.uncurry H) (.inl (g,.inl s)) = ∑ ij, (x s ij.1*y s ij.2)*H g ij := by
    change (∑ z : G × (A × B), M (.inl (g,.inl s)) z*H z.1 z.2) = _
    rw [Fintype.sum_prod_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
  have row₁ (H : G → A × B → K) (g : G) (i : A) :
      M.mulVec (Function.uncurry H) (.inl (g,.inr (.inl i))) = ∑ j, y (label g) j*H g (i,j) := by
    change (∑ z : G × (A × B), M (.inl (g,.inr (.inl i))) z*H z.1 z.2) = _
    simp [Fintype.sum_prod_type,entry,ite_mul,Finset.sum_ite_eq']
  have col₁ (H : G → A × B → K) (g : G) (j : B) :
      M.mulVec (Function.uncurry H) (.inl (g,.inr (.inr j))) = ∑ i, x (label g) i*H g (i,j) := by
    change (∑ z : G × (A × B), M (.inl (g,.inr (.inr j))) z*H z.1 z.2) = _
    simp [Fintype.sum_prod_type,entry,ite_mul,Finset.sum_ite_eq']
  have total (H : G → A × B → K) (ij : A × B) :
      M.mulVec (Function.uncurry H) (.inr ij) = (∑ g, H g) ij := by
    change (∑ z : G × (A × B), M (.inr ij) z*H z.1 z.2) = _
    rw [Fintype.sum_prod_type]
    simp [entry,ite_mul,Finset.sum_apply,Finset.sum_ite_eq']
  constructor
  · intro inject H hp hx hy hz
    have ker : M.mulVec (Function.uncurry H)=0 := by
      funext z
      rcases z with ⟨g,s|i|j⟩|ij
      · exact (outer H g s).trans (hp g s)
      · exact (row₁ H g i).trans (hx g i)
      · exact (col₁ H g j).trans (hy g j)
      · exact (total H ij).trans (congrFun hz ij)
    have he := inject (ker.trans (Matrix.mulVec_zero M).symm)
    exact funext fun g => funext fun ij => congrFun he (g,ij)
  · intro hs
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H : G → A × B → K := Function.curry f
    have eq : M.mulVec (Function.uncurry H) = 0 := hf
    have van := hs H (fun g s => (outer H g s).symm.trans (congrFun eq _))
      (fun g i => (row₁ H g i).symm.trans (congrFun eq _))
      (fun g j => (col₁ H g j).symm.trans (congrFun eq _))
      (funext fun ij => (total H ij).symm.trans (congrFun eq _))
    exact funext fun z => congrFun (congrFun van z.1) z.2

end LastSliceBatch


namespace LastSliceBatch

/-- Any two ordered partial markings of the same finite set extend to a
permutation of the whole point set. -/
theorem permutation_of_markings {G S : Type*} [Fintype G] [Fintype S]
    (first second : G ↪ S) : ∃ e : S ≃ S, ∀ g, e (first g)=second g := by
  classical
  let F := Set.range first
  let T := Set.range second
  let inner : F ≃ T := first.toEquivRange.symm.trans second.toEquivRange
  let outer : (Fᶜ : Set S) ≃ (Tᶜ : Set S) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,Fintype.card_congr inner])
  let e := (Equiv.Set.sumCompl F).symm.trans ((Equiv.sumCongr inner outer).trans (Equiv.Set.sumCompl T))
  refine ⟨e,fun g => ?_⟩
  have mem : first g ∈ F := ⟨g,rfl⟩
  dsimp only [e,Equiv.trans_apply]
  rw [Equiv.Set.sumCompl_symm_apply_of_mem mem]
  change ((second.toEquivRange (first.toEquivRange.symm (first.toEquivRange g)) : T) : S) = second g
  rw [Equiv.symm_apply_apply]
  rfl

end LastSliceBatch

namespace LastSliceBatch

open MvPolynomial

/-- One independent ordered marking gives common complex factors that work for
every ordered marking of the same size. All use the same sampled outer products. -/
theorem common_markings {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    (first : Q ↪ P) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ e : Q ↪ P, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := (Q × (P ⊕ (A ⊕ B))) ⊕ (A × B)
  let Col := Q × (A × B)
  let M (e : Q ↪ P) : Matrix Row Col (MvPolynomial V ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)
  let D (x : P → A → ℂ) (y : P → B → ℂ) (e : Q ↪ P) : Prop := ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0
  have action (e : Q ↪ P) (p : V → ℂ) : Function.Injective ((M e).map (eval p)).mulVec ↔
      D (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j)) e := by
    apply stack_injective_iff e (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j))
    intro row col
    change eval p (M e row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [M,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [M,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [M,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [M,he]
  obtain ⟨x₀,y₀,h₀⟩ := one
  have each (e : Q ↪ P) : ∃ p : V → ℂ, Function.Injective ((M e).map (eval p)).mulVec := by
    obtain ⟨σ,hσ⟩ := permutation_of_markings e first
    let p (z : V) := z.2.elim (x₀ (σ z.1)) (y₀ (σ z.1))
    refine ⟨p,(action e p).mpr ?_⟩
    intro H outer row col
    apply h₀ H
    · intro t s
      obtain ⟨s,rfl⟩ := σ.surjective s
      exact outer t s
    · simpa only [p,Sum.elim_inr,hσ] using row
    · simpa only [p,Sum.elim_inl,hσ] using col
  obtain ⟨p,hp⟩ := _root_.FriedlandPeriodCore.LastSliceBatch.common_injective (U:=fun _ : Q ↪ P => Row) (W:=fun _ => Col) M each
  exact ⟨fun s i => p (s,.inl i),fun s j => p (s,.inr j),fun e => (action e p).mp (hp e)⟩

end LastSliceBatch

namespace LastSliceTwo

/-- Two marked labels per group have the same moment-curve vector in the last column.
Their coordinates in the old columns distinguish the two types. For both types the
third entry in the last column determines the full normal. -/
lemma exists_two_formulas (A B : ℕ) :
    ∃ x : (Fin B × (Fin 2 ⊕ Fin A)) → (Fin 3 ⊕ Fin A) → ℂ,
    ∃ y : (Fin B × (Fin 2 ⊕ Fin A)) → Option (Fin B) → ℂ,
    ∀ (i : Fin B) (v : Fin 2) (H : (Fin 3 ⊕ Fin A) × Option (Fin B) → ℂ),
      (∀ t, ∑ ij, (x t ij.1*y t ij.2)*H ij=0) →
      (∀ u, ∑ k, y (i,.inl v) k*H (u,k)=0) →
      (∀ k, ∑ u, x (i,.inl v) u*H (u,k)=0) →
      let s := H (.inl 2,none)
      (∀ u : Fin 3 ⊕ Fin A, H (u,none) = s * u.elim ![(i.val:ℂ)^2,-2*(i.val:ℂ),1]
        (fun l => (i.val:ℂ)^(l.val+3))) ∧
      (∀ j, H (.inl 2,some j) = if v=0 then (if i=j then -s else s) else 0) ∧ (s=0 → H=0) := by
  let lam : Fin 2 ⊕ Fin A → ℂ := Sum.elim (fun v => if v=0 then 1 else 0) (fun _ => 2)
  let x (p : Fin B × (Fin 2 ⊕ Fin A)) : (Fin 3 ⊕ Fin A) → ℂ :=
    match p.2 with
    | .inl v => Sum.elim (if v=0 then ![1,(p.1.val:ℂ),(p.1.val:ℂ)^2] else ![0,1,2*(p.1.val:ℂ)]) 0
    | .inr l => Sum.elim ![0,0,-(p.1.val:ℂ)^(l.val+3)] (fun u => if u=l then 1 else 0)
  let y (p : Fin B × (Fin 2 ⊕ Fin A)) : Option (Fin B) → ℂ := fun
    | none => lam p.2
    | some j => if j=p.1 then 1 else 0
  have second_action (p : Fin B × (Fin 2 ⊕ Fin A)) (w : Option (Fin B) → ℂ) :
      (∑ k, y p k*w k) = lam p.2*w none + w (some p.1) := by
    rw [Fintype.sum_option]
    simp [y,ite_mul,Finset.sum_ite_eq']
  have product_action (p : Fin B × (Fin 2 ⊕ Fin A)) (H : (Fin 3 ⊕ Fin A) × Option (Fin B) → ℂ) :
      (∑ ij, (x p ij.1*y p ij.2)*H ij) = ∑ u, x p u*(lam p.2*H (u,none)+H (u,some p.1)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [← second_action p (fun k => H (u,k)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have first_action (j : Fin B) (w : (Fin 3 ⊕ Fin A) → ℂ) : (∑ u, x (j,.inl 0) u*w u) =
      w (.inl 0)+(j.val:ℂ)*w (.inl 1)+(j.val:ℂ)^2*w (.inl 2) := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_three,x,Matrix.cons_val_two]
  have slope_action (j : Fin B) (w : (Fin 3 ⊕ Fin A) → ℂ) : (∑ u, x (j,.inl 1) u*w u) =
      w (.inl 1)+2*(j.val:ℂ)*w (.inl 2) := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_three,x,Matrix.cons_val_two]
  have extra_action (j : Fin B) (l : Fin A) (w : (Fin 3 ⊕ Fin A) → ℂ) : (∑ u, x (j,.inr l) u*w u) =
      w (.inr l)-(j.val:ℂ)^(l.val+3)*w (.inl 2) := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_three,x,Matrix.cons_val_two,ite_mul,Finset.sum_ite_eq']
    ring
  refine ⟨x,y,?_⟩
  intro i v H prod row col s
  let I : ℂ := i.val
  have selected (u : Fin 3 ⊕ Fin A) : (if v=0 then (1:ℂ) else 0)*H (u,none)+H (u,some i)=0 :=
    (second_action (i,.inl v) (fun k => H (u,k))).symm.trans (row u)
  have Xarm (hv : v=0) (k : Option (Fin B)) : H (.inl 0,k)+I*H (.inl 1,k)+I^2*H (.inl 2,k)=0 := by
    subst v
    exact (first_action i (fun u => H (u,k))).symm.trans (col k)
  have Darm (hv : v≠0) (k : Option (Fin B)) : H (.inl 1,k)+2*I*H (.inl 2,k)=0 := by
    have hv' : v=1 := by fin_cases v <;> simp_all
    subst v
    exact (slope_action i (fun u => H (u,k))).symm.trans (col k)
  have anchor (j : Fin B) : (H (.inl 0,none)+H (.inl 0,some j)) +
      (j.val:ℂ)*(H (.inl 1,none)+H (.inl 1,some j)) +
      (j.val:ℂ)^2*(H (.inl 2,none)+H (.inl 2,some j))=0 := by
    apply (first_action j (fun u => H (u,none)+H (u,some j))).symm.trans
    simpa only [lam,Sum.elim_inl,if_true,one_mul] using (product_action (j,.inl 0) H).symm.trans (prod (j,.inl 0))
  have slope (j : Fin B) : H (.inl 1,some j)+2*(j.val:ℂ)*H (.inl 2,some j)=0 := by
    apply (slope_action j (fun u => H (u,some j))).symm.trans
    simpa [lam] using (product_action (j,.inl 1) H).symm.trans (prod (j,.inl 1))
  have extra (j : Fin B) (l : Fin A) : (2*H (.inr l,none)+H (.inr l,some j)) -
      (j.val:ℂ)^(l.val+3)*(2*H (.inl 2,none)+H (.inl 2,some j))=0 := by
    apply (extra_action j l (fun u => 2*H (u,none)+H (u,some j))).symm.trans
    simpa only [lam,Sum.elim_inr] using (product_action (j,.inr l) H).symm.trans (prod (j,.inr l))
  have lastSlope : H (.inl 1,none)+2*I*s=0 := by
    by_cases hv : v=0
    · have u := selected (.inl 1)
      have w := selected (.inl 2)
      simp only [if_pos hv,one_mul] at u w
      dsimp only [I,s]
      linear_combination u + 2*(i.val:ℂ)*w - slope i
    · exact Darm hv none
  have lastPoint : H (.inl 0,none)+I*H (.inl 1,none)+I^2*s=0 := by
    by_cases hv : v=0
    · exact Xarm hv none
    · have zero (u : Fin 3 ⊕ Fin A) : H (u,some i)=0 := by simpa only [if_neg hv,zero_mul,zero_add] using selected u
      simpa only [zero,add_zero] using anchor i
  have last₁ : H (.inl 1,none) = -2*I*s := by linear_combination lastSlope
  have last₀ : H (.inl 0,none) = I^2*s := by linear_combination lastPoint - I*lastSlope
  have lastExtra (l : Fin A) : H (.inr l,none) = I^(l.val+3)*s := by
    have a := selected (.inr l)
    have b := selected (.inl 2)
    dsimp only [I,s]
    by_cases hv : v=0
    · simp only [if_pos hv,one_mul] at a b
      linear_combination extra i l - a + (i.val:ℂ)^(l.val+3)*b
    · simp only [if_neg hv,zero_mul,zero_add] at a b
      linear_combination (extra i l - a + (i.val:ℂ)^(l.val+3)*b)/2
  have atLast (u : Fin 3 ⊕ Fin A) : H (u,none) = s*u.elim ![(i.val:ℂ)^2,-2*(i.val:ℂ),1]
      (fun l => (i.val:ℂ)^(l.val+3)) := by
    rcases u with k|l
    · fin_cases k
      · change H (.inl (0:Fin 3),none)=s*I^2
        rw [last₀,mul_comm]
      · change H (.inl (1:Fin 3),none)=s*(-2*I)
        rw [last₁,mul_comm]
      · change s=s*1
        rw [mul_one]
    · change H (.inr l,none)=s*I^(l.val+3)
      rw [lastExtra,mul_comm]
  have old₁ (j : Fin B) : H (.inl 1,some j) = -2*(j.val:ℂ)*H (.inl 2,some j) := by
    linear_combination slope j
  have old₀ (j : Fin B) : H (.inl 0,some j) = (j.val:ℂ)^2*H (.inl 2,some j) -
      (H (.inl 0,none)+(j.val:ℂ)*H (.inl 1,none)+(j.val:ℂ)^2*s) := by
    dsimp only [s]
    linear_combination anchor j - (j.val:ℂ)*slope j
  have signs (j : Fin B) : H (.inl 2,some j) = if v=0 then (if i=j then -s else s) else 0 := by
    have diff (h : i≠j) : (j.val:ℂ) ≠ I := by
      intro eq
      apply h
      apply Fin.ext
      dsimp only [I] at eq
      exact_mod_cast eq.symm
    by_cases hv : v=0
    · rw [if_pos hv]
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]
        have u := selected (.inl 2)
        simp only [if_pos hv,one_mul] at u
        dsimp only [s]
        linear_combination u
      · rw [if_neg h]
        have fact : ((j.val:ℂ)-I)^2*(s-H (.inl 2,some j))=0 := by
          have hy := Xarm hv (some j)
          rw [old₀,old₁,last₀,last₁] at hy
          linear_combination -hy
        exact (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (diff h))))).symm
    · rw [if_neg hv]
      by_cases h : i=j
      · subst j
        simpa only [if_neg hv,zero_mul,zero_add] using selected (.inl 2)
      · have fact : (2*(I-(j.val:ℂ)))*H (.inl 2,some j)=0 := by
          linear_combination Darm hv (some j) - slope j
        exact (mul_eq_zero.mp fact).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm (diff h))))
  refine ⟨atLast,signs,?_⟩
  intro hs
  have lastZ (u : Fin 3 ⊕ Fin A) : H (u,none)=0 := by simpa only [hs,zero_mul] using atLast u
  have oldZ (j : Fin B) (u : Fin 3 ⊕ Fin A) : H (u,some j)=0 := by
    have z₂ : H (.inl 2,some j)=0 := by simpa only [hs,neg_zero,ite_self] using signs j
    rcases u with k|l
    · fin_cases k
      · change H (.inl (0 : Fin 3),some j)=0
        simpa only [z₂,lastZ,hs,mul_zero,add_zero,sub_zero] using old₀ j
      · change H (.inl (1 : Fin 3),some j)=0
        simpa only [z₂,mul_zero] using old₁ j
      · exact z₂
    · simpa only [lastZ,z₂,mul_zero,zero_add,add_zero,sub_zero] using extra j l
  funext ⟨u,k⟩
  cases k with
  | none => exact lastZ u
  | some j => exact oldZ j u

end LastSliceTwo

namespace LastSliceTwo

/-- Each signed row sum is the same total minus twice the coefficient at that row. -/
theorem signed_coefficients {B : ℕ} (hB : B ≠ 2) (s : Fin B → ℂ)
    (h : ∀ i, (∑ j, if j=i then -s j else s j)=0) : s=0 := by
  classical
  let T := ∑ j,s j
  have he (i : Fin B) : T = 2*s i := by
    have hrow : (∑ j, if j=i then -s j else s j)=T-2*s i := by
      calc
        _ = ∑ j, (s j-(if j=i then 2*s j else 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j=i <;> simp [hji]
          ring
        _ = T-2*s i := by rw [Finset.sum_sub_distrib]; simp [T,Finset.sum_ite_eq']
    exact sub_eq_zero.mp (hrow.symm.trans (h i))
  have hall : (B : ℂ)*T=2*T := by
    calc
      _ = ∑ _ : Fin B,T := by simp
      _ = ∑ j,2*s j := Finset.sum_congr rfl fun j _ => he j
      _ = _ := (Finset.mul_sum ..).symm
  have hne : (B : ℂ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast hB)
  have hz : T=0 := (mul_eq_zero.mp (show ((B : ℂ)-2)*T=0 by linear_combination hall)).resolve_left hne
  funext i
  have hi := he i
  rw [hz] at hi
  change s i=0
  linear_combination -hi/2

/-- The initial three coordinates encode the quadratic, linear and constant moments;
the remaining coordinates supply the powers of degree three and above. -/
theorem moment_coefficients {A m : ℕ} (hm : m≤A+3) (t : Fin m → ℂ) (hit : Function.Injective t)
    (q : Fin m → ℂ) (h : ∀ u : Fin 3 ⊕ Fin A, (∑ j, q j*u.elim ![(t j)^2,-2*(t j),1]
      (fun l => (t j)^(l.val+3)))=0) : q=0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hit
  intro k
  by_cases h₀ : k.val=0
  · simpa [h₀,Matrix.cons_val_two] using h (.inl 2)
  by_cases h₁ : k.val=1
  · simp only [h₁,pow_one]
    have he : (∑ j,q j*t j)*(-2)=0 := by
      calc
        _ = ∑ j,q j*(-2*(t j)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by simpa using h (.inl 1)
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  by_cases h₂ : k.val=2
  · simpa only [h₂,Sum.elim_inl,Matrix.cons_val_zero] using h (.inl 0)
  let l : Fin A := ⟨k.val-3,by omega⟩
  have hl : l.val+3=k.val := by dsimp only [l]; omega
  simpa only [Sum.elim_inr,hl] using h (.inr l)

theorem tagged_coefficients {A B : ℕ} (hB : B ≠ 2) (s : Fin B → ℂ) (q : Fin (min (A+3) B) → ℂ) :
    let h (j : Fin B) (u : Fin 3 ⊕ Fin A) : ℂ := u.elim ![(j.val : ℂ)^2,-2*(j.val : ℂ),1] (fun l => (j.val : ℂ)^(l.val+3))
    (∀ i, (∑ j, if j=i then -s j else s j)=0) →
    (∀ u, (∑ j, s j*h j u) + (∑ k, q k*h (k.castLE (Nat.min_le_right _ _)) u)=0) → s=0 ∧ q=0 := by
  intro h hs hq
  have hzero := signed_coefficients hB s hs
  refine ⟨hzero,?_⟩
  exact moment_coefficients (A:=A) (Nat.min_le_left (A+3) B) (fun j => (j.val : ℂ))
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) q (fun u => by
      simpa only [h,hzero,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,Fin.val_castLE] using hq u)

end LastSliceTwo

namespace LastSliceTwo

/-- Mark all `B` first-tag samples and the initial `min (A+3) B` second-tag samples.
Their normal spaces form an internal direct sum. -/
lemma exists_large_batch (A B : ℕ) (hB : 3 ≤ B) :
    ∃ label : (Fin B ⊕ Fin (min (A+3) B)) ↪ (Fin B × (Fin 2 ⊕ Fin A)),
    ∃ x : (Fin B × (Fin 2 ⊕ Fin A)) → (Fin 3 ⊕ Fin A) → ℂ,
    ∃ y : (Fin B × (Fin 2 ⊕ Fin A)) → Option (Fin B) → ℂ,
    ∀ H : (Fin B ⊕ Fin (min (A+3) B)) → (Fin 3 ⊕ Fin A) × Option (Fin B) → ℂ,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (label t) j*H t (i,j))=0) →
      (∀ t j, (∑ i, x (label t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let k := min (A+3) B
  let inc (t : Fin k) := t.castLE (Nat.min_le_right (A+3) B)
  let label : (Fin B ⊕ Fin k) ↪ (Fin B × (Fin 2 ⊕ Fin A)) := {
    toFun := Sum.elim (fun i => (i,.inl 0)) (fun t => (inc t,.inl 1))
    inj' := by
      rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (congrArg Prod.fst he)
      · have ht : (0 : Fin 2)=1 := Sum.inl.inj (congrArg Prod.snd he)
        exact (zero_ne_one ht).elim
      · have ht : (1 : Fin 2)=0 := Sum.inl.inj (congrArg Prod.snd he)
        exact (one_ne_zero ht).elim
      · have hv : inc i=inc j := congrArg Prod.fst he
        exact congrArg Sum.inr (Fin.ext (congrArg (fun v : Fin B => v.val) hv)) }
  obtain ⟨x,y,formula⟩ := exists_two_formulas A B
  refine ⟨label,x,y,?_⟩
  intro H outer rows cols total
  let s (i : Fin B) := H (.inl i) (.inl 2,none)
  let q (i : Fin k) := H (.inr i) (.inl 2,none)
  let v (i : Fin B) (u : Fin 3 ⊕ Fin A) := u.elim ![(i.val : ℂ)^2,-2*(i.val : ℂ),1] (fun l => (i.val : ℂ)^(l.val+3))
  have first (i : Fin B) := formula i 0 (H (.inl i)) (outer (.inl i)) (rows (.inl i)) (cols (.inl i))
  have extra (i : Fin k) := formula (inc i) 1 (H (.inr i)) (outer (.inr i)) (rows (.inr i)) (cols (.inr i))
  have f₁ (i : Fin B) (u : Fin 3 ⊕ Fin A) : H (.inl i) (u,none) = s i*v i u := (first i).1 u
  have f₂ (i j : Fin B) : H (.inl i) (.inl 2,some j) = if i=j then -s i else s i := (first i).2.1 j
  have e₁ (i : Fin k) (u : Fin 3 ⊕ Fin A) : H (.inr i) (u,none) = q i * v (inc i) u := (extra i).1 u
  have e₂ (i : Fin k) (j : Fin B) : H (.inr i) (.inl 2,some j) = 0 := (extra i).2.1 j
  have signed (j : Fin B) : (∑ i, if i=j then -s i else s i)=0 := by
    have he := congrFun total (.inl 2,some j)
    simpa only [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,f₂,e₂,Finset.sum_const_zero,add_zero,Pi.zero_apply] using he
  have last (u : Fin 3 ⊕ Fin A) : (∑ i, s i*v i u) + (∑ j, q j*v (inc j) u)=0 := by
    have he := congrFun total (u,none)
    simpa only [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,f₁,e₁,Pi.zero_apply] using he
  obtain ⟨hs,hq⟩ := tagged_coefficients (A:=A) (by omega : B≠2) s q signed last
  funext t
  cases t with
  | inl i => exact (first i).2.2 (congrFun hs i)
  | inr i => exact (extra i).2.2 (congrFun hq i)

end LastSliceTwo

end ShiftedFirstCopy

namespace CriticalShiftedBatch

open ShiftedFirstCopy.LastSliceBatch

lemma restrict_marking {A B P Q T : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype T]
    (x : P → A → ℂ) (y : P → B → ℂ) (e : Q ↪ P) (f : T ↪ Q)
    (direct : ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) : ∀ H : T → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e (f t)) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e (f t)) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  classical
  let C := (Set.range f)ᶜ
  let q : T ⊕ C ≃ Q := (Equiv.sumCongr f.toEquivRange (Equiv.refl C)).trans (Equiv.Set.sumCompl _)
  have ql (t : T) : q (.inl t)=f t := rfl
  intro H outer row col total
  let F (s : Q) : A × B → ℂ := (q.symm s).elim H (fun _ => 0)
  have fl (t : T) : F (q (.inl t))=H t := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inl]
  have fr (t : C) : F (q (.inr t))=0 := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inr]
  have outer' (t : Q) (s : P) : ∑ ij : A×B, (x s ij.1*y s ij.2)*F t ij=0 := by
    obtain ⟨t|t,rfl⟩ := q.surjective t
    · rw [fl]
      exact outer t s
    · simp [fr]
  have row' (t : Q) (i : A) : (∑ j, y (e t) j*F t (i,j))=0 := by
    obtain ⟨t|t,rfl⟩ := q.surjective t
    · rw [fl,ql]
      exact row t i
    · simp [fr]
  have col' (t : Q) (j : B) : (∑ i, x (e t) i*F t (i,j))=0 := by
    obtain ⟨t|t,rfl⟩ := q.surjective t
    · rw [fl,ql]
      exact col t j
    · simp [fr]
  have all_sum : ∑ t,F t=0 := by
    rw [←q.sum_comp F,Fintype.sum_sum_type]
    simpa only [fl,fr,Finset.sum_const_zero,add_zero] using total
  have zero := direct F outer' row' col' all_sum
  funext t ij
  exact congrFun ((fl t).symm.trans (congrFun zero (q (.inl t)))) ij

/-- Once every maximal marking works at the same factors, so does every
smaller injection. A permutation extends each such injection to a maximal one. -/
lemma smaller_marking {A B P Q T : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    [Fintype T] (x : P → A → ℂ) (y : P → B → ℂ) (first : Q ↪ P) (label : T ↪ P)
    (size : Fintype.card T ≤ Fintype.card Q) (good : ∀ e : Q ↪ P, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) : ∀ H : T → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (label t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (label t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨σ,hσ⟩ := permutation_of_markings (f.trans first) label
  let e := first.trans σ.toEmbedding
  have agree (t : T) : e (f t)=label t := hσ t
  intro H outer row col total
  apply restrict_marking x y e f (good e) H outer
  · simpa only [agree] using row
  · simpa only [agree] using col
  · exact total

lemma move_mark {A B P Q A' B' P' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype Q]
    (ea : A ≃ A') (eb : B ≃ B') (ep : P ≃ P') (first : Q ↪ P)
    (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A × B → ℂ,
      (∀ t s, ∑ ij : A × B, (x s ij.1*y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, y (first t) j*H t (i,j)=0) →
      (∀ t j, ∑ i, x (first t) i*H t (i,j)=0) → (∑ t, H t)=0 → H=0) :
    ∃ X : P' → A' → ℂ, ∃ Y : P' → B' → ℂ, ∀ H : Q → A' × B' → ℂ,
      (∀ t s, ∑ ij : A' × B', (X s ij.1*Y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, Y (ep (first t)) j*H t (i,j)=0) →
      (∀ t j, ∑ i, X (ep (first t)) i*H t (i,j)=0) → (∑ t, H t)=0 → H=0 := by
  classical
  obtain ⟨x,y,ind⟩ := one
  let X (s : P') (i : A') := x (ep.symm s) (ea.symm i)
  let Y (s : P') (j : B') := y (ep.symm s) (eb.symm j)
  refine ⟨X,Y,?_⟩
  intro H outer row col total
  let pull (t : Q) (ij : A × B) := H t (ea ij.1,eb ij.2)
  have out (t : Q) (s : P) : ∑ ij : A × B, (x s ij.1*y s ij.2)*pull t ij=0 := by
    have h := outer t (ep s)
    rw [← (ea.prodCongr eb).sum_comp] at h
    simpa only [pull,X,Y,Equiv.prodCongr_apply,Prod.map,Equiv.symm_apply_apply] using h
  have rows (t : Q) (i : A) : ∑ j, y (first t) j*pull t (i,j)=0 := by
    have h := row t (ea i)
    rw [← eb.sum_comp] at h
    simpa only [pull,Y,Equiv.symm_apply_apply] using h
  have cols (t : Q) (j : B) : ∑ i, x (first t) i*pull t (i,j)=0 := by
    have h := col t (eb j)
    rw [← ea.sum_comp] at h
    simpa only [pull,X,Equiv.symm_apply_apply] using h
  have trace : ∑ t, pull t=0 := by
    funext ij
    simpa only [Finset.sum_apply,pull,Pi.zero_apply] using congrFun total (ea ij.1,eb ij.2)
  have zero := ind pull out rows cols trace
  funext t ij
  simpa only [pull,Equiv.apply_symm_apply,Prod.mk.eta,Pi.zero_apply] using
    congrFun (congrFun zero t) (ea.symm ij.1,eb.symm ij.2)

end CriticalShiftedBatch

namespace CriticalShiftedOneNormal

open CriticalAugmented CriticalShiftedDimensions

private theorem exchange {I J : Type} [Fintype I] [Fintype J]
    (x : I → ℂ) (y : J → ℂ) (f : I → J → ℂ) :
    (∑ i,x i*(∑ j,y j*f i j))=∑ j,y j*(∑ i,x i*f i j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- A batch with zero-sum independence gives exactly one relation in the
third axis. Unmarked outer products become partial third-axis fibres. -/
theorem from_batch {a b c e : ℕ}
    (x : Fin (c+1) ⊕ Fin e → Fin a → ℂ) (y : Fin (c+1) ⊕ Fin e → Fin b → ℂ)
    (direct : ∀ G : Fin (c+1) → Fin a × Fin b → ℂ,
      (∀ t q, (∑ ij : Fin a × Fin b,(x q ij.1*y q ij.2)*G t ij)=0) →
      (∀ t i, (∑ j,y (.inl t) j*G t (i,j))=0) →
      (∀ t j, (∑ i,x (.inl t) i*G t (i,j))=0) → (∑ t,G t)=0 → G=0) :
    Aug a b c (c+1) 0 0 e := by
  classical
  let z := CriticalBoundarySimplex.frame (K:=ℂ) c
  let E : Factors (Fin a) (Fin b) (Fin c) (Fin (c+1)) (Fin 0) (Fin 0) (Fin e) ℂ :=
    ⟨fun t => x (.inl t),fun t => y (.inl t),z,0,0,0,0,fun t => x (.inr t),fun t => y (.inr t)⟩
  refine ⟨E,?_⟩
  intro H row col point _ _ extra
  let G (t : Fin (c+1)) (ij : Fin a × Fin b) := ∑ k,z t k*H ij.1 ij.2 k
  have outerH (q : Fin (c+1) ⊕ Fin e) (k : Fin c) : (∑ i,∑ j,(x q i*y q j)*H i j k)=0 := by
    cases q with
    | inl t => exact point t k
    | inr t => exact extra t k
  have zero : G=0 := by
    apply direct
    · intro t q
      change (∑ ij : Fin a × Fin b,(x q ij.1*y q ij.2)*(∑ k,z t k*H ij.1 ij.2 k))=0
      rw [exchange (fun ij : Fin a × Fin b => x q ij.1*y q ij.2) (z t) (fun ij k => H ij.1 ij.2 k)]
      simp only [Fintype.sum_prod_type,outerH,mul_zero,Finset.sum_const_zero]
    · intro t i
      simpa only [G,E,Finset.mul_sum,mul_assoc] using row t i
    · intro t j
      simpa only [G,E,Finset.mul_sum,mul_assoc] using col t j
    · funext ij
      simpa only [G,z,Finset.sum_apply,Pi.zero_apply] using
        CriticalBoundarySimplex.sum_frame (m:=c) (fun k => H ij.1 ij.2 k)
  funext i j k
  exact (CriticalBoundarySimplex.frame_coordinate (m:=c) (fun l => H i j l) k).symm.trans
    (congrFun (congrFun zero k.castSucc) (i,j))

/-- Cut the marked family down to any desired number of ordinary points;
all other sampled outer products remain available as third-axis fibres. -/
theorem one_normal_aug {a b c w : ℕ} (ha : 3≤a) (hb : 4≤b) (size : w=(a-1)*(b-1))
    (cap : c+1≤b-1+min a (b-1)) (room : c+1≤w) :
    Aug a b c (c+1) 0 0 (w-(c+1)) := by
  classical
  obtain ⟨A,rfl⟩ : ∃ A,a=A+3 := ⟨a-3,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ B,b=B+1 := ⟨b-1,by omega⟩
  let P := Fin B × (Fin 2 ⊕ Fin A)
  let Q := Fin B ⊕ Fin (min (A+3) B)
  let T := Fin (c+1) ⊕ Fin (w-(c+1))
  have pc : Fintype.card P=w := by
    rw [size,show A+3-1=A+2 by omega,show B+1-1=B by omega]
    simp [P,Fintype.card_prod,Nat.mul_comm,Nat.add_comm]
  have tc : Fintype.card T=w := by simp only [T,Fintype.card_sum,Fintype.card_fin];omega
  have qc : Fintype.card (Fin (c+1))≤Fintype.card Q := by
    simpa only [Q,Fintype.card_fin,Fintype.card_sum,show B+1-1=B by omega] using cap
  let ea : (Fin 3 ⊕ Fin A) ≃ Fin (A+3) := finSumFinEquiv.trans (finCongr (Nat.add_comm 3 A))
  let eb : Option (Fin B) ≃ Fin (B+1) := (finSuccEquiv B).symm
  let ep : P ≃ T := Fintype.equivOfCardEq (pc.trans tc.symm)
  let ord : Fin (c+1) ↪ T := ⟨Sum.inl,fun _ _ eq => Sum.inl.inj eq⟩
  obtain ⟨mark,x,y,ind⟩ := ShiftedFirstCopy.LastSliceTwo.exists_large_batch A B (by omega)
  let mark' : Q ↪ T := mark.trans ep.toEmbedding
  have one := CriticalShiftedBatch.move_mark ea eb ep mark ⟨x,y,ind⟩
  obtain ⟨X,Y,allMarks⟩ := ShiftedFirstCopy.LastSliceBatch.common_markings mark' one
  exact from_batch X Y (CriticalShiftedBatch.smaller_marking X Y mark' ord qc allMarks)

/-- The two near-square branches can both use the old one-normal geometry. -/
theorem leaf (s p : ℕ) (hp : p=1 ∨ p=2) :
    Aug (s+4) (width s) ((s+3)^2-p-1) ((s+3)^2-p) 0 0 (marks s-1-((s+3)^2-p)) := by
  have wplus : width s=(s*s+5*s+5)+1 := by unfold width;ring
  have wsub : width s-1=s*s+5*s+5 := by omega
  have wide : s+4≤width s-1 := by omega
  have large : 4≤width s := by omega
  have asub : s+4-1=s+3 := by omega
  have mp : marks s=(s+3)*(s*s+5*s+5)+1 := by unfold marks;ring
  have mw : marks s-1=(s+4-1)*(width s-1) := by rw [asub,wsub];omega
  have capacity : width s-1+min (s+4) (width s-1)=(s+3)^2 := by rw [Nat.min_eq_left wide,wsub];ring
  have top : (s+3)^2 ≤ marks s-1 := by rw [mw,asub,wsub];ring_nf;omega
  have nine : 9≤(s+3)^2 := by ring_nf;omega
  have back : (s+3)^2-p-1+1=(s+3)^2-p := by rcases hp with rfl|rfl <;> omega
  have out := one_normal_aug (a:=s+4) (b:=width s) (c:=(s+3)^2-p-1) (w:=marks s-1)
    (by omega) large mw (by rw [back,capacity];omega) (by rw [back];omega)
  simpa only [back] using out

end CriticalShiftedOneNormal

/- An augmented tangent with no ordinary points extends a critical seed
to a family of perfect complex tensor ranks by two exact block splits. -/

namespace CriticalBoundaryRay

open Arxiv.«0805.3777» CriticalAugmented CriticalFourGap

/-- At the critical seed, a single ordinary point in each third-axis slice
and the other third-axis fibres span that slice. -/
theorem seed (a b R : ℕ) (enough : (a-1)*(b-1)≤R-1) : Aug a b R R 0 0 0 := by
  have empty : Aug a b 0 0 0 0 (R-0) := swap_last_two (empty_middle a b 0 0 (R-0) 0)
  have one : Aug a b 1 1 0 0 (R-1) := third_leaf (by simpa only [Nat.sub_zero] using enough)
  have all := repeat_third empty one R (by simp)
  simpa using all

/-- One neutral block suffices at all scales. Each additional middle summand
provides exactly the middle-axis fibres for u neutral third summands. -/
theorem scaled_span (a b R s p u k : ℕ)
    (base : Aug a b R R 0 0 0) (room : Aug a b s 0 0 p R) (pay : u*p=R) :
    Aug a ((k+1)*b) (R+k*(u*s)) ((k+1)*R) 0 0 0 := by
  let n:=R+k*(u*s)
  let L:=(k+1)*R
  have base' : Aug a b R R 0 0 (R-R) := by simpa using base
  have room' : Aug a b s 0 0 p (R-0) := by simpa using room
  have glued := repeat_third base' room' (k*u) (by simp)
  have first : Aug a b n R 0 (L-R) 0 := by
    have eq : L-R=k*R := by dsimp [L];rw [Nat.succ_mul,Nat.add_sub_cancel]
    simpa only [n,eq,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.sub_self,Nat.mul_assoc,pay] using glued
  have start : Aug a 0 n 0 0 (L-0) 0 := empty_middle a n 0 0 (L-0) 0
  have total := repeat_middle start first (k+1) (by simp [L])
  simpa only [L,n,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.sub_self] using total

/-- Exact count for the scaled formats, with no rounding ambiguity. -/
theorem exact_volume {a b R s p u : ℕ} (ha : 2≤a)
    (mass : a*b=R+(a+b-2)) (fit : (a+b-2)*s=p*b) (pay : u*p=R) (k : ℕ) :
    a*((k+1)*b)*(R+k*(u*s)) =
      (a+(k+1)*b+(R+k*(u*s))-2)*((k+1)*R) := by
  let S:=a+b-2
  have product : S*(u*s)=R*b := calc
    _ = u*((a+b-2)*s) := by dsimp [S];ring
    _ = _ := by rw [fit,←Nat.mul_assoc,pay]
  have inner : (R+S)*(R+k*(u*s)) = R*(S+k*b+(R+k*(u*s))) := by
    nlinarith only [congrArg (k*·) product]
  have count : a+(k+1)*b+(R+k*(u*s))-2=S+k*b+(R+k*(u*s)) := by
    dsimp only [S]
    rw [Nat.succ_mul]
    omega
  rw [count]
  calc
    _=(k+1)*(a*b)*(R+k*(u*s)) := by ring
    _=(k+1)*((R+S)*(R+k*(u*s))) := by rw [mass,Nat.mul_assoc]
    _=_ := by rw [inner];ring

/-- A spanning tangent at an exact positive dimension count proves generic
rank over the complex numbers, without a chosen ordering of the format. -/
theorem rank_at_equality {a b n r : ℕ} (pos : 0<r) (den : 0<a+b+n-2)
    (vol : a*b*n=(a+b+n-2)*r) (span : Aug a b n r 0 0 0) : IsGenericRank [a,b,n] r := by
  classical
  obtain ⟨U,hu,hU,upper⟩ := CriticalReduction.upper_of_witness (zero_iff_spans.mp span)
  let L := closure {T : Holor ℂ [a,b,n] | T.cprank≤r-1}
  have cost : (a+b+n-2)*(r-1)<a*b*n := by
    rw [vol]
    exact Nat.mul_lt_mul_of_pos_left (by omega) den
  have lower : Dense Lᶜ := interior_eq_empty_iff_dense_compl.mp
    (CriticalReduction.lower_of_count a b n (r-1) cost)
  refine ⟨U∩Lᶜ,hu.inter isClosed_closure.isOpen_compl,hU.inter_of_isOpen_left lower hu,?_⟩
  intro T ht
  have up := upper T ht.1
  have lo : ¬T.cprank≤r-1 := fun small => ht.2 (subset_closure small)
  change T.cprank=r
  omega

/-- A finite neutral-block certificate proves an infinite family of exact
generic ranks. k=0 is the seed and k+1 is the number of middle blocks. -/
theorem rank_from_room {a b R s p u : ℕ} (ha : 2≤a) (rpos : 0<R)
    (enough : (a-1)*(b-1)≤R-1) (mass : a*b=R+(a+b-2)) (fit : (a+b-2)*s=p*b)
    (pay : u*p=R) (room : Aug a b s 0 0 p R) (k : ℕ) :
    IsGenericRank [a,(k+1)*b,R+k*(u*s)] ((k+1)*R) := by
  have den : 0<a+(k+1)*b+(R+k*(u*s))-2 := by omega
  exact rank_at_equality (Nat.mul_pos (Nat.succ_pos _) rpos) den (exact_volume ha mass fit pay k)
    (scaled_span a b R s p u k (seed a b R enough) room pay)

end CriticalBoundaryRay

/- Projection of generic rank onto a shorter third axis. -/

namespace CriticalHigher

open Set Arxiv.«0805.3777»
open scoped Topology

/-- Restricting coordinates along any injection is continuous, open and
surjective in the product topology. A local continuous section through
a chosen point keeps all its coordinates outside the image unchanged. -/
theorem coordinate_restriction_open {I J : Type*} (e : I → J) (inj : Function.Injective e) :
    let P : (J → ℂ) → I → ℂ := fun t i => t (e i)
    Continuous P ∧ IsOpenMap P ∧ Function.Surjective P := by
  classical
  intro P
  let lift (t : J → ℂ) (v : I → ℂ) (j : J) :=
    if h : ∃ i, e i=j then v (Classical.choose h) else t j
  have right (t : J → ℂ) (v : I → ℂ) : P (lift t v)=v := by
    funext i
    have hit : ∃ w, e w=e i := ⟨i,rfl⟩
    change lift t v (e i)=_
    simp only [lift,dif_pos hit,inj (Classical.choose_spec hit)]
  have through (t : J → ℂ) : lift t (P t)=t := by
    funext j
    by_cases hit : ∃ i, e i=j
    · simp only [lift,dif_pos hit,P,Classical.choose_spec hit]
    · simp only [lift,dif_neg hit]
  have cont (t : J → ℂ) : Continuous (lift t) := by
    apply continuous_pi
    intro j
    by_cases hit : ∃ i, e i=j
    · simpa only [lift,dif_pos hit] using (continuous_apply (Classical.choose hit) : Continuous (fun v : I → ℂ => v (Classical.choose hit)))
    · simpa only [lift,dif_neg hit] using (continuous_const : Continuous (fun _ : I → ℂ => t j))
  refine ⟨continuous_pi fun i => continuous_apply (e i),?_,fun v => ⟨lift 0 v,right 0 v⟩⟩
  intro U openU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t,ht,rfl⟩
  have inside : P t ∈ (lift t) ⁻¹' U := by
    change lift t (P t) ∈ U
    rwa [through]
  refine Filter.mem_of_superset ((openU.preimage (cont t)).mem_nhds inside) ?_
  intro v hv
  exact ⟨lift t v,hv,right t v⟩

/-- Project a rectangular complex holor onto its first n third coordinates.
The map is continuous, open and onto, and never increases ordinary CP rank. -/
theorem rank_projection_third (a b n N : ℕ) (hn : n ≤ N) :
    ∃ P : Holor ℂ [a,b,N] → Holor ℂ [a,b,n],
      Continuous P ∧ IsOpenMap P ∧ Function.Surjective P ∧ (∀ T, (P T).cprank ≤ T.cprank) ∧
      ∀ (T : Holor ℂ [a,b,N]) (i : Fin a) (j : Fin b) (k : Fin n),
        P T ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons k.isLt .nil))⟩ =
        T ⟨[i.val,j.val,k.val],.cons i.isLt (.cons j.isLt (.cons (lt_of_lt_of_le k.isLt hn) .nil))⟩ := by
  classical
  obtain ⟨small,hsmall⟩ := CriticalReduction.rectangular_indices a b n
  obtain ⟨big,hbig⟩ := CriticalReduction.rectangular_indices a b N
  let embed (q : HolorIndex [a,b,n]) := big.symm ((small q).1,(small q).2.1,Fin.castLE hn (small q).2.2)
  let P (t : Holor ℂ [a,b,N]) : Holor ℂ [a,b,n] := fun q => t (embed q)
  have at_index (i : Fin a) (j : Fin b) (k : Fin n) :
      embed (small.symm (i,j,k)) = big.symm (i,j,Fin.castLE hn k) := by simp [embed]
  have injection : Function.Injective embed := by
    intro q v he
    have equal := big.symm.injective he
    apply small.injective
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun t : Fin a × Fin b × Fin N => t.1) equal
    · exact congrArg (fun t : Fin a × Fin b × Fin N => t.2.1) equal
    · exact Fin.ext (congrArg (fun t : Fin a × Fin b × Fin N => (t.2.2 : ℕ)) equal)
  obtain ⟨continuous,op,onto⟩ := coordinate_restriction_open embed injection
  refine ⟨P,continuous,op,onto,?_,?_⟩
  · intro t
    obtain ⟨x,y,z,h⟩ := CriticalReduction.sum_coordinates big hbig t t.cprank le_rfl
    let head {d : ℕ} (q : HolorIndex [d]) : Fin d := ⟨q.val.headI,by
      obtain ⟨is,hi⟩ := q
      cases hi with | cons h _ => exact h⟩
    let X (s : Fin t.cprank) : Holor ℂ [a] := fun q => x s (head q)
    let Y (s : Fin t.cprank) : Holor ℂ [b] := fun q => y s (head q)
    let Z (s : Fin t.cprank) : Holor ℂ [n] := fun q => z s (Fin.castLE hn (head q))
    let H (s : Fin t.cprank) := Holor.mul (X s) (Holor.mul (Y s) (Z s))
    have equal : P t = ∑ s, H s := by
      funext q
      obtain ⟨⟨i,j,k⟩,rfl⟩ := small.symm.surjective q
      have rep := h (big.symm (i,j,Fin.castLE hn k))
      simp only [Equiv.apply_symm_apply] at rep
      change t (embed (small.symm (i,j,k))) = _
      rw [at_index]
      refine rep.symm.trans ?_
      have value := Finset.sum_apply (M := fun _ : HolorIndex [a,b,n] => ℂ)
        (small.symm (i,j,k)) (Finset.univ : Finset (Fin t.cprank)) (fun s q => H s q)
      refine (Finset.sum_congr rfl ?_).trans value.symm
      intro s _
      rw [hsmall]
      change x s i * y s j * z s (Fin.castLE hn k) = x s i * (y s j * z s (Fin.castLE hn k))
      exact mul_assoc _ _ _
    rw [equal]
    exact Nat.find_min' _ (CriticalReduction.Dominance.tensor_sum_rank X Y Z)
  · intro t i j k
    calc
      _ = t (embed (small.symm (i,j,k))) := by rw [hsmall]
      _ = t (big.symm (i,j,Fin.castLE hn k)) := congrArg t (at_index i j k)
      _ = _ := congrArg t ((hbig i j (Fin.castLE hn k)).trans (Subtype.ext rfl))

/-- A generic upper bound descends under projection of slices, with
openness of the image providing an actual dense open set of tensors. -/
theorem project_generic_upper {a b n N r : ℕ} (hn : n ≤ N) (large : IsGenericRank [a,b,N] r) :
    ∃ U : Set (Holor ℂ [a,b,n]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r := by
  obtain ⟨P,cont,op,onto,rank,_⟩ := rank_projection_third a b n N hn
  obtain ⟨U,hU,dU,regular⟩ := large
  refine ⟨P '' U,op U hU,onto.denseRange.dense_image cont dU,?_⟩
  rintro T ⟨t,ht,rfl⟩
  exact (rank t).trans (regular t ht).le

/-- If the smaller format has the same dimension-count rank, that rank
remains generic after projection. This uses the generic rank at N alone. -/
theorem generic_rank_project {a b n N r : ℕ} (hn : n ≤ N) (den : 0 < a+b+n-2)
    (count : a*b*n ⌈/⌉ (a+b+n-2) = r) (large : IsGenericRank [a,b,N] r) :
    IsGenericRank [a,b,n] r := by
  obtain ⟨U,hU,dU,upper⟩ := project_generic_upper hn large
  by_cases zero : r=0
  · refine ⟨U,hU,dU,?_⟩
    intro T hT
    have le := upper T hT
    omega
  have cost : (a+b+n-2)*(r-1) < a*b*n := by
    by_contra! low
    have small := (ceilDiv_le_iff_le_mul den).mpr low
    rw [count] at small
    omega
  let K := closure {T : Holor ℂ [a,b,n] | T.cprank ≤ r-1}
  have lower : Dense Kᶜ := interior_eq_empty_iff_dense_compl.mp (CriticalReduction.lower_of_count a b n (r-1) cost)
  refine ⟨U ∩ Kᶜ,hU.inter isClosed_closure.isOpen_compl,dU.inter_of_isOpen_left lower hU,?_⟩
  intro T hT
  have hi := upper T hT.1
  have lo : ¬ T.cprank ≤ r-1 := fun h => hT.2 (subset_closure h)
  omega

/-- Endpoint generic rank and the ranks on the full dimension-count plateau
are equivalent whenever the endpoint belongs to the plateau. -/
theorem generic_rank_endpoint_iff {a b N r : ℕ} (den : 0 < a+b+N-2)
    (endCount : a*b*N ⌈/⌉ (a+b+N-2) = r) :
    IsGenericRank [a,b,N] r ↔ ∀ n : ℕ, n ≤ N → 0 < a+b+n-2 →
      a*b*n ⌈/⌉ (a+b+n-2) = r → IsGenericRank [a,b,n] r :=
  ⟨fun big _ hn hd count => generic_rank_project hn hd count big,
    fun all => all N le_rfl den endCount⟩

end CriticalHigher

/- Project the simplex family through its entire constant-rank interval. -/

namespace CriticalBoundaryRay

open Arxiv.«0805.3777»

/-- At an exact dimension count, deleting j slices spends j times the surplus
of the matrix dimension over the proposed rank. This determines exactly
when projection still attains the dimension-count lower bound. -/
theorem projected_count_iff {a b c N r j H : ℕ} (ha : 2≤a) (pos : 0<r)
    (den : 0<a+b+c-2) (cut : c+j=N) (volume : a*b*N=(a+b+N-2)*r)
    (difference : a*b=r+H) :
    a*b*c ⌈/⌉ (a+b+c-2)=r ↔ j*(H+1)<a+b+N-2 := by
  have grow : a+b+N-2=(a+b+c-2)+j := by omega
  rw [grow,←cut] at volume
  have slack : a*b*c+j*H=(a+b+c-2)*r := by
    nlinarith only [volume,congrArg (·*j) difference]
  have part := congrArg ((a+b+c-2)*·) (Nat.sub_add_cancel (show 1≤r from pos))
  rw [Nat.mul_add,Nat.mul_one] at part
  have upper : a*b*c ⌈/⌉ (a+b+c-2)≤r := (ceilDiv_le_iff_le_mul den).mpr (by omega)
  have cheaper : a*b*c ⌈/⌉ (a+b+c-2)≤r-1 ↔ a*b*c≤(a+b+c-2)*(r-1) :=
    ceilDiv_le_iff_le_mul den
  rw [grow,Nat.mul_add,Nat.mul_one]
  omega


end CriticalBoundaryRay

/- How a one-term saving at the shifted simplex endpoint propagates to a
whole interval of third dimensions. The parameter count also locates the
next drop, independently of a spanning construction there. -/

namespace CriticalShortScales

open Arxiv.«0805.3777»

/-- In a perfect format, deleting j third-axis slices uses exactly jH units
of the dimension budget. This characterizes every possible positive count. -/
theorem projected_count_loss {a b c N r j H k : ℕ} (ha : 2≤a) (remaining : k<r)
    (den : 0<a+b+c-2) (cut : c+j=N) (volume : a*b*N=(a+b+N-2)*r)
    (excess : a*b=r+H) :
    a*b*c ⌈/⌉ (a+b+c-2)=r-k ↔
      k*(a+b+N-2)≤j*(H+k) ∧ j*(H+(k+1))<(k+1)*(a+b+N-2) := by
  let D:=a+b+c-2
  have grow : a+b+N-2=D+j := by dsimp [D];omega
  rw [grow,←cut] at volume
  have loss : a*b*c+j*H=D*r := by nlinarith only [volume,congrArg (·*j) excess]
  have parts := congrArg (D*·) (Nat.sub_add_cancel remaining.le)
  have parts' := congrArg (D*·) (show r-k-1+(k+1)=r by omega)
  rw [Nat.mul_add] at parts parts'
  have up : a*b*c ⌈/⌉ D≤r-k ↔ a*b*c≤D*(r-k) := ceilDiv_le_iff_le_mul den
  have cheap : a*b*c ⌈/⌉ D≤r-k-1 ↔ a*b*c≤D*(r-k-1) := ceilDiv_le_iff_le_mul den
  change a*b*c ⌈/⌉ D=r-k ↔ _
  rw [grow]
  have lowSum : k*(D+j)=D*k+j*k := by ring
  have highSum : (k+1)*(D+j)=D*(k+1)+j*(k+1) := by ring
  rw [lowSum,highSum,Nat.mul_add j H k,Nat.mul_add j H (k+1)]
  omega


end CriticalShortScales

/- Middle-axis addition for perfect complex tensor formats. -/

namespace FriedlandPerfectPeriods

open Arxiv.«0805.3777» CriticalAugmented CriticalFourGap

def width (n t : ℕ) := (n+1)*t
def height (n t : ℕ) := n*(width n t+n)
def marks (n t : ℕ) := (n+2)*n*t
def Perfect (n t : ℕ) := Aug (n+2) (width n t) (height n t) (marks n t) 0 0 0

/-- A neutral rectangle lets two independent witnesses pay one another's
middle-axis fibre costs when their widths are added. -/
theorem neutral (n t : ℕ) (hn : 2≤n) :
    Aug (n+2) (width n t) (n*(n+1)) 0 0 ((n+2)*n) (marks n t) := by
  have core : Aug (n+2) (n+1) (n+1) 0 0 (n+2) ((n+2)*n) := by
    simpa only [show n+2-1=n+1 by omega,Nat.add_sub_cancel] using
      CriticalBoundarySimplex.core (a:=n+2) (by omega)
  have empty := empty_middle (n+2) (n+1) 0 0 ((n+2)-0) 0
  have line := repeat_middle empty (L:=n+2) (m:=0) (by simpa using core) t (by simp)
  have strip : Aug (n+2) (width n t) (n+1) 0 0 (n+2) (marks n t) := by
    simpa [width,marks,Nat.mul_comm] using line
  have start := swap_last_two (empty_middle (n+2) (width n t) 0 0 (marks n t-0) 0)
  have tile := repeat_third start (L:=marks n t) (m:=0) (by simpa using strip) n (by simp)
  simpa [Nat.mul_comm] using tile

private theorem extend (n u v : ℕ) (hn : 2≤n) (hu : Perfect n u) :
    Aug (n+2) (width n u) (height n (u+v)) (marks n u) 0 (marks n v) 0 := by
  have base : Aug (n+2) (width n u) (height n u) (marks n u) 0 0 (marks n u-marks n u) := by
    simpa [Perfect] using hu
  have more := repeat_third base (L:=marks n u) (m:=0)
    (by simpa using neutral n u hn) v (by simp)
  have h : height n u+v*(n*(n+1))=height n (u+v) := by unfold height width;ring
  have m : v*((n+2)*n)=marks n v := Nat.mul_comm _ _
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.sub_self,h,m] using more

theorem add (n u v : ℕ) (hn : 2≤n) (hu : Perfect n u) (hv : Perfect n v) :
    Perfect n (u+v) := by
  have one := extend n u v hn hu
  have two := extend n v u hn hv
  rw [Nat.add_comm v u] at two
  have joined := split_second (β:=0) (by simpa only [Nat.zero_add] using one)
    (by simpa only [Nat.zero_add] using two)
  simpa only [Perfect,width,marks,Nat.mul_add,Nat.add_zero] using joined

theorem zero (n : ℕ) : Perfect n 0 := by
  simpa [Perfect,width,marks] using empty_middle (n+2) (height n 0) 0 0 0 0

theorem first_seed (n : ℕ) (hn : 2≤n) : Perfect n n := by
  have bpos : 1≤width n n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have count : (n+1)*(width n n-1)+1=marks n n := by
    have e := congrArg ((n+1)*·) (Nat.sub_add_cancel bpos)
    dsimp [width,marks] at e ⊢
    nlinarith only [e]
  have enough : (n+2-1)*(width n n-1) ≤ marks n n-1 := by
    rw [show n+2-1=n+1 by omega];omega
  have eq : height n n=marks n n := by unfold height width marks;ring
  change Aug (n+2) (width n n) (height n n) (marks n n) 0 0 0
  rw [eq]
  exact CriticalBoundaryRay.seed _ _ _ enough

/-- At width (n+1)² each third-axis packet can use the full independence
bound for one ordinary normal. The n packets have exactly the right size. -/
theorem second_seed (n : ℕ) (hn : 2≤n) : Perfect n (n+1) := by
  let b:=width n (n+1)
  let U:=(n+2)*(n+1)
  let R:=marks n (n+1)
  have bw : b=(n*n+2*n)+1 := by dsimp [b,width];ring
  have ueq : U=(b+n)+1 := by dsimp [U,b,width];ring
  have sub : b-1=n*n+2*n := by omega
  have wide : n+2≤b-1 := by rw [sub];omega
  have size : R=(n+2-1)*(b-1) := by rw [sub,show n+2-1=n+1 by omega];dsimp [R,marks];ring
  have mass : n*U=R := by dsimp [U,R,marks];ring
  have fits : U≤R := by rw [←mass];simpa only [Nat.one_mul] using Nat.mul_le_mul_right U (show 1≤n by omega)
  have small := CriticalShiftedOneNormal.one_normal_aug (a:=n+2) (b:=b) (c:=b+n) (w:=R)
    (by omega) (by omega) size (by rw [min_eq_left wide];omega) (by omega)
  rw [←ueq] at small
  have empty := swap_last_two (empty_middle (n+2) b 0 0 (R-0) 0)
  have all := repeat_third empty small n (by simpa using mass.le)
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.sub_self,mass,Perfect,height,b,R] using all

theorem semigroup (n x y : ℕ) (hn : 2≤n) : Perfect n (x*n+y*(n+1)) := by
  have first : ∀ k, Perfect n (k*n) := by
    intro k
    induction k with
    | zero => simpa using zero n
    | succ k ih => simpa only [Nat.succ_mul] using add n _ _ hn ih (first_seed n hn)
  induction y with
  | zero => simpa using first x
  | succ y ih =>
    simpa only [Nat.succ_mul,Nat.add_assoc] using add n _ _ hn ih (second_seed n hn)

theorem first_residue (n d : ℕ) (hn : 2≤n) (hd : 1≤d) : Perfect n (n*d+1) := by
  obtain ⟨k,rfl⟩ : ∃ k,d=k+1 := ⟨d-1,by omega⟩
  have e : k*n+1*(n+1)=n*(k+1)+1 := by ring
  simpa only [e] using semigroup n k 1 hn

theorem all_large (n t : ℕ) (hn : 2≤n) (ht : n*(n-1)≤t) : Perfect n t := by
  let q:=t/n
  let r:=t%n
  have qbound : n-1≤q := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr (by simpa [Nat.mul_comm] using ht)
  have rbound : r<n := Nat.mod_lt _ (by omega)
  have cancel : q-r+r=q := Nat.sub_add_cancel (by omega)
  have split : (q-r)*n+r*(n+1)=t := by
    calc
      _ = (q-r+r)*n+r := by ring
      _ = t := by rw [cancel,Nat.mul_comm q n,Nat.add_comm];exact Nat.mod_add_div t n
  simpa only [split] using semigroup n (q-r) r hn

/-- Projection through the top n+1 third dimensions preserves the exact
dimension-count rank. -/
theorem strip {n t c j : ℕ} (hn : 2≤n) (ht : 0<t) (cut : c+j=height n t)
    (hj : j≤n) (span : Perfect n t) :
    IsGenericRank [n+2,(n+1)*t,c] ((n+2)*n*t) := by
  let b:=width n t
  let N:=height n t
  let R:=marks n t
  let H:=(n+2)*t
  have den : n+2+b+N-2=n+b+N := by omega
  have vol : (n+2)*b*N=(n+2+b+N-2)*R := by rw [den];dsimp [b,N,R,width,height,marks];ring
  have diff : (n+2)*b=R+H := by dsimp [b,R,H,width,marks];ring
  have pay : n*(H+1)<n+b+N := by dsimp [H,b,N,height,width];nlinarith only [ht]
  have pos : 0<R := by dsimp [R,marks];positivity
  have pn : 0<n+2+b+N-2 := by omega
  have pc : 0<n+2+b+c-2 := by omega
  have upper := CriticalBoundaryRay.rank_at_equality pos pn vol span
  have hit := (CriticalBoundaryRay.projected_count_iff (a:=n+2) (b:=b) (H:=H)
    (by omega) pos pc cut vol diff).mpr (by rw [den];exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hj) pay)
  exact CriticalHigher.generic_rank_project (by change c≤height n t;omega) pc hit upper

theorem all_large_ranks (n t c j : ℕ) (hn : 2≤n) (ht : n*(n-1)≤t)
    (cut : c+j=n*((n+1)*t+n)) (hj : j≤n) :
    IsGenericRank [n+2,(n+1)*t,c] ((n+2)*n*t) := by
  have tt : 0<t := lt_of_lt_of_le (Nat.mul_pos (by omega : 0<n) (by omega : 0<n-1)) ht
  exact strip hn tt cut hj (all_large n t hn ht)

theorem first_residue_ranks (n d c j : ℕ) (hn : 2≤n) (hd : 1≤d)
    (cut : c+j=n*((n+1)*(n*d+1)+n)) (hj : j≤n) :
    IsGenericRank [n+2,(n+1)*(n*d+1),c] ((n+2)*n*(n*d+1)) :=
  strip hn (by positivity) cut hj (first_residue n d hn hd)

end FriedlandPerfectPeriods

end FriedlandPeriodCore

namespace FriedlandShiftedSquare

open FriedlandPeriodCore.CriticalAugmented Polynomial

theorem eval_monic (n : ℕ) (f : ℂ[X]) (deg : f.natDegree=n) (mon : f.Monic) (s : ℂ) :
    f.eval s=s^n+∑ h : Fin n,f.coeff h.val*s^h.val := by
  rw [Polynomial.eval_eq_sum_range,deg,Finset.sum_range_succ,←deg,mon.coeff_natDegree,deg,one_mul]
  rw [add_comm,Fin.sum_univ_eq_sum_range (fun h => f.coeff h*s^h)]

theorem sum_supported {I J : Type} [Fintype I] [Fintype J] (e : I↪J) (f : J→ℂ)
    (outside : ∀ j, j ∉ Set.range e → f j=0) : (∑ j,f j)=∑ i,f (e i) := by
  classical
  rw [←Finset.sum_map Finset.univ e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ miss
  exact outside j (by simpa using miss)

private theorem sum_equiv₂ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A ≃ B) (c : C ≃ D) (f : B→D→ℂ) :
    (∑ i,∑ j,f (a i) (c j))=∑ i,∑ j,f i j := by
  simp only [Equiv.sum_comp]
  exact a.sum_comp (fun v => ∑ j,f v j)

/-- Transfer a pure witness on convenient finite labels to the canonical indices. -/
theorem relabel {A I J V W : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    (x : V→A→ℂ) (z : V→J→ℂ) (y : W→A→ℂ) (w : W→I→ℂ)
    (detect : ∀ H : A→I→J→ℂ,
      (∀ t i, (∑ a,∑ j,x t a*z t j*H a i j)=0) →
      (∀ t j, (∑ a,∑ i,y t a*w t i*H a i j)=0) → H=0) :
    Aug (Fintype.card A) (Fintype.card I) (Fintype.card J) 0 0 (Fintype.card V) (Fintype.card W) := by
  classical
  let a := Fintype.equivFin A
  let i := Fintype.equivFin I
  let j := Fintype.equivFin J
  let v := Fintype.equivFin V
  let w' := Fintype.equivFin W
  let E : Factors (Fin (Fintype.card A)) (Fin (Fintype.card I)) (Fin (Fintype.card J))
      (Fin 0) (Fin 0) (Fin (Fintype.card V)) (Fin (Fintype.card W)) ℂ :=
    ⟨0,0,0,0,0,fun t b => x (v.symm t) (a.symm b),fun t k => z (v.symm t) (j.symm k),
      fun t b => y (w'.symm t) (a.symm b),fun t k => w (w'.symm t) (i.symm k)⟩
  refine ⟨E,?_⟩
  intro H _ _ _ _ left right
  have zero := detect (fun b h k => H (a b) (i h) (j k)) (fun t h => by
    have q := left (v t) (i h)
    rw [←sum_equiv₂ a j] at q
    simpa only [E,Equiv.symm_apply_apply] using q) (fun t k => by
    have q := right (w' t) (j k)
    rw [←sum_equiv₂ a i] at q
    simpa only [E,Equiv.symm_apply_apply] using q)
  funext b h k
  simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using
    congrFun (congrFun (congrFun zero (a.symm b)) (i.symm h)) (j.symm k)

end FriedlandShiftedSquare

namespace FriedlandCyclicSquare

/-- A rectangular Cauchy system detects a vector supported on at most as many indices as poles. -/
theorem supported_cauchy {F I L : Type*} [Field F] [Fintype I] [Fintype L]
    (support : Finset I) (pole : L → F) (node : I → F)
    (pi : Function.Injective pole) (ni : Function.Injective node) (apart : ∀ i l, node i ≠ pole l)
    (room : support.card ≤ Fintype.card L) (f : I → F) (outside : ∀ i, i ∉ support → f i = 0)
    (zero : ∀ l, (∑ i, f i / (pole l - node i)) = 0) : f = 0 := by
  classical
  have restricted (l : L) : (∑ i : support, f i / (pole l - node i)) = 0 := calc
    _ = ∑ i ∈ support, f i / (pole l - node i) := Finset.sum_coe_sort support _
    _ = ∑ i, f i / (pole l - node i) := by
      apply Finset.sum_subset (Finset.subset_univ support)
      intro i _ miss
      rw [outside i miss, zero_div]
    _ = 0 := zero l
  have kill := FriedlandPeriodCore.CriticalHigher.CauchyPulses.cauchy_separates
    pole (fun i : support => node i) pi (ni.comp Subtype.val_injective)
    (fun l i => Ne.symm (apart i l)) (by simpa only [Fintype.card_coe] using room)
    (fun i : support => f i) restricted
  funext i
  by_cases hi : i ∈ support
  · exact congrFun kill ⟨i, hi⟩
  · exact outside i hi

end FriedlandCyclicSquare

namespace FriedlandCyclicRectangle

/-- Assign consecutive blocks of f slots to columns and send each slot to its residue modulo b.
Each column visits f distinct rows, and a fixed row occurs at most once per block of b slots. -/
theorem incidence (b c f k : ℕ) (hb : 0 < b) (fit : f ≤ b) (cap : f * c ≤ k * b) :
    ∃ sets : Fin b → Finset (Fin c),
      (∀ j, (Finset.univ.filter (fun i => j ∈ sets i)).card = f) ∧ ∀ i, (sets i).card ≤ k := by
  classical
  let slot (j : Fin c) (t : Fin f) := f * j.val + t.val
  let row (j : Fin c) (t : Fin f) : Fin b := ⟨slot j t % b, Nat.mod_lt _ hb⟩
  have distinct (j : Fin c) : Function.Injective (row j) := by
    intro t u eq
    have residues : f * j.val + t.val ≡ f * j.val + u.val [MOD b] := congrArg Fin.val eq
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ residues).eq_of_lt_of_lt (t.isLt.trans_le fit)
      (u.isLt.trans_le fit))
  let column (j : Fin c) := Finset.univ.map (⟨row j, distinct j⟩ : Fin f ↪ Fin b)
  let sets (i : Fin b) := Finset.univ.filter (fun j => i ∈ column j)
  refine ⟨sets, ?_, ?_⟩
  · intro j
    have recover : Finset.univ.filter (fun i => j ∈ sets i) = column j := by
      ext i
      simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [recover]
    simp only [column, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro i
    have ticket (j : ↥(sets i)) : ∃ t : Fin f, row j.val t = i := by
      have hit : i ∈ column j.val := (Finset.mem_filter.mp j.property).2
      obtain ⟨t, _, eq⟩ := Finset.mem_map.mp hit
      exact ⟨t, eq⟩
    choose t assigned using ticket
    have inRange (j : ↥(sets i)) : slot j.val (t j) < k * b := calc
      _ < f * (j.val.val + 1) := by
        dsimp only [slot]
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left (t j).isLt _
      _ ≤ f * c := Nat.mul_le_mul_left f j.val.isLt
      _ ≤ k * b := cap
    let block (j : ↥(sets i)) : Fin k :=
      ⟨slot j.val (t j) / b, (Nat.div_lt_iff_lt_mul hb).mpr (inRange j)⟩
    have reconstruct (j : ↥(sets i)) : b * (block j).val + i.val = slot j.val (t j) := by
      have hit : slot j.val (t j) % b = i.val := congrArg Fin.val (assigned j)
      rw [← hit]
      exact Nat.div_add_mod _ _
    have readColumn (j : ↥(sets i)) : slot j.val (t j) / f = j.val.val := by
      have fp : 0 < f := (Nat.zero_le _).trans_lt (t j).isLt
      dsimp only [slot]
      rw [Nat.mul_add_div fp, Nat.div_eq_of_lt (t j).isLt, Nat.add_zero]
    have injective : Function.Injective block := by
      intro j l eq
      have same : slot j.val (t j) = slot l.val (t l) := by
        rw [← reconstruct j, ← reconstruct l, eq]
      exact Subtype.ext (Fin.ext ((readColumn j).symm.trans ((congrArg (· / f) same).trans (readColumn l))))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective block injective

end FriedlandCyclicRectangle

namespace FriedlandCyclicRectangle

open FriedlandPeriodCore.CriticalAugmented FriedlandShiftedSquare Polynomial

private def atom {I : Type} [DecidableEq I] (i j : I) : ℂ := if j=i then 1 else 0

private theorem pick {I : Type} [Fintype I] [DecidableEq I] (i : I) (f : I→ℂ) :
    ∑ j,atom i j*f j=f i := by simp [atom,ite_mul,Finset.sum_ite_eq']

set_option maxHeartbeats 550000 in
/-- Each incidence supplies a root of the row polynomial. Padding by a
power of X gives all rows the same degree without changing the roots at
the nonzero evaluation nodes. -/
theorem from_sets (n b c f k : ℕ) (kn : k ≤ n) (fb : f ≤ b)
    (sets : Fin b → Finset (Fin c))
    (colCount : ∀ j, (Finset.univ.filter (fun i=>j ∈ sets i)).card=f)
    (rowBound : ∀ i,(sets i).card ≤ k) :
    Aug (n+2) b c 0 0 (c+k) ((n+1)*b-f) := by
  classical
  let I := Fin b
  let J := Fin c
  let A := Fin 2 ⊕ Fin n
  let V := J ⊕ Fin k
  let W := (I×Fin n) ⊕ Fin (b-f)
  let node (j : ℕ) : ℂ := (j:ℂ)+1
  let pole (j : ℕ) : ℂ := -((j:ℂ)+1)
  have nodes {m : ℕ} : Function.Injective (fun j : Fin m=>node j.val) := by
    intro i j eq;apply Fin.ext;dsimp only [node] at eq;exact_mod_cast add_right_cancel eq
  have poles {m : ℕ} : Function.Injective (fun j : Fin m=>pole j.val) := by
    intro i j eq;apply Fin.ext;dsimp only [pole] at eq;exact_mod_cast add_right_cancel (neg_inj.mp eq)
  have apart (i j : ℕ) : node i≠pole j := by
    intro eq
    dsimp only [node,pole] at eq
    have z : (i:ℂ)+j+2=0 := by linear_combination eq
    exact (show i+j+2≠0 by omega) (by exact_mod_cast z)
  have positive (j : ℕ) : node j≠0 := by dsimp only [node];exact_mod_cast (show j+1≠0 by omega)
  let s (j : J) := node j.val
  have si : Function.Injective s := nodes
  let P (i : I) : ℂ[X] := ∏ j ∈ sets i, (X-C (s j))
  let F (i : I) : ℂ[X] := X^(n-(sets i).card)*P i
  have monP (i : I) : (P i).Monic := monic_prod_X_sub_C s (sets i)
  have degree (i : I) : (F i).natDegree=n := by
    dsimp only [F]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (monP i).ne_zero,natDegree_X_pow]
    simp only [P,natDegree_finsetProd_X_sub_C_eq_card]
    exact Nat.sub_add_cancel ((rowBound i).trans kn)
  have mon (i : I) : (F i).Monic := (monic_X.pow _).mul (monP i)
  have roots (i : I) (j : J) : (F i).eval (s j)=0 ↔ j∈sets i := by
    have nz : s j≠0 := positive j.val
    simp only [F,eval_mul,eval_pow,eval_X,mul_eq_zero,pow_ne_zero _ nz,false_or,
      P,eval_prod,eval_sub,eval_C,Finset.prod_eq_zero_iff,sub_eq_zero,si.eq_iff]
    simp
  let bx : V→A→ℂ := fun v a => v.elim (fun j => a.elim ![1,s j^n] (fun h=>s j^h.val))
    (fun _ => a.elim ![0,1] (fun _=>0))
  let bz : V→J→ℂ := fun v => v.elim atom (fun h j=>(pole h.val-s j)⁻¹)
  let cx : W→A→ℂ := fun w a => w.elim (fun q => a.elim ![0,-(F q.1).coeff q.2.val] (atom q.2))
    (fun _ => a.elim ![1,0] (fun _=>0))
  let cy : W→I→ℂ := fun w => w.elim (fun q=>atom q.1) (fun l i=>(pole l.val-node i.val)⁻¹)
  have detects (H : A→I→J→ℂ)
      (left : ∀ t i,(∑ a,∑ j,bx t a*bz t j*H a i j)=0)
      (right : ∀ t j,(∑ a,∑ i,cx t a*cy t i*H a i j)=0) : H=0 := by
    let z (i : I) (j : J) := H (.inl 0) i j
    let g (i : I) (j : J) := H (.inl 1) i j
    have linear (i : I) (h : Fin n) (j : J) : H (.inr h) i j=(F i).coeff h.val*g i j := by
      have eq := right (.inl (i,h)) j
      simp only [cx,cy,Sum.elim_inl,mul_assoc,←Finset.mul_sum,pick] at eq
      dsimp only [A] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simp [pick] at eq
      dsimp only [g]
      linear_combination eq
    have plane (i : I) (j : J) : z i j+(F i).eval (s j)*g i j=0 := by
      have eq := left (.inl j) i
      simp only [bx,bz,Sum.elim_inl,mul_assoc,←Finset.mul_sum,pick] at eq
      dsimp only [A] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simp at eq
      rw [eval_monic n (F i) (degree i) (mon i)]
      dsimp only [z,g]
      simp_rw [linear i _ j] at eq
      dsimp only [g] at eq
      rw [add_mul,Finset.sum_mul]
      convert eq using 1
      ring_nf
    have rows (l : Fin (b-f)) (j : J) : (∑ i,z i j/(pole l.val-node i.val))=0 := by
      have eq := right (.inr l) j
      dsimp only [A,cx,cy,Sum.elim_inr] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simpa [z,div_eq_mul_inv,mul_comm] using eq
    have cols (h : Fin k) (i : I) : (∑ j,g i j/(pole h.val-s j))=0 := by
      have eq := left (.inr h) i
      dsimp only [A,bx,bz,Sum.elim_inr] at eq
      rw [Fintype.sum_sum_type,Fin.sum_univ_two] at eq
      simpa [g,div_eq_mul_inv,mul_comm] using eq
    have clear (j : J) : (fun i=>z i j)=0 := by
      let zeroRows := Finset.univ.filter (fun i=>j ∈ sets i)
      apply FriedlandCyclicSquare.supported_cauchy zeroRowsᶜ (fun l : Fin (b-f)=>pole l.val)
        (fun i : I=>node i.val) poles nodes (fun i l=>apart i.val l.val) _ _ _ (fun l=>rows l j)
      · simp only [Finset.card_compl,zeroRows,colCount,Fintype.card_fin,le_refl]
      · intro i miss
        have inside : j ∈ sets i := by simpa [zeroRows] using miss
        simpa only [(roots i j).mpr inside,zero_mul,add_zero] using plane i j
    have gone (i : I) : g i=0 := by
      apply FriedlandCyclicSquare.supported_cauchy (sets i) (fun h : Fin k=>pole h.val) s poles si
        (fun j h=>apart j.val h.val) (by simpa only [Fintype.card_fin] using rowBound i) _ _ (fun h=>cols h i)
      intro j miss
      have eq := plane i j
      rw [show z i j=0 from congrFun (clear j) i,zero_add] at eq
      exact (mul_eq_zero.mp eq).resolve_left (fun h=>miss ((roots i j).mp h))
    funext a i j
    have top : g i j=0 := congrFun (gone i) j
    cases a with
    | inl h =>
      fin_cases h
      · exact congrFun (clear j) i
      · exact top
    | inr h => simpa only [top,mul_zero,Pi.zero_apply] using linear i h j
  have out := relabel bx bz cx cy detects
  have count : b*n+(b-f)=(n+1)*b-f := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n b];omega
  simpa only [A,I,J,V,W,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_comm 2 n,count] using out

end FriedlandCyclicRectangle

namespace FriedlandCyclicRectangle

open FriedlandPeriodCore.CriticalAugmented

/-- Every rectangular incidence budget yields a true pure augmented span.
The same construction works with zero column count, saving or surplus. -/
theorem rectangle (n b c f k : ℕ) (hb : 0<b) (kn : k≤n) (fit : f≤b) (cap : f*c≤k*b) :
    Aug (n+2) b c 0 0 (c+k) ((n+1)*b-f) := by
  obtain ⟨sets,full,small⟩ := incidence b c f k hb fit cap
  exact from_sets n b c f k kn fit sets full small

/-- The equivalent format using the first dimension a directly. -/
theorem pure_rectangle (a b c f k : ℕ) (ha : 2≤a) (hb : 0<b) (_hc : 0<c)
    (kn : k≤a-2) (fit : f≤b) (cap : f*c≤k*b) :
    Aug a b c 0 0 (c+k) ((a-1)*b-f) := by
  simpa only [Nat.sub_add_cancel ha,show a-2+1=a-1 by omega] using
    rectangle (a-2) b c f k hb kn fit cap

end FriedlandCyclicRectangle


namespace FriedlandCyclicRectangle

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

/-- A full extra middle-axis slice absorbs b missing third fibres.
Consequently the incidence construction also handles savings larger
than the number of middle coordinates. -/
theorem all_savings (a b c f k : ℕ) (ha : 2 ≤ a) (hb : 0 < b)
    (excess : k ≤ a-2) (capacity : f*c ≤ k*b) :
    Aug a b c 0 0 (c+k) ((a-1)*b-f) := by
  induction a using Nat.strong_induction_on generalizing k f with
  | h a ih =>
    by_cases within : f ≤ b
    · simpa only [Nat.sub_add_cancel ha,show a-2+1=a-1 by omega] using
        rectangle (a-2) b c f k hb excess within capacity
    by_cases empty : c=0
    · subst c;exact swap_last_two (empty_middle _ _ _ _ _ _)
    have kc : c < k := by
      by_contra! nope
      have left:=Nat.mul_lt_mul_of_pos_right (show b < f by omega) (show 0 < c by omega)
      have right:=Nat.mul_le_mul_right b nope
      nlinarith only [left,right,capacity]
    have fc : b ≤ f := by omega
    have fit : (f-b)*c ≤ (k-c)*b := by
      nlinarith only [capacity,congrArg (·*c) (Nat.sub_add_cancel fc),congrArg (·*b) (Nat.sub_add_cancel kc.le)]
    have lower:=ih (a-1) (by omega) (f-b) (k-c) (by omega) (by omega) fit
    have extra : Aug 1 b c 0 (0+0) c 0 := matrix_leaf (by simp)
    have joined:=split_first (α:=0) (r₁:=0) (r₂:=0) lower extra
    have sides : a-1-1+1=a-1 := by omega
    have counts : (a-1-1)*b-(f-b)=(a-1)*b-f := by
      have e:=congrArg (·*b) sides
      rw [Nat.add_mul,Nat.one_mul] at e
      omega
    simpa only [Nat.add_zero,Nat.zero_add,Nat.sub_add_cancel (show 1 ≤ a by omega),counts,
      show c+(k-c)+c=c+k by omega] using joined

/-- There is no lower width threshold for a shifted square of this form. -/
theorem unrestricted_square (n K : ℕ) (positive : 0 < K) :
    Aug (n+2) K K 0 0 (K+n) ((n+1)*K-n) := by
  simpa only [show n+2-1=n+1 by omega] using
    all_savings (n+2) K K n n (by omega) positive (by omega) le_rfl

end FriedlandCyclicRectangle


example : FriedlandPeriodCore.CriticalAugmented.Aug 11 5 5 0 0 14 41 := FriedlandCyclicRectangle.unrestricted_square 9 5 (by decide)
example : FriedlandPeriodCore.CriticalAugmented.Aug 12 4 5 0 0 14 37 := FriedlandCyclicRectangle.all_savings 12 4 5 7 9 (by decide) (by decide) (by decide) (by decide)

#print axioms FriedlandCyclicRectangle.all_savings
#print axioms FriedlandCyclicRectangle.unrestricted_square
