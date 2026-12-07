import HeptagonFan

/-! # Positive diagonal exchanges for heptagon orientation tests

The two diagonal brackets of a rooted quadrilateral have a strictly
positive product when its four side brackets are positive. Exchanging
the tested diagonal therefore preserves the entire test. -/
namespace E107HeptagonFan
open E107MutationSaturation (Point orient)

/-- Choose a cyclic rotation starting at the least label. -/
def cyclicTriple (a b c : Slot) : Triple :=
  if a ≤ b ∧ a ≤ c then (a,b,c) else if b ≤ c then (b,c,a) else (c,a,b)

private theorem turn_cyclic (v : Slot → Point) (a b c : Slot) :
    turn v (cyclicTriple a b c) = orient (v a) (v b) (v c) := by
  unfold cyclicTriple
  split
  · rfl
  · split <;> unfold turn orient <;> dsimp <;> ring

structure Exchange where
  root : Slot
  a : Slot
  b : Slot
  c : Slot
  d : Slot

def Exchange.sides (x : Exchange) : Finset Triple :=
  {cyclicTriple x.root x.a x.b, cyclicTriple x.root x.b x.c,
   cyclicTriple x.root x.c x.d, cyclicTriple x.root x.a x.d}

def Exchange.ac (x : Exchange) := cyclicTriple x.root x.a x.c
def Exchange.bd (x : Exchange) := cyclicTriple x.root x.b x.d

def Passes (v : Slot → Point) (B : Finset Triple) := ∀ t∈B, 0 < turn v t

private theorem diagonal (v : Slot → Point) (x : Exchange) (h : Passes v x.sides) :
    (0 < turn v x.ac) ↔ (0 < turn v x.bd) := by
  obtain ⟨o,a,b,c,d⟩ := x
  have pos a' b' (e : cyclicTriple o a' b' ∈ Exchange.sides ⟨o,a,b,c,d⟩) :
      0 < orient (v o) (v a') (v b') := by simpa only [turn_cyclic] using h _ e
  have ab := pos a b (by simp [Exchange.sides])
  have bc := pos b c (by simp [Exchange.sides])
  have cd := pos c d (by simp [Exchange.sides])
  have ad := pos a d (by simp [Exchange.sides])
  have eq : orient (v o) (v a) (v c) * orient (v o) (v b) (v d) =
      orient (v o) (v a) (v b) * orient (v o) (v c) (v d) +
      orient (v o) (v a) (v d) * orient (v o) (v b) (v c) := by unfold orient; ring
  have prod := eq.trans_gt (add_pos (mul_pos ab cd) (mul_pos ad bc))
  simp only [Exchange.ac,Exchange.bd,turn_cyclic]
  exact ⟨fun l=>(mul_pos_iff_of_pos_left l).mp prod,fun r=>(mul_pos_iff_of_pos_right r).mp prod⟩

theorem exchange_pass (v : Slot → Point) (x : Exchange) {B : Finset Triple}
    (sides : x.sides ⊆ B) :
    Passes v (insert x.ac B) ↔ Passes v (insert x.bd B) := by
  have insert_iff (t : Triple) : Passes v (insert t B) ↔ 0 < turn v t ∧ Passes v B := by
    simp [Passes]
  rw [insert_iff,insert_iff]
  constructor
  · rintro ⟨l,base⟩
    exact ⟨(diagonal v x (fun t ht=>base t (sides ht))).mp l,base⟩
  · rintro ⟨r,base⟩
    exact ⟨(diagonal v x (fun t ht=>base t (sides ht))).mpr r,base⟩

def fanBasis : Finset Triple := Finset.univ.image rows

/-- Exchange derivations have no assumptions about the realized points. -/
inductive Certified : Finset Triple → Prop where
  | fan : Certified fanBasis
  | forward (x : Exchange) {B : Finset Triple} (sides : x.sides ⊆ B) :
      Certified (insert x.ac B) → Certified (insert x.bd B)
  | reverse (x : Exchange) {B : Finset Triple} (sides : x.sides ⊆ B) :
      Certified (insert x.bd B) → Certified (insert x.ac B)

theorem certified_iff {B : Finset Triple} (proof : Certified B) (v : Slot → Point) :
    Passes v B ↔ ∀i j k, i<j → j<k → 0 < orient (v i) (v j) (v k) := by
  induction proof with
  | fan => simpa [Passes,fanBasis] using positive_iff v
  | forward x sides _ ih => exact (exchange_pass v x sides).symm.trans ih
  | reverse x sides _ ih => exact (exchange_pass v x sides).trans ih

theorem certified_convex {B : Finset Triple} (proof : Certified B) (v : Slot → Point)
    (passes : Passes v B) : ConvexIndependent ℝ v :=
  E107MutationSaturation.convex_of_order ((certified_iff proof v).mp passes)

/-- One exchange step; a missing source diagonal or side rejects the derivation. -/
def exchangeStep (B : Finset Triple) (spec : Bool × Exchange) : Option (Finset Triple) :=
  let x := spec.2
  let old := if spec.1 then x.ac else x.bd
  let new := if spec.1 then x.bd else x.ac
  let shared := B.erase old
  if old∈B ∧ x.sides ⊆ shared then some (insert new shared) else none

private theorem step_sound {B C : Finset Triple} (cert : Certified B) {spec : Bool × Exchange}
    (step : exchangeStep B spec = some C) : Certified C := by
  obtain ⟨direction,x⟩ := spec
  cases direction <;> simp only [exchangeStep,Bool.false_eq_true,if_false,if_true] at step
  · split at step
    next h =>
      cases step
      exact .reverse x h.2 (by rwa [Finset.insert_erase h.1])
    next => contradiction
  · split at step
    next h =>
      cases step
      exact .forward x h.2 (by rwa [Finset.insert_erase h.1])
    next => contradiction

/-- Replay a list of diagonal swaps, choosing `true` for AC to BD. -/
def replay (B : Finset Triple) : List (Bool × Exchange) → Option (Finset Triple)
  | [] => some B
  | s::steps => (exchangeStep B s).bind (fun C=>replay C steps)

theorem replay_sound {B C : Finset Triple} (basis : Certified B) {path : List (Bool × Exchange)}
    (ok : replay B path = some C) : Certified C := by
  induction path generalizing B with
  | nil =>
    have eq : B=C := Option.some.inj ok
    rwa [←eq]
  | cons s steps ih =>
    cases h : exchangeStep B s with
    | none => simp [replay,h] at ok
    | some D => exact ih (step_sound basis h) (by simpa [replay,h] using ok)

/-- A kernel-checked exchange path makes the resulting list usable as a
mixed constant/signed-literal convex-heptagon exclusion. -/
theorem valid_exchange_clause (v : Slot → Point) (avoid : ¬ConvexIndependent ℝ v)
    (valuation : Sat.Valuation) (ts : List Triple) (cert : Certified ts.toFinset)
    (encode : Triple → Option Sat.Literal)
    (interpreted : ∀t∈ts, match encode t with
      | none => 0 < turn v t
      | some l => valuation.neg l → 0 < turn v t) :
    valuation.satisfies (ts.filterMap encode) := by
  apply clause_of_failure
  intro falseLits
  apply avoid (certified_convex cert v ?_)
  intro t contained
  have ht : t∈ts := List.mem_toFinset.mp contained
  have h := interpreted t ht
  cases eq : encode t with
  | none => simpa only [eq] using h
  | some l =>
    simp only [eq] at h
    exact h (falseLits l (List.mem_filterMap.mpr ⟨t,ht,eq⟩))

#print axioms replay_sound
#print axioms valid_exchange_clause

#print axioms exchange_pass
#print axioms certified_iff
#print axioms certified_convex
end E107HeptagonFan
