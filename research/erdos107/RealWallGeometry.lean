import ArbitraryOldCoverage
import QuartetNecessity
import SplitRegistered

/-! # Convex position at the two ends of a real wall

The determinant predicate on seven indexed vertices is equivalent to
convex independence of those same seven real points. This equivalence
uses distinct abscissae and noncollinearity and preserves the labels of
both surviving and newly convex heptagons. -/
namespace E107RealWallGeometry
open Finset E107RationalWall E107RealWallEdge E107ArbitraryOldCoverage
open E107MutationSaturation (Point orient)
open scoped Classical

private def point {m : ℕ} (x y : Fin m → ℝ) (i : Fin m) : Point := (x i,y i)

noncomputable def vertices {m : ℕ} (x y : Fin m → ℝ) (S : Finset (Fin m)) : Finset Point :=
  S.image (point x y)

/-- Ordinary convex independence of the selected real points. -/
def InConvexPosition {m : ℕ} (x y : Fin m → ℝ) (S : Finset (Fin m)) : Prop :=
  ConvexIndependent ℝ ((↑) : ↥(vertices x y S : Set Point) → Point)

private theorem turn_eq {m : ℕ} (b : Fin m) (x y : Fin m → ℝ) (v : ℝ) (i j k : Fin m) :
    orient (point x y i) (point x y j) (point x y k) = turn b false (x,y,v) i j k := by
  simp [point,orient,turn,height]

/-- The two predicates refer to exactly the same seven vertices. -/
theorem polygon_iff_convex {m : ℕ} (b : Fin m) (x y : Fin m → ℝ) (v : ℝ)
    (S : Finset (Fin m)) (size : S.card=7) (order : StrictMono x)
    (regular : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → turn b false (x,y,v) i j k ≠ 0) :
    Polygon b (x,y,v) S ↔ InConvexPosition x y S := by
  classical
  let p := point x y
  let H := vertices x y S
  have inj : Function.Injective p := fun _ _ eq => order.injective (congrArg Prod.fst eq)
  have member {i : Fin m} (hi : i∈S) : p i∈H := mem_image_of_mem _ hi
  have eq (i j k l : Fin m) : E107QuartetNecessity.four (p i) (p j) (p k) (p l) =
      turn b false (x,y,v) i j k * turn b false (x,y,v) i j l *
      turn b false (x,y,v) i k l * turn b false (x,y,v) j k l := by
    simp only [E107QuartetNecessity.four,p,turn_eq b x y v]
  constructor
  · intro h
    have count : H.card=7 := (card_image_of_injective _ inj).trans size
    have distinct : Set.InjOn Prod.fst (H : Set Point) := by
      intro u hu w hw same
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      exact congrArg p (order.injective same)
    have gp : E107FixedSwapStationary.GeneralOn (H : Set Point) := by
      intro u hu z hz w hw uz uw zw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      obtain ⟨k,_,rfl⟩ := mem_image.mp hw
      rw [show orient (p i) (p j) (p k)=turn b false (x,y,v) i j k from turn_eq ..]
      exact regular i j k (fun h=>uz (congrArg p h)) (fun h=>uw (congrArg p h))
        (fun h=>zw (congrArg p h))
    apply E107SplitRegistered.independent_of_quartets count distinct gp
    intro u hu w hw z hz t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    change 0 ≤ E107QuartetNecessity.four (p i) (p j) (p k) (p l)
    rw [eq]
    exact h i hi j hj k hk l hl
  · intro ind i hi j hj k hk l hl
    have h := E107QuartetNecessity.nonnegative (S := (H : Set Point)) ind
      (member hi) (member hj) (member hk) (member hl)
    exact eq i j k l ▸ h

/-- A surviving label set is convex at both endpoints. A replacement
contains the changing triple and is convex only at the second endpoint. -/
def ConvexSurvivesOrGains {m : ℕ} (a b c : Fin m) (x y : Fin m → ℝ) (v : ℝ) : Prop :=
  let z := height b true (x,y,v)
  (∃ S : Finset (Fin m), S.card=7 ∧ InConvexPosition x y S ∧ InConvexPosition x z S) ∨
   ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m)) ⊆ S ∧
      InConvexPosition x z S ∧ ¬InConvexPosition x y S

theorem survives_or_gains_iff {m : ℕ} (a b c : Fin m) (x y : Fin m → ℝ) (v : ℝ)
    (order : StrictMono x) (single : Single b (x,y,v) {a,b,c}) :
    SurvivesOrGains a b c x y v ↔ ConvexSurvivesOrGains a b c x y v := by
  let z := height b true (x,y,v)
  have gp (i j k : Fin m) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      turn b false (x,y,v) i j k ≠ 0 ∧ turn b true (x,y,v) i j k ≠ 0 := by
    have h := single i j k ij ik jk
    have ne : turn b false (x,y,v) i j k * turn b true (x,y,v) i j k ≠ 0 := by
      change (if _ then _ else _) at h
      split at h <;> first | exact h.ne | exact h.ne'
    exact mul_ne_zero_iff.mp ne
  have old (S) (seven : S.card=7) := polygon_iff_convex b x y v S seven order
    (fun i j k ij ik jk => (gp i j k ij ik jk).1)
  have new (S) (seven : S.card=7) := polygon_iff_convex b x z v S seven order (by
    intro i j k ij ik jk
    simpa [turn,height,z] using (gp i j k ij ik jk).2)
  unfold SurvivesOrGains ConvexSurvivesOrGains
  apply or_congr
  · exact exists_congr (fun S => and_congr_right (fun seven => and_congr (old S seven) (new S seven)))
  · exact exists_congr (fun S => and_congr_right (fun seven => and_congr_right
      (fun _ => and_congr (new S seven) (not_congr (old S seven)))))

#print axioms polygon_iff_convex
#print axioms survives_or_gains_iff
end E107RealWallGeometry
