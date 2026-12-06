import ManyWedgeRayOrder
import SixWedgeCertificate
import WedgeTenWall

/-! # Five specified wedge observers and six arbitrary insertions

With the stationary orientation comparisons of the five-observer seed,
six arbitrary points on the old side force a seven that survives the
wall. Five arbitrary points do not suffice for this same signature.
The lower example uses the first four and the last of the thirteen
original observers as its fixed five, then takes observers 7 through
11 (numbering from zero) as its five additional points.
-/
namespace E107SixWedgeSurvival
open Finset E107WallInterpolation E107RealWallEdge E107RationalWall E107RealWallGeometry
open E107SixWedgeCertificate (Label base rules coords audit)
open E107ManyWedgeCertificate (coordinate referenceTurn)
open E107ManyWedgeWall (MatchesStationary)
open E107MutationSaturation (Point orient)
open E107OldChainCriterion (HasSeven)
open scoped Classical

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : E107ManyWedgeWall.Audit (0:Label) 1 24 (referenceTurn coords) base rules := by
  check_wedge_rows 8192

/-- The proof omits the turn of the moving point on the secant of the two swapped rays. -/
theorem avoids_twins {r : E107JointInsertion.Rule 31} (hr : r∈rules) {d : E107JointInsertion.Literal 31}
    (hd : d∈E107JointInsertion.demands base r) :
    ¬E107ManyWedgeWall.CyclicMatch d.1 4 5 24 ∧ ¬E107ManyWedgeWall.CyclicMatch d.1 5 4 24 := by
  constructor <;> apply E107ManyWedgeWall.omits_straddling_secant checked <;> first
    | exact hr
    | exact hd
    | decide +kernel

/-- The forced seven contains an inserted point in both endpoint drawings. -/
theorem six_survive {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 24) (bc : f 24 < f 0) (rise : y (f 24)<v)
    (positive : 0 < turn (f 24) false (x,y,v) (f 1) (f 24) (f 0))
    (single : Single (f 24) (x,y,v) {f 1,f 24,f 0})
    (pattern : MatchesStationary 0 1 24 base rules (place x y ∘ f))
    (below : ∀ i : Label, base ≤ i.val → turn (f 24) false (x,y,v) (f 0) (f 1) (f i)<0) :
    ∃ S ⊆ univ.map f, (∃ i : Label, base ≤ i.val ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 24) true (x,y,v)) S := by
  apply E107ManyWedgeWall.survives checked audit.sources_valid audit.no_assignment _ (by decide)
    (by decide) (by decide) f order ab bc rise positive single pattern below
  intro u w z hr
  rcases audit.ranked_halfplanes hr with ⟨hu,hw,hz⟩|⟨hu,hz,hzw⟩
  · exact Or.inl ⟨Fin.ext hu,Fin.ext hw,hz⟩
  · exact Or.inr ⟨Fin.ext hu,hz,hzw⟩

/-- Embed the fixed 25 and the five lower-example insertions in the
original drawing. The last available label restores one middle-class point. -/
def original (i : Label) : E107WedgeTen.I :=
  if i.val<23 then Fin.castLE (by decide) i else if i.val=23 then 31 else if i.val=24 then 32
  else if h : i.val<30 then ⟨i.val+1,by omega⟩ else 23

def fixedLabels : Finset E107WedgeTen.I := (univ.filter (fun i : Label => i.val<base)).image original
def extraFive : Finset E107WedgeTen.I := univ.filter (fun i => 26 ≤ i.val ∧ i.val<31)

set_option maxHeartbeats 0 in
theorem original_labels :
    (∀ i j : Label, original i=original j → i=j) ∧
    (univ.filter (fun i : Label => base ≤ i.val ∧ i.val<30)).image original = extraFive ∧
    (univ.filter (fun i : Label => i.val<30)).image original = fixedLabels ∪ extraFive ∧
    (∀ i : Label, base ≤ i.val → E107WedgeTen.turn 0 1 (original i)<0) := by decide +kernel

set_option maxHeartbeats 0 in
theorem original_data :
    (∀ i : Label, i.val<base → coordinate coords i = E107WedgeTen.afterPoint (original i)) ∧
    (∀ i : Label, i.val<24 → original i≠32) ∧
    fixedLabels.card=25 ∧ extraFive.card=5 ∧ Disjoint fixedLabels extraFive ∧
    (∀ j ∈ extraFive, E107WedgeTen.turn 0 1 j<0) ∧
    fixedLabels ∪ extraFive = E107WedgeTen.drawingLabels E107WedgeTen.ten := by decide +kernel

/-- The starting drawing of the lower example obeys the very stationary
comparisons used by the six-insertion upper result. -/
theorem same_signature :
    MatchesStationary 0 1 24 base rules (E107WedgeTen.priorPt ∘ original) := by
  apply E107ManyWedgeWall.matches_stationary_of_type checked
  intro i j k hi hj hk nz
  have same (l : Label) (small : l.val<24) : E107WedgeTen.priorPt (original l) =
      E107WedgeTen.plane (coordinate coords l) := by
    change E107WedgeTen.plane (E107WedgeTen.beforePoint (original l)) = _
    rw [E107WedgeTen.beforePoint,if_neg (original_data.2.1 l small),←original_data.1 l (by change l.val<25; omega)]
  simp only [Function.comp_apply,same _ hi,same _ hj,same _ hk,E107WedgeTen.cast_det]
  change 0 < (referenceTurn coords i j k : ℝ) * (referenceTurn coords i j k : ℝ)
  exact mul_self_pos.mpr (by exact_mod_cast nz)

/-- For this realization, five additional old points permit loss of the
last heptagon at the wall, so the sufficient number six is sharp. -/
theorem five_more_can_lose :
    HasSeven ((fixedLabels ∪ extraFive).image E107WedgeTen.priorPt) ∧
      ¬HasSeven ((fixedLabels ∪ extraFive).image E107WedgeTen.pt) := by
  rw [original_data.2.2.2.2.2.2]
  exact E107WedgeTen.ten_lose.2.2

#print axioms checked
#print axioms avoids_twins
#print axioms six_survive
#print axioms original_labels
#print axioms original_data
#print axioms same_signature
#print axioms five_more_can_lose
end E107SixWedgeSurvival
