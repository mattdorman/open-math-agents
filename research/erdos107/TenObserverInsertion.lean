import TenObserverGateData
import TenObserverGateRefutation
import OneCrossingProfiles
import WedgeTenData

/-! # Saturation of the losing ten-observer order type by a clear insertion

Retain the nineteen stationary seed vertices and the ten old points of the
losing wall, with their signed order type, in any real realization. If an
eleventh opposite point does not belong to a convex seven, it crosses the
chord from flanks 2, 3, and 4. Its entire set of crossing flanks is an
initial segment of the seventeen. The stationary seed and thirteen old
points in the unrestricted problem do not have this prescribed ten-point
subconfiguration as a hypothesis.
-/
namespace E107TenObserverGate
open Finset
open E107MutationSaturation (Point orient Signed)
open E107JointInsertion (Rule demands turn SideOK)
open E107ManyWedgeCertificate (referenceTurn coordinate)
open E107NormalizedInsertion (Audit Compatible actual)
open E107ZeroCrossing (segments_meet_iff)

def original (i : Label) : E107WedgeTen.I := Fin.ofNat 33 (if i.val<23 then i.val else i.val+3)

def MatchesTen (p : Label→Point) : Prop := ∀ i j k : Label, i.val<29 → j.val<29 → k.val<29 →
  E107WedgeTen.turn (original i) (original j) (original k)≠0 →
  0 < (E107WedgeTen.turn (original i) (original j) (original k):ℝ) * orient (p i) (p j) (p k)

def Ordinary (p : Label→Point) : Prop := ∀ i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0

def Witness (p : Label→Point) : Prop := ∃ g : Fin 7→Label, Function.Injective g ∧
  (∃ j, g j=29) ∧ ConvexIndependent ℝ (p ∘ g)

abbrev Wing (i : Label) : Prop := 2 ≤ i.val ∧ i.val < 19
def Crosses (p : Label→Point) (i : Label) : Prop :=
  ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p i) (p 29))

private theorem coordinate_data : ∀ i : Label, i.val<29 →
    coordinate Left.coords i=E107WedgeTen.afterPoint (original i) := by decide +kernel

private theorem ref_eq {i j k : Label} (hi : i.val<29) (hj : j.val<29) (hk : k.val<29) :
    referenceTurn Left.coords i j k=E107WedgeTen.turn (original i) (original j) (original k) := by
  simp only [referenceTurn,E107WedgeTen.turn,E107WedgeTen.zdet,coordinate_data i hi,coordinate_data j hj,coordinate_data k hk]

private theorem compatible (p : Label→Point) (gate : Label) (side : Bool) (lo : orient (p 0) (p 1) (p 29)<0)
    (c : actual p (0,gate,29)=side) (a : actual p (1,gate,29)=side) : Compatible (substitute gate side) (actual p) := by
  rintro ⟨⟨i,j,k⟩,s⟩ h
  change actual p (i,j,k)=s at h
  dsimp only [substitute]
  split
  · rename_i test
    obtain ⟨rfl,rfl,rfl⟩:=test
    have neg : actual p (0,1,29)=false := decide_eq_false lo.not_gt
    have eq := h.symm.trans neg
    change (!s)=true
    rw [eq];rfl
  · split
    · rename_i test
      obtain ⟨rfl|rfl,rfl,rfl⟩:=test
      · change (s==side)=true
        simp [h.symm.trans c]
      · change (s==side)=true
        simp [h.symm.trans a]
    · exact h

private theorem use_gate {rules : List (Rule 30)} {gate : Label} {side : Bool}
    (audit : Audit 29 Left.coords rules (substitute gate side)) (p : Label→Point)
    (same : MatchesTen p) (gp : Ordinary p) (lo : orient (p 0) (p 1) (p 29)<0)
    (c : actual p (0,gate,29)=side) (a : actual p (1,gate,29)=side) : Witness p := by
  have pins : ∀ r∈rules, ∀ l∈demands 29 r, Signed l.2 (turn p l.1) := by
    intro r hr l hl
    have small : l.1.1.val<29 ∧ l.1.2.1.val<29 ∧ l.1.2.2.val<29 := by
      simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hl).2
    have ref:=audit.reference_checks hr hl
    rcases l with ⟨⟨i,j,k⟩,s⟩
    rw [ref_eq small.1 small.2.1 small.2.2] at ref
    cases s
    · change E107WedgeTen.turn (original i) (original j) (original k)<0 at ref
      change orient (p i) (p j) (p k)<0
      exact neg_of_mul_pos_right (same i j k small.1 small.2.1 small.2.2 ref.ne)
        (by exact_mod_cast ref.le)
    · change 0<E107WedgeTen.turn (original i) (original j) (original k) at ref
      change 0<orient (p i) (p j) (p k)
      exact (mul_pos_iff_of_pos_left (show (0:ℝ)<E107WedgeTen.turn (original i) (original j) (original k)
        by exact_mod_cast ref)).mp (same i j k small.1 small.2.1 small.2.2 ref.ne')
  have ok : ∀ r∈rules, SideOK p r := by
    intro r hr
    cases r with
    | radial => trivial
    | cyclic => trivial
    | halfplane i j k =>
      rcases audit.ranked_halfplanes hr with ⟨a,b,high⟩|⟨_,high,larger⟩
      · have ei : i=0 := Fin.ext a
        have ej : j=1 := Fin.ext b
        have ek : k=29 := Fin.ext (by have:=k.isLt; omega)
        simpa only [SideOK,ei,ej,ek] using lo
      · have:=k.isLt
        omega
  obtain ⟨g,injection,⟨j,fresh⟩,seven⟩:=E107NormalizedInsertion.force audit p
    (compatible p gate side lo c a) pins (fun i j k ij ik jk _=>gp i j k ij ik jk) ok
  have eq : g j=29 := Fin.ext (by have:=(g j).isLt; omega)
  exact ⟨g,injection,⟨j,eq⟩,seven⟩

private theorem left : Audit 29 Left.coords Left.rules (substitute 2 false) :=
  E107NormalizedInsertion.of_refutation 29 Left.coords Left.rules Left.variables Left.sub Left.formula
    LeftProof.certificate Left.sources

private theorem right : Audit 29 Left.coords Right.rules (substitute 4 true) :=
  E107NormalizedInsertion.of_refutation 29 Right.coords Right.rules Right.variables Right.sub Right.formula
    RightProof.certificate Right.sources

private theorem old_positive {p : Label→Point} (same : MatchesTen p) {i j k : Label}
    (a : i.val<29) (b : j.val<29) (c : k.val<29)
    (positive : 0<E107WedgeTen.turn (original i) (original j) (original k)) : 0<orient (p i) (p j) (p k) :=
  (mul_pos_iff_of_pos_left (show (0:ℝ)<E107WedgeTen.turn (original i) (original j) (original k) by exact_mod_cast positive)).mp
    (same i j k a b c positive.ne')

private theorem stock : ∀ i : Label, Wing i →
    0<E107WedgeTen.turn (original 0) (original 1) (original i) ∧
    (2 < i → 0<E107WedgeTen.turn (original 1) (original 2) (original i)) ∧
    (∀ j : Label, Wing j → i<j → 0<E107WedgeTen.turn (original 0) (original i) (original j)) := by
  unfold Wing
  decide +kernel

/-- At an avoiding insertion, every flank is positive at anchor 1 and
flank 4 is negative at anchor 0. Both inequalities are global in the
realization space of the fixed twenty-nine-point order type. -/
theorem gates {p : Label→Point} (same : MatchesTen p) (gp : Ordinary p)
    (lo : orient (p 0) (p 1) (p 29)<0) (avoids : ¬Witness p) :
    orient (p 0) (p 4) (p 29)<0 ∧ ∀ i, Wing i → 0<orient (p 1) (p i) (p 29) := by
  have above (i : Label) (wi : Wing i) := old_positive same (by decide : (0:Label).val<29)
    (by decide : (1:Label).val<29) (wi.2.trans (by decide)) (stock i wi).1
  have rising (i : Label) (wi : Wing i) : orient (p 0) (p i) (p 29) < orient (p 1) (p i) (p 29) := by
    have id : orient (p 1) (p i) (p 29) - orient (p 0) (p i) (p 29)=
        orient (p 0) (p 1) (p i)-orient (p 0) (p 1) (p 29) := by unfold orient;ring
    exact sub_pos.mp (id.trans_gt (sub_pos.mpr (lo.trans (above i wi))))
  have near : orient (p 0) (p 4) (p 29)<0 := by
    by_contra no
    have h:=lt_of_le_of_ne (le_of_not_gt no) (gp 0 4 29 (by decide) (by decide) (by decide)).symm
    exact avoids (use_gate right p same gp lo (decide_eq_true h)
      (decide_eq_true (h.trans (rising 4 (by decide)))))
  have far : 0<orient (p 1) (p 2) (p 29) := by
    by_contra no
    have h:=lt_of_le_of_ne (le_of_not_gt no) (gp 1 2 29 (by decide) (by decide) (by decide))
    exact avoids (use_gate left p same gp lo (decide_eq_false (((rising 2 (by decide)).trans h).not_gt))
      (decide_eq_false h.not_gt))
  refine ⟨near,?_⟩
  intro i wi
  rcases eq_or_lt_of_le (show (2 : Label) ≤ i from wi.1) with eq|later
  · exact eq ▸ far
  · exact E107OneCrossing.later_positive (above 2 (by decide)) (above i wi) lo
      (old_positive same (by decide) (by decide) (wi.2.trans (by decide)) ((stock i wi).2.1 later)) far

/-- Avoidance requires an initial segment of crossed flanks containing
2, 3 and 4. In particular every eleventh point with zero, one or two
crossings produces a stationary convex seven that contains it. -/
theorem avoiding_prefix {p : Label→Point} (same : MatchesTen p) (gp : Ordinary p)
    (lo : orient (p 0) (p 1) (p 29)<0) (avoids : ¬Witness p) :
    (∀ i, Wing i → i≤4 → Crosses p i) ∧ (∀ i j, Wing i → Wing j → i<j → Crosses p j → Crosses p i) := by
  obtain ⟨near,far⟩:=gates same gp lo avoids
  have high (i : Label) (wi : Wing i) := old_positive same (by decide : (0:Label).val<29)
    (by decide : (1:Label).val<29) (wi.2.trans (by decide)) (stock i wi).1
  have extend (i j : Label) (wi : Wing i) (wj : Wing j) (ij : i<j) (hit : Crosses p j) : Crosses p i := by
    have left := (segments_meet_iff (high j wj) lo).mp hit
    have ordered := old_positive same (by decide : (0:Label).val<29) (wi.2.trans (by decide))
      (wj.2.trans (by decide)) ((stock i wi).2.2 j wj ij)
    exact (segments_meet_iff (high i wi) lo).mpr
      ⟨E107OneCrossing.earlier_negative (high j wj) (high i wi) lo ordered left.1,far i wi⟩
  refine ⟨?_,extend⟩
  have four := (segments_meet_iff (high 4 (by decide : Wing 4)) lo).mpr ⟨near,far 4 (by decide)⟩
  intro i wi upper
  rcases lt_or_eq_of_le upper with lt|rfl
  · exact extend i 4 wi (by decide) lt four
  · exact four

theorem clear_flank_forces {p : Label→Point} (same : MatchesTen p) (gp : Ordinary p)
    (lo : orient (p 0) (p 1) (p 29)<0) {i : Label} (wi : Wing i) (early : i≤4) (clear : ¬Crosses p i) :
    Witness p := Classical.byContradiction fun avoids=>clear ((avoiding_prefix same gp lo avoids).1 i wi early)

#print axioms gates
#print axioms avoiding_prefix
#print axioms clear_flank_forces
end E107TenObserverGate
