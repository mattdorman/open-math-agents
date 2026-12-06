import ZeroCrossingStationary

/-! # All fixed triples that transfer across the moving point

In this nineteen-point stationary order type, the secant of the swapped
pair is the only stationary secant that separates the anchors. Every
true reference turn of the twenty-point seed, apart from that pair with
the moving label, passes the stationary interpolation check.
-/
namespace E107OneCrossingSeed
open E107JointInsertion (Rule Literal Triple demands)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossing (Label)
open E107ZeroCrossingSources (coords)

def ambiguous (t : Triple 33) : Bool :=
  let members := [t.1,t.2.1,t.2.2]
  members.contains 4 && members.contains 5 && members.contains 19

private def label (i : Fin 20) : Label := ⟨i.val,lt_trans i.isLt (by decide)⟩

set_option maxHeartbeats 0 in
theorem template : ∀ i j k : Fin 20, ∀ s : Bool,
    (if s then 0<referenceTurn coords (label i) (label j) (label k)
     else referenceTurn coords (label i) (label j) (label k)<0) →
    ambiguous (label i,label j,label k)=false →
    E107ManyWedgeWall.audited (0:Label) 1 19 (referenceTurn coords) ((label i,label j,label k),s)=true := by
  decide +kernel

def TrueRows (rules : List (Rule 33)) : Prop := ∀ r∈rules, ∀ d∈demands 20 r,
  if d.2 then 0<referenceTurn coords d.1.1 d.1.2.1 d.1.2.2 else referenceTurn coords d.1.1 d.1.2.1 d.1.2.2<0

def AvoidsTwins (rules : List (Rule 33)) : Prop := ∀ r∈rules, ∀ d∈demands 20 r, ambiguous d.1=false

theorem audit_of_true_rows {rules : List (Rule 33)} (truth : TrueRows rules) (avoids : AvoidsTwins rules) :
    E107ManyWedgeWall.Audit (0:Label) 1 19 (referenceTurn coords) 20 rules := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  rintro ⟨⟨i,j,k⟩,s⟩ hd
  have bounds : i.val<20 ∧ j.val<20 ∧ k.val<20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  exact template ⟨i.val,bounds.1⟩ ⟨j.val,bounds.2.1⟩ ⟨k.val,bounds.2.2⟩ s (truth _ hr _ hd) (avoids _ hr _ hd)

#print axioms template
#print axioms audit_of_true_rows
end E107OneCrossingSeed
