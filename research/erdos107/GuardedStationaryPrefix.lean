import StationaryInsertionSource

/-! # Stationary geometric clauses with every orientation variable exposed

Base zero leaves all comparisons in the raw row, allowing selected seed
orientations to remain variable. For a failed cyclic row the separate
base-twenty shape check still places an opposite-side vertex in the seven. -/
namespace E107GuardedStationaryPrefix
open E107ZeroCrossing (Label Ordinary Below Ordered)
open E107JointInsertion (Rule Triple Literal valid vertex SideOK)
open E107MutationSaturation (Point orient)
open E107ManyWedgeCertificate (Atoms decode)
open E107NormalizedInsertion (Substitution Image Holds Compatible Inputs actual decodedFormula)
open E107SingleCrossingInsertion (values)
open E107SupportedConvexSeven (Avoids Witness)

def RankedHalfplanes (rules : List (Rule 33)) : Prop :=
  ∀ a b z, .halfplane a b z ∈ rules →
    (a.val=0 ∧ b.val=1 ∧ 20≤z.val) ∨ (a.val=0 ∧ 20≤z.val ∧ z<b)

def halfplaneCheck : Rule 33 → Bool
  | .halfplane a b z => decide ((a.val=0 ∧ b.val=1 ∧ 20≤z.val) ∨ (a.val=0 ∧ 20≤z.val ∧ z<b))
  | _ => true

theorem ranked_of_check {rules : List (Rule 33)} (checked : rules.all halfplaneCheck=true) :
    RankedHalfplanes rules := fun _ _ _ mem => of_decide_eq_true (List.all_eq_true.mp checked _ mem)

private theorem side_ok {rules : List (Rule 33)} (ranked : RankedHalfplanes rules) {p : Label → Point}
    (lo : Below p) (ordered : Ordered p) (r : Rule 33) (mem : r∈rules) : SideOK p r := by
  cases r with
  | radial | cyclic => trivial
  | halfplane a b z =>
    rcases ranked a b z mem with ⟨a0,b1,old⟩|⟨a0,old,zb⟩
    · simpa only [SideOK,show a=0 from Fin.ext a0,show b=1 from Fin.ext b1] using lo z old
    · have aeq : a=0 := Fin.ext a0
      subst a
      have opposite : orient (p 0) (p b) (p z) = -orient (p 0) (p z) (p b) := by unfold orient; ring
      exact opposite.trans_lt (neg_lt_zero.mpr (ordered z b old zb))

private def project (σ : Substitution 33) (row : List (Literal 33)) :=
  ((row.map σ).filter fun a => a != .known false).eraseDups

/-- A single transport applies to ordinary and affine raw clauses. -/
private theorem project_satisfies {α : Type} {vars : Atoms 33} {f : Sat.Fmla}
    {σ : Substitution 33} {items : List α} {raw : α → List (Literal 33)}
    (rows : decodedFormula vars f = items.map fun i => project σ (raw i))
    (d : Triple 33 → Bool) (compatible : Compatible σ d)
    (all : ∀ i∈items, ∃ l∈raw i, d l.1=l.2) : (values vars d).satisfies_fmla f := by
  constructor
  intro c hc
  have cl : (c : List Sat.Literal).map (fun x => Image.literal (decode vars x)) ∈ decodedFormula vars f :=
    List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [rows] at cl
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp cl
  obtain ⟨l,hl,yes⟩ := all i hi
  have sat := compatible l yes
  have keep : σ l != .known false := by
    cases e : σ l with
    | literal t => simp
    | known b => cases b <;> simp_all [Holds]
  have mem : σ l ∈ project σ (raw i) := List.mem_eraseDups.mpr
    (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,hl,rfl⟩,keep⟩)
  rw [eq] at mem
  obtain ⟨lit,inside,eq'⟩ := List.mem_map.mp mem
  rw [←eq'] at sat
  exact E107SingleCrossingInsertion.sat_member vars d inside sat

theorem physical_prefix {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {ordinary affine : Sat.Fmla}
    {rules : List (Rule 33)} {cuts : List (E107AffineCircuit.Cut 33)} {σ : Substitution 33}
    (source : Inputs 0 coords vars σ ordinary rules)
    (valid20 : ∀ r∈rules, valid 20 r=true) (safe : rules.all (Avoids 19)=true)
    (sides : RankedHalfplanes rules)
    (rows : decodedFormula vars affine = cuts.map (E107AffineCircuit.reduced σ 0))
    (checked : cuts.all (E107AffineCircuit.check 0 coords)=true)
    (p : Label → Point) (compatible : Compatible σ (actual p)) (gp : Ordinary p)
    (lo : Below p) (ordered : Ordered p) (absent : ¬Witness 19 p) :
    (values vars (actual p)).satisfies_fmla (ordinary.and affine) := by
  apply E107AffineCircuit.prefix_of_blocks
  · apply project_satisfies (raw:=E107JointInsertion.row 0) source.rows (actual p) compatible
    intro r mem
    by_contra denied
    have v0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp source.checked _ mem)).1).1
    obtain ⟨s,rfl,_,convex⟩ := E107SupportedConvexSeven.violated p v0
      (by intro l hl; simp [E107JointInsertion.demands,E107JointInsertion.unknown] at hl)
      gp (side_ok sides lo ordered r mem) denied
    have hasOld := (Bool.and_eq_true_iff.mp (valid20 _ mem)).2
    change (List.finRange 7).any (fun i => decide (20 ≤ (vertex s i).val))=true at hasOld
    obtain ⟨i,_,old⟩ := List.any_eq_true.mp hasOld
    apply absent
    refine ⟨vertex s,?_,⟨i,of_decide_eq_true old⟩,convex⟩
    intro j
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp safe _ mem) _
      (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  · apply project_satisfies (raw:=E107AffineCircuit.row 0) rows (actual p) compatible
    intro q mem
    apply E107AffineCircuit.satisfied p (List.all_eq_true.mp checked q mem) gp
    simp [E107AffineCircuit.demandRules]

#print axioms ranked_of_check
#print axioms physical_prefix
end E107GuardedStationaryPrefix
