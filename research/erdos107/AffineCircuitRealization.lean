import AffineCircuitRows
import SingleCrossingInsertion

/-! # Interpretation of a checked block of affine SAT clauses -/
namespace E107AffineCircuit
open E107ManyWedgeCertificate (Atoms decode)
open E107NormalizedInsertion (actual Holds Image decodedFormula)
open E107SingleCrossingInsertion (constants values)
open E107ZeroCrossing (Label Ordinary Below Ordered FixedRows)
open E107MutationSaturation (Point)

/-- Interpret the affine part under any assignment satisfying its geometric
rows. This separates the finite input correspondence from the choice of drawing. -/
theorem source_sat {σ : E107NormalizedInsertion.Substitution 33} {vars : Atoms 33}
    {f : Sat.Fmla} {cuts : List (Cut 33)}
    (rows : decodedFormula vars f = cuts.map (reduced σ 20)) (d : E107JointInsertion.Triple 33 → Bool)
    (compatible : E107NormalizedInsertion.Compatible σ d)
    (all : ∀ q ∈ cuts, ∃ l ∈ row 20 q, d l.1 = l.2) : (values vars d).satisfies_fmla f := by
  constructor
  intro c hc
  have mem : (c : List Sat.Literal).map (fun x => Image.literal (decode vars x)) ∈ decodedFormula vars f :=
    List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [rows] at mem
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  obtain ⟨l,hl,yes⟩ := all q hq
  have sat := compatible l yes
  have keep : σ l != .known false := by
    cases e : σ l with
    | literal t => simp
    | known b => cases b <;> simp_all [Holds]
  have member : σ l ∈ reduced σ 20 q :=
    List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,hl,rfl⟩,keep⟩)
  rw [eq] at member
  obtain ⟨lit,inside,matchLit⟩ := List.mem_map.mp member
  rw [←matchLit] at sat
  exact E107SingleCrossingInsertion.sat_member vars d inside sat

/-- The actual orientation assignment satisfies the entire affine portion
of the finite formula. Its seed premises are the fixed-only demands. -/
theorem block_satisfied_of_projection {σ : E107NormalizedInsertion.Substitution 33} {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {f : Sat.Fmla} {cuts : List (Cut 33)}
    (rows : decodedFormula vars f = cuts.map (reduced σ 20))
    (checked : cuts.all (check 20 coords) = true) (p : Label → Point)
    (given : FixedRows (cuts.flatMap (demandRules 20)) p) (gp : Ordinary p)
    (compatible : E107NormalizedInsertion.Compatible σ (actual p)) :
    (values vars (actual p)).satisfies_fmla f := by
  apply source_sat rows (actual p) compatible
  intro q hq
  exact satisfied p (List.all_eq_true.mp checked _ hq) gp
    (fun r hr d hd => given r (List.mem_flatMap.mpr ⟨q,hq,hr⟩) d hd)

/-- Specialization to the fully sorted global one-crossing input. -/
theorem block_satisfied {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {f : Sat.Fmla} {cuts : List (Cut 33)}
    (rows : decodedFormula vars f = cuts.map (reduced constants 20))
    (checked : cuts.all (check 20 coords) = true) (p : Label → Point)
    (given : FixedRows (cuts.flatMap (demandRules 20)) p) (gp : Ordinary p) (lo : Below p) (sorted : Ordered p) :
    (values vars (actual p)).satisfies_fmla f :=
  block_satisfied_of_projection rows checked p given gp (E107SingleCrossingInsertion.compatible p lo sorted)

/-- Reuse the same stationary premise for the regular rules and all affine pins. -/
theorem fixed_parts {rules pins : List (E107JointInsertion.Rule 33)} {cuts : List (Cut 33)}
    {p : Label → Point} (exactPins : cuts.flatMap (demandRules 20)=pins)
    (given : FixedRows (rules ++ pins) p) : FixedRows rules p ∧ FixedRows (cuts.flatMap (demandRules 20)) p := by
  rw [exactPins]
  exact ⟨fun r hr => given r (List.mem_append_left _ hr),fun r hr => given r (List.mem_append_right _ hr)⟩

theorem prefix_of_blocks {v : Sat.Valuation} {g f : Sat.Fmla}
    (left : v.satisfies_fmla g) (right : v.satisfies_fmla f) : v.satisfies_fmla (g.and f) :=
  ⟨fun c h => (List.mem_append.mp h).elim (left.prop c) (right.prop c)⟩

/-- Assemble both blocks under a physical or synthetic assignment. The user
of the certificate chooses whether a witness must exclude a particular label. -/
theorem mixed_of_sources {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {σ : E107NormalizedInsertion.Substitution 33}
    {g f : Sat.Fmla} {rules : List (E107JointInsertion.Rule 33)} {cuts : List (Cut 33)}
    (regular : E107NormalizedInsertion.Inputs 20 coords vars σ g rules)
    (affine : decodedFormula vars f = cuts.map (reduced σ 20)) (d : E107JointInsertion.Triple 33 → Bool)
    (compatible : E107NormalizedInsertion.Compatible σ d)
    (regularRows : ∀ r ∈ rules, ∃ l ∈ E107JointInsertion.row 20 r, d l.1=l.2)
    (affineRows : ∀ q ∈ cuts, ∃ l ∈ row 20 q, d l.1=l.2) : (values vars d).satisfies_fmla (g.and f) :=
  prefix_of_blocks (E107SingleCrossingInsertion.source_sat regular d compatible regularRows)
    (source_sat affine d compatible affineRows)

/-- Reuse the regular-plus-affine physical prefix for any all-sorted
crossing counter attached to the same type of insertion data. -/
theorem sorted_prefix {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {g f : Sat.Fmla}
    {rules pins : List (E107JointInsertion.Rule 33)} {cuts : List (Cut 33)}
    (regular : E107NormalizedInsertion.Inputs 20 coords vars constants g rules)
    (affine : decodedFormula vars f = cuts.map (reduced constants 20))
    (checked : cuts.all (check 20 coords)=true) (exactPins : cuts.flatMap (demandRules 20)=pins)
    (p : Label → Point) (given : FixedRows (rules ++ pins) p) (gp : Ordinary p) (lo : Below p)
    (ordered : Ordered p) (absent : ¬E107ZeroCrossing.Witness p) :
    (values vars (actual p)).satisfies_fmla (g.and f) := by
  obtain ⟨original,added⟩ := fixed_parts exactPins given
  exact prefix_of_blocks (E107SingleCrossingInsertion.ordinary_prefix regular p original gp lo ordered absent)
    (block_satisfied affine checked p added gp lo ordered)

#print axioms sorted_prefix
#print axioms fixed_parts
#print axioms prefix_of_blocks
#print axioms mixed_of_sources
#print axioms block_satisfied_of_projection
#print axioms block_satisfied
end E107AffineCircuit
