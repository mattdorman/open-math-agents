import SingleCrossingGlue

/-! # One protected flank with arbitrarily many other crossings

The source rules may identify the two anchor views of the protected flank.
Every other mixed pair retains both orientation variables. The two-variable
affine rows just assert that an orientation which is positive at endpoint
zero stays positive at endpoint one. -/
namespace E107FlankAgreement
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Wing Extra Ordinary Above Below Ordered FixedRows Witness)
open E107JointInsertion (Rule Triple SideOK)
open E107ManyWedgeCertificate (Atoms atom)
open E107NormalizedInsertion (Substitution actual Compatible Holds Inputs)
open E107SingleCrossingCounter (PairIndex leftIndex rightIndex)
open E107SingleCrossingInsertion (wing old Grid grid_of_check gridCheck values)
open scoped Classical

def Clear (r : Label) (p : Label → Point) : Prop := ∀ z, Extra z →
  Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z))

def substitution (r : Label) : Substitution 33
  | ((i,j,k),s) => if i=1 ∧ j=r ∧ Extra k then .literal ((0,r,k),s)
    else E107SingleCrossingInsertion.constants ((i,j,k),s)

theorem compatible {r : Label} (wr : Wing r) (p : Label → Point)
    (gp : Ordinary p) (hi : Above p) (lo : Below p) (sorted : Ordered p) (clear : Clear r p) :
    Compatible (substitution r) (actual p) := by
  rintro ⟨⟨i,j,k⟩,s⟩ h
  change actual p (i,j,k)=s at h
  change Holds (actual p) (if i=1 ∧ j=r ∧ Extra k then .literal ((0,r,k),s)
    else E107SingleCrossingInsertion.constants ((i,j,k),s))
  split
  · rename_i hyp
    obtain ⟨one,jr,ext⟩ := hyp
    subst i;subst j
    have eq := (E107ZeroCrossing.zero_crossing_iff (hi r wr) (lo k ext) (gp 0 r k
      (by intro hj;rw [←hj] at wr;exact (by decide : ¬Wing 0) wr)
      (by intro hk;rw [←hk] at ext;exact (by decide : ¬Extra 0) ext)
      (by intro jk;rw [jk] at wr;unfold Extra at ext;have := wr.2;omega))).mp (clear k ext)
    have bit : actual p (0,r,k) = actual p (1,r,k) := by
      by_cases hc : 0<orient (p 0) (p r) (p k)
      · exact (decide_eq_true hc).trans (decide_eq_true (eq.mp hc)).symm
      · exact (decide_eq_false hc).trans (decide_eq_false (fun u => hc (eq.mpr u))).symm
    exact bit.trans h
  · exact E107SingleCrossingInsertion.compatible p lo sorted _ h

def gapRows (a : Sat.Fmla) : Bool := a.all fun c => (List.finRange 221).any fun i =>
  decide (E107SingleCrossingGlue.numbers [c] = E107SingleCrossingGlue.numbers
    [[Sat.Literal.neg (leftIndex i.val),Sat.Literal.pos (rightIndex i.val)]])

theorem gap_sat {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (hi : Above p) (lo : Below p) {a : Sat.Fmla} (shape : gapRows a=true) :
    (values vars (actual p)).satisfies_fmla a := by
  constructor
  intro c hc
  obtain ⟨i,_,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp shape c hc)
  have eq := (List.cons.inj (E107SingleCrossingGlue.numbers_injective (of_decide_eq_true found))).1
  subst c
  simp only [Sat.Valuation.satisfies,Sat.Valuation.neg]
  intro left no
  apply no
  change actual p (atom vars (leftIndex i.val))=true at left
  rw [(grid i).1] at left
  change actual p (atom vars (rightIndex i.val))=true
  rw [(grid i).2];apply decide_eq_true
  have positive : 0 < orient (p 0) (p (wing i)) (p (old i)) := of_decide_eq_true left
  have above := hi (wing i) (by unfold Wing wing;dsimp;omega)
  have below := lo (old i) (by unfold Extra old;dsimp;omega)
  have delta : orient (p 1) (p (wing i)) (p (old i)) - orient (p 0) (p (wing i)) (p (old i)) =
    orient (p 0) (p 1) (p (wing i)) - orient (p 0) (p 1) (p (old i)) := by unfold orient;ring
  change 0 < orient (p 1) (p (wing i)) (p (old i))
  linarith

theorem force {r : Label} (wr : Wing r) {g a : Sat.Fmla} {vars : Atoms 33}
    {rules : List (Rule 33)} {coords : Array (ℤ×ℤ)}
    (source : Inputs 20 coords vars (substitution r) g rules) (grid : gridCheck vars=true)
    (shape : gapRows a=true) (proof : (g.and a).proof Sat.Clause.nil)
    (p : Label → Point) (given : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (sorted : Ordered p) (clear : Clear r p) : Witness p := by
  by_contra absent
  have good := List.all_eq_true.mp source.checked
  have gs := E107SingleCrossingInsertion.source_sat source (actual p) (compatible wr p gp hi lo sorted clear)
    (E107SingleCrossingInsertion.actual_rows p (fun r hr =>
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (good r hr)).1).1) given gp (by
        intro s hs
        cases s with
        | radial o a b c d m => trivial
        | cyclic x => trivial
        | halfplane a b z =>
          have shape : (a.val=0 ∧ b.val=1 ∧ 20 ≤ z.val) ∨ (a.val=0 ∧ 20 ≤ z.val ∧ z<b) :=
            of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (good _ hs)).1).2
          rcases shape with ⟨ha,hb,hz⟩|⟨ha,hz,zb⟩
          · simpa only [SideOK,show a=0 from Fin.ext ha,show b=1 from Fin.ext hb] using lo z hz
          · have eq : orient (p 0) (p b) (p z) = -orient (p 0) (p z) (p b) := by unfold orient;ring
            simpa only [SideOK,show a=0 from Fin.ext ha] using eq.trans_lt (neg_lt_zero.mpr (sorted z b hz zb))) absent)
  apply proof (values vars (actual p))
  refine ⟨fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hg|ha
  · exact gs.prop c hg
  · exact (gap_sat (grid_of_check grid) p hi lo shape).prop c ha

#print axioms force
end E107FlankAgreement
