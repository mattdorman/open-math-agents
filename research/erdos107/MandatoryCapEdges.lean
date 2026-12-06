import FixedSwapGate

/-! # Three compulsory visible cap edges for twelve explicit seeds

In the twelve unreflected constructions the common cap consists of
labels 13 through 18. An observer below the anchor line that fails to
complete a stationary heptagon must see edges (15,16), (16,17), and
(17,18). The last edge selects which of two hexagons to use. Strict
affine half-plane implications are certified by Cramer's rule.
-/
namespace E107MandatoryCapEdges
open E107MutationSaturation (Point orient convex_of_order)
open E107FixedSwapGate (I ZPoint Form unit ev)

abbrev Source := Fin 12

def slot (s : Source) : Nat := #[2,4,5,7,8,9,3,4,5,7,8,9][s.val]!
def scale (s : Source) : ℤ := #[1024,2048,2048,2048,2048,256,512,256,512,1024,1024,1024][s.val]!

private def heights (s : Source) : Array ℤ :=
  if s.val<6 then #[0,1913,3828,5720,7631,9540,11344,13255,15164,17071,17072,18983,20892,22799,24704,26607]
  else #[-20,935,1888,2860,3809,4760,5648,6599,7548,8495,8496,9447,10396,11343,12288,13231]

/-- Southeast splitting in the two unreflected sixteen-point constructions. -/
def coordinate (s : Source) (i : I) : ZPoint :=
  let k := scale s
  let reach := 8*(1+k*(heights s)[15]!)^2
  if i.val=0 then (0,reach) else if i.val=1 then (-reach,0) else
  let n := i.val-2
  let j := if n ≤ slot s then n else n-1
  let bump : ℤ := if n=slot s+1 then 1 else 0
  (k*(j:ℤ)+bump,k*(heights s)[j]!-bump)

def plane (p : I→ZPoint) (i : I) : Point := ((p i).1,(p i).2)
abbrev point (s : Source) := plane (coordinate s)

def line (p : I → ZPoint) (i j : I) : Form :=
  let u:=p i
  let v:=p j
  ⟨u.2-v.2,v.1-u.1,u.1*v.2-v.1*u.2⟩

def turn (p : I→ZPoint) (i j k : I) : ℤ :=
  let u:=p i
  let v:=p j
  let w:=p k
  (v.1-u.1)*(w.2-u.2)-(v.2-u.2)*(w.1-u.1)

def capCycle : Fin 6→I := ![18,17,16,15,14,13]

def flankCycle (s : Source) : Fin 6→I :=
  if slot s ≤ 5 then ![12,11,10,9,17,18]
  else if slot s=7 then ![12,11,9,8,17,18]
  else if slot s=8 then ![12,10,9,8,17,18]
  else ![11,10,9,8,17,18]

def hexagon (flank : Fin 6→I) (gate : Fin 3) := if gate=0 then capCycle else flank
def leftEnd : Fin 3→I := ![17,15,16]
def rightEnd : Fin 3→I := ![18,16,17]

def guards (p : I→ZPoint) (gate : Fin 3) : Fin 4→Form :=
  ![(line p 0 1).neg, (line p (leftEnd gate) (rightEnd gate)).neg,
    if gate=0 then unit else line p 17 18,unit]

/-- Fifteen secant implications and twenty positive internal turns for
each of the three guard systems. These are finite tests on the seed alone. -/
structure ConeCertificate (p : I→ZPoint) (flank : Fin 6→I) : Prop where
  pairs : ∀ gate i j, i<j → E107FixedSwapGate.evidence (guards p gate)
    (line p (hexagon flank gate i) (hexagon flank gate j))
  turns : ∀ gate i j k, i<j → j<k → 0<turn p (hexagon flank gate i)
    (hexagon flank gate j) (hexagon flank gate k)

private theorem certificates : ∀ s, ConeCertificate (coordinate s) (flankCycle s) := by
  have pairs : ∀ s gate, ∀ i j : Fin 6, i<j →
      E107FixedSwapGate.evidence (guards (coordinate s) gate)
        (line (coordinate s) (hexagon (flankCycle s) gate i) (hexagon (flankCycle s) gate j)) := by
    decide +kernel
  have turns : ∀ s gate, ∀ i j k : Fin 6, i<j → j<k →
      0<turn (coordinate s) (hexagon (flankCycle s) gate i) (hexagon (flankCycle s) gate j)
        (hexagon (flankCycle s) gate k) := by decide +kernel
  exact fun s => ⟨pairs s, turns s⟩

private theorem value (p : I→ZPoint) (i j : I) (z : Point) :
    ev (line p i j) z = orient (plane p i) (plane p j) z := by
  unfold ev line plane orient
  push_cast
  ring

private theorem cast_turn (p : I→ZPoint) (i j k : I) :
    orient (plane p i) (plane p j) (plane p k) = (turn p i j k : ℝ) := by
  unfold turn orient plane
  push_cast
  ring

/-- The shadow zone already lies in the extension region of the cap
hexagon or of the four-flank hexagon. -/
private theorem extend (p : I→ZPoint) (flank : Fin 6→I) (cert : ConeCertificate p flank) (gate : Fin 3) (z : Point)
    (below : orient (plane p 0) (plane p 1) z<0)
    (miss : orient (plane p (leftEnd gate)) (plane p (rightEnd gate)) z<0)
    (positiveEnd : gate≠0 → 0<orient (plane p 17) (plane p 18) z) :
    ConvexIndependent ℝ (Fin.snoc (plane p ∘ hexagon flank gate) z : Fin 7→Point) := by
  have good : ∀ i,0<ev (guards p gate i) z := by
    intro i
    fin_cases i
    · change 0<ev (line p 0 1).neg z
      rw [E107FixedSwapGate.ev_neg,value];exact neg_pos.mpr below
    · change 0<ev (line p (leftEnd gate) (rightEnd gate)).neg z
      rw [E107FixedSwapGate.ev_neg,value];exact neg_pos.mpr miss
    · change 0<ev (if gate=0 then unit else line p 17 18) z
      split_ifs with h
      · simp [ev,unit]
      · rw [value];exact positiveEnd h
    · change 0<ev unit z
      simp [ev,unit]
  have rays (i j : Fin 6) (ij : i<j) : 0<orient (plane p (hexagon flank gate i)) (plane p (hexagon flank gate j)) z := by
    rw [←value]
    exact E107FixedSwapGate.under good (cert.pairs gate i j ij)
  have turns (i j k : Fin 6) (ij : i<j) (jk : j<k) : 0<orient
      (plane p (hexagon flank gate i)) (plane p (hexagon flank gate j)) (plane p (hexagon flank gate k)) := by
    rw [cast_turn]
    exact_mod_cast cert.turns gate i j k ij jk
  apply convex_of_order
  intro i j k ij jk
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff,Function.comp_apply] at * <;>
    first | exact ((Fin.le_last _).not_gt ij).elim | exact ((Fin.le_last _).not_gt jk).elim |
      exact False.elim (by omega) | exact rays _ _ ij | exact turns _ _ _ ij jk

def Regular (p : I→Point) (z : Point) : Prop :=
  orient (p 15) (p 16) z≠0 ∧ orient (p 16) (p 17) z≠0 ∧ orient (p 17) (p 18) z≠0

def ThreeVisible (p : I→Point) (z : Point) : Prop :=
  0 < orient (p 15) (p 16) z ∧ 0 < orient (p 16) (p 17) z ∧ 0 < orient (p 17) (p 18) z

/-- A finite cone certificate excludes a whole continuous region of
arbitrary real positions for the opposite observer. -/
theorem mandatory_of_certificate {p : I→ZPoint} {flank : Fin 6→I}
    (cert : ConeCertificate p flank) (z : Point) (below : orient (plane p 0) (plane p 1) z<0)
    (regular : Regular (plane p) z) :
    ConvexIndependent ℝ (Fin.snoc (plane p ∘ capCycle) z : Fin 7→Point) ∨
    ConvexIndependent ℝ (Fin.snoc (plane p ∘ flank) z : Fin 7→Point) ∨ ThreeVisible (plane p) z := by
  rcases lt_or_gt_of_ne regular.2.2 with dark|bright
  · exact Or.inl (extend p flank cert 0 z below dark (by simp))
  right
  rcases lt_or_gt_of_ne regular.1 with dark|one
  · exact Or.inl (extend p flank cert 1 z below dark (fun _=>bright))
  rcases lt_or_gt_of_ne regular.2.1 with dark|two
  · exact Or.inl (extend p flank cert 2 z below dark (fun _=>bright))
  exact Or.inr ⟨one,two,bright⟩

/-- The three mandatory edges in every one of the twelve concrete seeds.
The separator through labels 17 and 18 selects the witness hexagon. -/
theorem mandatory (s : Source) (z : Point) (below : orient (point s 0) (point s 1) z<0)
    (regular : Regular (point s) z) :
    ConvexIndependent ℝ (Fin.snoc (point s ∘ capCycle) z : Fin 7→Point) ∨
    ConvexIndependent ℝ (Fin.snoc (point s ∘ flankCycle s) z : Fin 7→Point) ∨ ThreeVisible (point s) z :=
  mandatory_of_certificate (certificates s) z below regular

def sideLabel (i : Fin 17) : I := Fin.natAdd 2 i
def capLabel (i : Fin 6) : I := Fin.natAdd 13 i

/-- The designated six-cap avoids the twins. The second anchor sees
exactly the named adjacent inversion in the first anchor's side order. -/
theorem seed_profile : ∀ s : Source,
    (∀ i : Fin 17, 0 < turn (coordinate s) 0 1 (sideLabel i)) ∧
    (∀ i j : Fin 17, i<j → 0 < turn (coordinate s) 0 (sideLabel i) (sideLabel j)) ∧
    (∀ i j : Fin 17, i<j → if i.val=slot s ∧ j.val=slot s+1 then
      turn (coordinate s) 1 (sideLabel i) (sideLabel j)<0
      else 0 < turn (coordinate s) 1 (sideLabel i) (sideLabel j)) ∧
    (∀ i j k : Fin 6, i<j → j<k → turn (coordinate s) (capLabel i) (capLabel j) (capLabel k)<0) ∧
    (∀ i : Fin 6, (capLabel i).val ≠ slot s+2 ∧ (capLabel i).val ≠ slot s+3) := by decide +kernel

#print axioms mandatory_of_certificate
#print axioms mandatory
#print axioms seed_profile
end E107MandatoryCapEdges
