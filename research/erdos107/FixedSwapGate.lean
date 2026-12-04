import MutationGeometry

/-! # Two seed hexagons that exclude an entire half-plane

The integer seed splits the fifth vertex in the unreflected 16-point
construction. Across its anchor line, one of two explicit convex hexagons
extends with any general-position point on the negative side of secant
(11,12). The sign on secant (17,18) determines which hexagon extends.
All vertex labels are zero-based. The coordinates are the output of
`split_point(sixteen_points(False, False), 4)` in
`check_angular_exceptions.py`.
-/

namespace E107FixedSwapGate
open E107MutationSaturation

abbrev I := Fin 19
abbrev ZPoint := ℤ × ℤ
def coordinates : Array ZPoint := #[
  (0,23754272092422152),
  (-23754272092422152,0),
  (0,0),
  (2048,3917824),
  (4096,7839744),
  (6144,11714560),
  (8192,15628288),
  (8193,15628287),
  (10240,19537920),
  (12288,23232512),
  (14336,27146240),
  (16384,31055872),
  (18432,34961408),
  (20480,34963456),
  (22528,38877184),
  (24576,42786816),
  (26624,46692352),
  (28672,50593792),
  (30720,54491136)
]
def seed (i : I) : ZPoint := coordinates[i.val]!
def point (i : I) : Point := ((seed i).1,(seed i).2)

/-- An integral affine expression Ax+By+C. -/
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving Inhabited

def line (i j : I) : Form :=
  let u := seed i
  let v := seed j
  ⟨u.2-v.2,v.1-u.1,u.1*v.2-v.1*u.2⟩

def Form.neg (p : Form) : Form := ⟨-p.a,-p.b,-p.c⟩
def unit : Form := ⟨0,0,1⟩
def ev (p : Form) (z : Point) : ℝ := p.a*z.1+p.b*z.2+p.c
def volume (p q r : Form) : ℤ :=
  p.a*(q.b*r.c-q.c*r.b) - p.b*(q.a*r.c-q.c*r.a) + p.c*(q.a*r.b-q.b*r.a)

private theorem ev_line (i j : I) (z : Point) : ev (line i j) z = orient (point i) (point j) z := by
  unfold line ev point orient
  push_cast
  ring

private theorem ev_neg (p : Form) (z : Point) : ev p.neg z = -ev p z := by simp [ev,Form.neg]; ring

/-- The three Cramer coefficients express the target as a nonzero
nonnegative combination of three strict inequalities. -/
private def combined (a b c t : Form) : Prop :=
  let d := volume a b c
  let x := d * volume t b c
  let y := d * volume a t c
  let z := d * volume a b t
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x+y+z
private instance (a b c t : Form) : Decidable (combined a b c t) := by unfold combined; infer_instance

private theorem consequence {a b c t : Form} {z : Point} (cert : combined a b c t)
    (ha : 0 < ev a z) (hb : 0 < ev b z) (hc : 0 < ev c z) : 0 < ev t z := by
  let d := volume a b c
  let x := d*volume t b c
  let y := d*volume a t c
  let v := d*volume a b t
  change 0≤x ∧ 0≤y ∧ 0≤v ∧ 0<x+y+v at cert
  obtain ⟨hx,hy,hv,some⟩ := cert
  have x' : (0:ℝ)≤x := by exact_mod_cast hx
  have y' : (0:ℝ)≤y := by exact_mod_cast hy
  have v' : (0:ℝ)≤v := by exact_mod_cast hv
  have ident : (d:ℝ)^2 * ev t z = x * ev a z + y * ev b z + v * ev c z := by
    dsimp [x,y,v,d,volume,ev]
    push_cast
    ring
  apply pos_of_mul_pos_right (a := (d:ℝ)^2) _ (sq_nonneg _)
  rw [ident]
  rcases lt_trichotomy 0 x with X|eq|bad
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast X) ha)
      (mul_nonneg y' hb.le)) (mul_nonneg v' hc.le)
  · by_cases Y : 0<y
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg x' ha.le)
        (mul_pos (by exact_mod_cast Y) hb)) (mul_nonneg v' hc.le)
    · have V : 0<v := by omega
      exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg x' ha.le) (mul_nonneg y' hb.le))
        (mul_pos (by exact_mod_cast V) hc)
  · exact (hx.not_gt bad).elim

private def evidence (basis : Fin 4 → Form) (target : Form) : Prop :=
  ∃ i j k : Fin 4, combined (basis i) (basis j) (basis k) target
private instance (basis : Fin 4 → Form) (target : Form) : Decidable (evidence basis target) := by
  unfold evidence
  infer_instance

private theorem under {basis : Fin 4 → Form} {target : Form} {z : Point}
    (all : ∀ i, 0<ev (basis i) z) (cert : evidence basis target) : 0< ev target z := by
  obtain ⟨i,j,k,h⟩ := cert
  exact consequence h (all i) (all j) (all k)

def first : Fin 6 → I := ![18,17,16,15,14,13]
def second : Fin 6 → I := ![12,11,10,9,17,18]
private def guards (zone : Bool) : Fin 4 → Form :=
  if zone then ![(line 0 1).neg,line 17 18,(line 11 12).neg,unit]
  else ![(line 0 1).neg,(line 17 18).neg,unit,unit]
private def cycle (zone : Bool) := if zone then second else first

def intTurn (i j k : I) : ℤ :=
  let u := seed i
  let v := seed j
  let w := seed k
  (v.1-u.1)*(w.2-u.2) - (v.2-u.2)*(w.1-u.1)

private theorem witness_pairs (z : Bool) : ∀ i j : Fin 6, i<j →
    evidence (guards z) (line (cycle z i) (cycle z j)) := by
  cases z <;> decide +kernel

private theorem witness_turns (z : Bool) : ∀ i j k : Fin 6, i<j → j<k →
    0 < intTurn (cycle z i) (cycle z j) (cycle z k) := by
  cases z <;> decide +kernel

private theorem oldTurn {i j k : I} (h : 0 < intTurn i j k) :
    0<orient (point i) (point j) (point k) := by
  dsimp [intTurn] at h
  dsimp [point,orient]
  exact_mod_cast h

private theorem heptagon {q : Point} (zone : Bool) (hs : ∀i,0<ev (guards zone i) q) :
    ConvexIndependent ℝ (Fin.snoc (point ∘ cycle zone) q : Fin 7 → Point) := by
  have old (i j k : Fin 6) (ij:i<j) (jk:j<k) := oldTurn (witness_turns zone i j k ij jk)
  have last (i j : Fin 6) (ij:i<j) : 0<orient (point (cycle zone i)) (point (cycle zone j)) q :=
    ev_line _ _ _ ▸ under hs (witness_pairs zone i j ij)
  apply E107MutationSaturation.convex_of_order
  intro i j k ij jk
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff,Function.comp_apply] at * <;>
    first | exact ((Fin.le_last _).not_gt ij).elim | exact ((Fin.le_last _).not_gt jk).elim |
      exact False.elim (by omega) | exact last _ _ ij | exact old _ _ _ ij jk

/-- On the forbidden side of (11,12), the sign of (17,18) selects one of
two actual heptagons using six fixed vertices. -/
theorem forbidden_halfplane {q : Point}
    (side : orient (point 0) (point 1) q < 0)
    (forbidden : orient (point 11) (point 12) q < 0)
    (regular : orient (point 17) (point 18) q ≠ 0) :
    ∃ f : Fin 6 → I, (f=first ∨ f=second) ∧ ConvexIndependent ℝ (Fin.snoc (point ∘ f) q : Fin 7 → Point) := by
  have side' : 0 < ev (line 0 1).neg q := by rw [ev_neg,ev_line]; exact neg_pos.mpr side
  have forb' : 0 < ev (line 11 12).neg q := by rw [ev_neg,ev_line]; exact neg_pos.mpr forbidden
  have one : 0 < ev unit q := by simp [unit,ev]
  rcases lt_or_gt_of_ne regular with neg|pos
  · have sep : 0 < ev (line 17 18).neg q := by rw [ev_neg,ev_line]; exact neg_pos.mpr neg
    refine ⟨first,Or.inl rfl,heptagon false ?_⟩
    intro i
    fin_cases i <;> first | exact side' | exact sep | exact one
  · have sep : 0 < ev (line 17 18) q := by rwa [ev_line]
    refine ⟨second,Or.inr rfl,heptagon true ?_⟩
    intro i
    fin_cases i <;> first | exact side' | exact sep | exact forb' | exact one

#print axioms forbidden_halfplane
end E107FixedSwapGate
