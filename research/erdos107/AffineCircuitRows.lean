import NormalizedInsertionCertificate

/-! # The signed four-point affine circuit

For increasing labels a,b,c,d, the four oriented areas obey
`Dabc - Dabd + Dacd - Dbcd = 0`. They cannot have alternating strict
signs. If d is an inserted point, only the first of these four triples
can belong entirely to the fixed seed.
-/
namespace E107AffineCircuit
open E107JointInsertion (Triple Literal Rule turn)
open E107MutationSaturation (Point orient Signed)
open E107NormalizedInsertion (Substitution Image actual)

structure Cut (N : ℕ) where
  a : Fin N
  b : Fin N
  c : Fin N
  d : Fin N
  sign : Bool
  deriving Lean.ToExpr

variable {N : ℕ}

def row (base : ℕ) (q : Cut N) : List (Literal N) :=
  (if q.c.val<base then [] else [((q.a,q.b,q.c),!q.sign)]) ++
    [((q.a,q.b,q.d),q.sign),((q.a,q.c,q.d),!q.sign),((q.b,q.c,q.d),q.sign)]

/-- A fixed negative turn is a positive turn with its first two labels exchanged. -/
def demandRules (base : ℕ) (q : Cut N) : List (Rule N) :=
  if q.c.val<base then [if q.sign then .halfplane q.a q.b q.c else .halfplane q.b q.a q.c] else []

def check (base : ℕ) (coords : Array (ℤ×ℤ)) (q : Cut N) :=
  decide (q.a<q.b ∧ q.b<q.c ∧ q.c<q.d ∧ base≤q.d.val) &&
    (if q.c.val<base then E107ManyWedgeCertificate.correct coords ((q.a,q.b,q.c),q.sign) else true)

def reduced (σ : Substitution N) (base : ℕ) (q : Cut N) :=
  (((row base q).map σ).filter fun l => l != .known false).eraseDups

private theorem recover (p : Fin N → Point) (t : Triple N) (s : Bool) (nz : turn p t≠0)
    (no : ¬actual p t = !s) : Signed s (turn p t) := by
  by_cases pos : 0<turn p t
  · have value : actual p t=true := decide_eq_true pos
    cases s <;> simp_all [Signed]
  · have value : actual p t=false := decide_eq_false pos
    have neg := lt_of_le_of_ne (le_of_not_gt pos) nz
    cases s <;> simp_all [Signed]

/-- A real general-position drawing satisfies the affine clause from its
fixed demands and the alternating-area identity alone. -/
theorem satisfied {base : ℕ} {coords : Array (ℤ×ℤ)} {q : Cut N} (p : Fin N → Point)
    (ok : check base coords q = true)
    (gp : ∀ i j k : Fin N, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0)
    (given : ∀ r ∈ demandRules base q, ∀ l ∈ E107JointInsertion.demands base r,
      Signed l.2 (turn p l.1)) : ∃ l ∈ row base q, actual p l.1 = l.2 := by
  classical
  obtain ⟨a,b,c,d,s⟩ := q
  obtain ⟨ab,bc,cd,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  by_contra no
  have miss (l : Literal N) (h : l ∈ row base ⟨a,b,c,d,s⟩) : ¬actual p l.1=l.2 :=
    fun yes => no ⟨l,h,yes⟩
  have abd : Signed (!s) (orient (p a) (p b) (p d)) :=
    recover p (a,b,d) (!s) (gp a b d ab.ne ((ab.trans bc).trans cd).ne (bc.trans cd).ne)
      (by simpa only [Bool.not_not] using miss ((a,b,d),s) (by simp [row]))
  have acd : Signed s (orient (p a) (p c) (p d)) :=
    recover p (a,c,d) s (gp a c d (ab.trans bc).ne ((ab.trans bc).trans cd).ne cd.ne)
      (miss ((a,c,d),!s) (by simp [row]))
  have bcd : Signed (!s) (orient (p b) (p c) (p d)) :=
    recover p (b,c,d) (!s) (gp b c d bc.ne (bc.trans cd).ne cd.ne)
      (by simpa only [Bool.not_not] using miss ((b,c,d),s) (by simp [row]))
  have abc : Signed s (orient (p a) (p b) (p c)) := by
    by_cases fixedTurn : c.val<base
    · have bcVal : b.val<c.val := bc
      have abVal : a.val<b.val := ab
      have aSmall : a.val<base := by omega
      have bSmall : b.val<base := by omega
      cases s
      · have opposite : orient (p b) (p a) (p c) = -orient (p a) (p b) (p c) := by unfold orient; ring
        have h : 0<orient (p b) (p a) (p c) := given (.halfplane b a c)
          (by simp [demandRules,fixedTurn]) ((b,a,c),true)
          (by simp [E107JointInsertion.demands,E107JointInsertion.requests,E107JointInsertion.unknown,
            aSmall.not_ge,bSmall.not_ge,fixedTurn.not_ge])
        exact neg_pos.mp (opposite ▸ h)
      · exact given (.halfplane a b c) (by simp [demandRules,fixedTurn]) ((a,b,c),true)
          (by simp [E107JointInsertion.demands,E107JointInsertion.requests,E107JointInsertion.unknown,
            aSmall.not_ge,bSmall.not_ge,fixedTurn.not_ge])
    · exact recover p (a,b,c) s (gp a b c ab.ne (ab.trans bc).ne bc.ne)
        (miss ((a,b,c),!s) (by simp [row,fixedTurn]))
  have identity : orient (p a) (p b) (p c) - orient (p a) (p b) (p d) +
      orient (p a) (p c) (p d) - orient (p b) (p c) (p d) = 0 := by unfold orient; ring
  cases s <;> simp only [Signed,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at abc abd acd bcd <;> linarith

#print axioms satisfied
end E107AffineCircuit
