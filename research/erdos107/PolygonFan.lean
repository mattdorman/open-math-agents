import HeptagonFan

/-! # The fan test for any number of vertices

For a polygon with `m+3` vertices, the three disjoint groups of tested
orientations are indexed by `Fin (m+1)`, `Fin m`, and `Fin m`. This is
`3(m+3)-8` signs. They characterize the positive cyclic order. -/
namespace E107HeptagonFan
open E107MutationSaturation (Point orient)

/-- The initial ray, the subsequent adjacent ray pairs, and the turns of
the chain opposite the root. -/
structure FanChecks {m : ℕ} (o : Point) (p : Fin (m+2) → Point) : Prop where
  initial : ∀j : Fin (m+1), 0 < orient o (p 0) (p j.succ)
  radial : ∀j : Fin m, 0 < orient o (p j.castSucc.succ) (p j.succ.succ)
  turns : ∀j : Fin m, 0 < orient (p j.castSucc.castSucc) (p j.castSucc.succ) (p j.succ.succ)

/-- The fan with `3n-8` signs suffices and every listed comparison is
an increasing triple of the designated polygon order. -/
theorem polygon_fan_iff {m : ℕ} (v : Fin (m+3) → Point) :
    FanChecks (v 0) (fun i=>v i.succ) ↔
      ∀i j k, i<j → j<k → 0 < orient (v i) (v j) (v k) := by
  constructor
  · intro h
    let p (i : Fin (m+2)) := v i.succ
    have base (j : Fin (m+2)) (pos : 0 < j) : 0 < orient (v 0) (p 0) (p j) := by
      let t : Fin (m+1) := ⟨j.val-1, by omega⟩
      have eq : t.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
      rw [←eq]
      exact h.initial t
    have near (i j : Fin (m+2)) (next : j.val=i.val+1) : 0 < orient (v 0) (p i) (p j) := by
      by_cases zero : i=0
      · subst i
        exact base j (by change 0 < j.val; omega)
      · have ip : 0 < i := Fin.pos_iff_ne_zero.mpr zero
        let t : Fin m := ⟨i.val-1,by omega⟩
        have ei : t.castSucc.succ=i := Fin.ext (by change i.val-1+1=i.val;omega)
        have ej : t.succ.succ=j := Fin.ext (by change i.val-1+1+1=j.val;omega)
        rw [←ei,←ej]
        exact h.radial t
    have view := angular_chain (v 0) p base near
    have turns (i j k : Fin (m+2)) (one : j.val=i.val+1) (two : k.val=j.val+1) :
        0 < orient (p i) (p j) (p k) := by
      let t : Fin m := ⟨i.val,by omega⟩
      have ei : t.castSucc.castSucc=i := Fin.ext rfl
      have ej : t.castSucc.succ=j := Fin.ext one.symm
      have ek : t.succ.succ=k := Fin.ext (by change i.val+1+1=k.val;omega)
      rw [←ei,←ej,←ek]
      exact h.turns t
    have inside := positive_chain (v 0) p view turns
    intro i j k ij jk
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      (try simp only [Fin.succ_lt_succ_iff] at *) <;>
      first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
        exact view _ _ jk | exact inside _ _ _ ij jk
  · intro h
    constructor
    · intro j
      apply h
      · change (0:ℕ) < 0+1
        decide
      · change 1 < j.val+1+1
        omega
    · intro j
      apply h <;> simp
    · intro j
      apply h <;> simp

#print axioms polygon_fan_iff
end E107HeptagonFan
