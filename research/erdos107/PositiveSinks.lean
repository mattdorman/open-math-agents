import PositiveBoundary

/-! # Simultaneous saturation of all feasible upward walls

The potential is the number of remaining negative triple signs. Distinct
upward walls at one avoiding chamber require distinct first polygon witnesses. -/

namespace E107MonotoneLift
open Finset
noncomputable section
open scoped Classical

def negatives {n} (w : Word n) := (univ : Finset (Triple n)).filter (fun q => ¬w q)

theorem negatives_step {n} {x : Fin n→ℝ} {w z : Word n} {s : Triple n} (e : WallMove x s w z) :
    negatives z=(negatives w).erase s := by
  ext q
  by_cases eq:q=s
  · subst q
    simp [negatives,e.2.1]
  · simp [negatives,eq,e.2.2.1 q eq]

theorem mutation_bound {n} (w : Word n) : (negatives w).card≤n.choose 3 := by
  calc (negatives w).card ≤ Fintype.card (Triple n) := card_le_univ _
       _ = n.choose 3 := by simp [Triple,Fintype.card_finset_len]

private theorem start_or_exit {α : Type*} {R : α→α→Prop} {u v : α} {k : ℕ}
    (path : Steps R u k v) : u=v ∨ ∃z,R u z := by
  induction path with
  | nil => exact Or.inl rfl
  | snoc prev edge ih =>
    rcases ih with eq|out
    · exact Or.inr ⟨_,eq.symm ▸ edge⟩
    · exact Or.inr out

private theorem positive_polygon {n h} (fit : h≤n) : HasPolygon (fun _ : Triple n=>True) h := by
  obtain ⟨T,_,size⟩ := (univ : Finset (Fin n)).exists_subset_card_eq (show h≤univ.card by simpa using fit)
  exact ⟨T,size,fun _ _=>Or.inl (fun _ _ _=>True.intro)⟩

/-- Every avoiding realization can reach an avoiding fixed-abscissa chamber
from which every feasible negative-to-positive single-triple wall gains a
polygon. The chamber has at least one such feasible wall. -/
theorem saturated_chamber {n h} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q,det x y q≠0)
    (fit : h≤n) (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ Independent x y U) :
    ∃ (l : ℕ) (w : Word n) (Y : Fin n→ℝ),
      Steps (fun u v=>Step x u v ∧ ¬HasPolygon v h) (word x y) l w ∧ Realizes x Y w ∧
      ¬HasPolygon w h ∧ (∃z, Step x w z) ∧ ∀z, Step x w z→HasPolygon z h := by
  classical
  let R := fun u v=>Step x u v ∧ ¬HasPolygon v h
  let done := ∃ (l : ℕ) (w : Word n) (Y : Fin n→ℝ), Steps R (word x y) l w ∧
    Realizes x Y w ∧ ¬HasPolygon w h ∧ (∃z,Step x w z) ∧ ∀z,Step x w z→HasPolygon z h
  have descend (m : ℕ) : ∀w : Word n, (negatives w).card=m → ¬HasPolygon w h →
      ∀ (Y : Fin n→ℝ) (l : ℕ), Realizes x Y w → Steps R (word x y) l w → done := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w size free Y l actual path
      by_cases can : ∃v, Step x w v ∧ ¬HasPolygon v h
      · obtain ⟨v,edge,safe⟩:=can
        obtain ⟨s,e⟩:=edge
        have mem : s∈negatives w := by simp [negatives,e.1]
        have less : (negatives v).card < m := by
          rw [negatives_step e,←size]
          exact card_lt_card (erase_ssubset mem)
        obtain ⟨Z,ε,_,_,_,next⟩:=move_drawings hx e
        exact ih _ less v rfl safe _ (l+1) next (path.snoc ⟨⟨s,e⟩,safe⟩)
      · have all (v) (edge:Step x w v) : HasPolygon v h :=
          Classical.byContradiction (fun no=>can ⟨v,edge,no⟩)
        have full := monotone_path x Y hx actual.1
        rw [actual.2] at full
        have out := (start_or_exit full).resolve_left (fun eq=>free (eq.symm ▸ positive_polygon fit))
        exact ⟨l,w,Y,path,actual,free,out,all⟩
  exact descend _ (word x y) rfl (fun ⟨T,sz,p⟩=>avoid ⟨T,sz,(polygon_iff x y hx gp T).mp p⟩)
    y 0 ⟨gp,rfl⟩ .nil

/-- A given induced set can be gained by at most one upward flip from the
same old chamber. Its unique old nonextreme vertex fixes the middle label,
and its unique negative spanning triple fixes the other two labels. -/
theorem unique_acquiring_triple {n} {x : Fin n→ℝ} {w v z : Word n} {s t : Triple n}
    (S : Finset (Fin n)) (bad : ¬Polygon w S)
    (e : WallMove x s w v) (f : WallMove x t w z) (p : Polygon v S) (q : Polygon z S) :
    s=t := by
  obtain ⟨_,_,_,_,all,_⟩:=gained_set e S bad p
  obtain ⟨inside,_,noLow,noUp,_,_⟩:=gained_set f S bad q
  have mid : lab t 1=lab s 1 := by
    by_contra ne
    obtain ⟨lo,hi⟩:=other_vertices_unchanged e S ne
    rcases p _ (inside (label_mem t 1)) with lower|upper
    · exact noLow (lo.mpr lower)
    · exact noUp (hi.mpr upper)
  by_contra neq
  exact f.1 (all t inside mid (Ne.symm neq))

#print axioms mutation_bound
#print axioms saturated_chamber
#print axioms unique_acquiring_triple
end
end E107MonotoneLift
