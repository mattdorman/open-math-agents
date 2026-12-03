import ChainForcing

/-! # A fourteen-label replacement pattern

Twelve given hexagons contain the same marked triangle. Their fourteen
known turns and one four-point interpolation supply four six-cup candidates.
If none completes, the six-cap and its opposite point supply the fifth
candidate. The implication holds for every placement with this angular order.
-/

namespace E107FourteenChainForcing
open E107ChainForcing E107AdjacentHull E107EdgeChainChart Finset

abbrev Id := Fin 13
abbrev Three := Id × Id × Id

/-- The original labels, in angular order about the remaining label 62. -/
def labels : Id→Nat := ![42,23,21,18,16,14,12,11,10,9,5,2,0]

/-- Each listed interior five-set is a given hexagon with the observer. -/
def hexagons : List (List Id) :=
  [[0,1,2,3,4],[0,1,2,3,9],[0,1,2,11,12],[0,1,3,10,11],
   [0,1,4,5,6],[0,1,4,5,9],[0,1,4,11,12],[0,1,6,7,9],
   [0,1,6,11,12],[0,1,7,8,9],[0,1,7,11,12],[0,1,8,11,12]]

def initialTurns : List Three :=
  [(0,1,2),(0,1,4),(0,1,6),(0,1,7),(1,2,3),(1,4,5),(1,6,7),
   (1,7,8),(2,3,4),(3,10,11),(4,5,6),(6,7,9),(7,8,9),(8,11,12)]

def capPath : Fin 6→Id := ![3,4,6,7,8,11]
def paths : Fin 4→Fin 6→Id :=
  ![![0,1,2,3,4,6],![0,1,4,6,7,9],![0,1,6,7,8,9],![0,1,7,8,11,12]]
private def slots : Fin 4→Fin 4 := ![3,2,2,2]

def inputPolygon (h : Point) (x : Id→Point) (s : List Id) := insert h (s.toFinset.image x)
def rootedCandidate (h : Point) (x : Id→Point) (i : Fin 4) := insert h (points (x∘paths i))
def capCandidate (x : Id→Point) := insert (x 10) (points (x∘capPath))
def value (x : Id→Point) (t : Three) := area (x t.1) (x t.2.1) (x t.2.2)

set_option maxRecDepth 5000 in
private theorem incidence : ∀t∈initialTurns,t.1<t.2.1 ∧ t.2.1<t.2.2 ∧
    ∃s∈hexagons,t.1∈s ∧ t.2.1∈s ∧ t.2.2∈s := by decide +kernel

private theorem cap_order : StrictMono capPath := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private theorem path_order (i : Fin 4) : StrictMono (paths i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  fin_cases i <;> decide +kernel

private theorem align : ∀t, triple (paths t) (slots t)=triple capPath t := by decide +kernel

private theorem remaining : ∀t j, j≠slots t → triple (paths t) j∈initialTurns ∨
    triple (paths t) j=(1,4,6) := by decide +kernel

/-- Each required strict orientation follows from a named convex hexagon,
the angular order, and general position. -/
theorem turns_from_hexagons {h : Point} {x : Id→Point} (angular : Angular h x)
    (gp : GP (insert h (points x))) (seeds : ∀s∈hexagons,E107AdjacentHull.Poly (inputPolygon h x s)) :
    ∀t∈initialTurns, 0<value x t := by
  intro t ht
  obtain ⟨ab,bc,s,hs,sa,sb,sc⟩ := incidence t ht
  have inside {i : Id} (m : i∈s) : x i∈inputPolygon h x s :=
    mem_insert_of_mem (mem_image_of_mem x (List.mem_toFinset.mpr m))
  have nq := seeds s hs h (mem_insert_self ..) _ (inside sa) _ (inside sb) _ (inside sc)
  have nonneg := (mul_nonneg_iff_of_pos_left (mul_pos
    (mul_pos (angular _ _ ab) (angular _ _ (ab.trans bc))) (angular _ _ bc))).mp nq
  have ambient (i : Id) : x i∈insert h (points x) :=
    mem_insert_of_mem (mem_image_of_mem x (mem_univ i))
  have distinct {i j : Id} (ij : i<j) : x i≠x j := by
    intro eq
    have bad := angular _ _ ij
    simp [eq,area,mul_comm] at bad
  exact lt_of_le_of_ne nonneg (gp _ (ambient _) _ (ambient _) _ (ambient _)
    (distinct ab) (distinct (ab.trans bc)) (distinct bc)).symm

/-- Fourteen initial turns force an explicitly listed rooted heptagon or
the heptagon on 18,16,12,11,10,5,2. -/
theorem replacement_from_turns {h : Point} {x : Id→Point} (angular : Angular h x)
    (gp : GP (insert h (points x))) (known : ∀t∈initialTurns, 0<value x t) :
    (∃i, (rootedCandidate h x i).card=7 ∧ E107AdjacentHull.Poly (rootedCandidate h x i)) ∨
      (capCandidate x).card=7 ∧ E107AdjacentHull.Poly (capCandidate x) := by
  have one : 0<area (x 1) (x 4) (x 5) := known (1,4,5) (by decide)
  have two : 0<area (x 4) (x 5) (x 6) := known (4,5,6) (by decide)
  have id : area h (x 4) (x 5)*area (x 1) (x 4) (x 6)=
      area h (x 4) (x 6)*area (x 1) (x 4) (x 5)+area h (x 1) (x 4)*area (x 4) (x 5) (x 6) := by
    unfold area
    ring
  have extra : 0<value x (1,4,6) := (mul_pos_iff_of_pos_left (angular 4 5 (by decide))).mp
    (id ▸ add_pos (mul_pos (angular 4 6 (by decide)) one) (mul_pos (angular 1 4 (by decide)) two))
  let w (t : Fin 4) : Threat x capPath t :=
    { path := paths t
      order := path_order t
      missing := slots t
      shared := align t
      others := by
        intro j distinct
        change 0≤value x (triple (paths t) j)
        rcases remaining t j distinct with case1|case2
        · exact (known _ case1).le
        · rw [case2]
          exact extra.le }
  have cup : 0<area (x (capPath 0)) (x 10) (x (capPath (Fin.last 5))) :=
    known (3,10,11) (by decide)
  exact threatened_candidates angular gp capPath cap_order 10 (by decide) (by decide) cup w

/-- The complete incidence implication for twelve convex hexagons on
fourteen labels, with no orientation input besides the local angular order. -/
theorem replacement_from_hexagons {h : Point} {x : Id→Point} (angular : Angular h x)
    (gp : GP (insert h (points x))) (seeds : ∀s∈hexagons,E107AdjacentHull.Poly (inputPolygon h x s)) :
    (∃i, (rootedCandidate h x i).card=7 ∧ E107AdjacentHull.Poly (rootedCandidate h x i)) ∨
      (capCandidate x).card=7 ∧ E107AdjacentHull.Poly (capCandidate x) :=
  replacement_from_turns angular gp (turns_from_hexagons angular gp seeds)

#print axioms turns_from_hexagons
#print axioms replacement_from_turns
#print axioms replacement_from_hexagons

end E107FourteenChainForcing
