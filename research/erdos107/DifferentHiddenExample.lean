import Mathlib

/-! An integer eleven-point configuration with incompatible hidden-vertex
choices on the same triple and no convex seven-subset. -/

namespace DifferentHiddenExample

def positions : Array (ℤ×ℤ) :=
  #[(-1,1),(1,1),(0,0),(-5,3),(-10,4),(-11,2),(-11,4),(6,5),(8,6),(11,6),(11,7)]

def det (i j k : ℕ) : ℤ :=
  let a := positions[i]!
  let b := positions[j]!
  let c := positions[k]!
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def convexQuad : List ℕ→Bool
  | [i,j,k,l] => decide (0<det i j k*det i j l*det i k l*det j k l)
  | _ => false

def convex (s : List ℕ) : Bool := (s.sublistsLen 4).all convexQuad

def inside (i j k x : ℕ) : Bool :=
  [det x j k,det i x k,det i j x].all (fun d => decide (0<d*det i j k))

def A : List ℕ := [3,4,5,6]
def B : List ℕ := [7,8,9,10]
def T : List ℕ := [0,1,2]
def labels := List.range 11

theorem all_triples_general :
    (labels.sublistsLen 3).length=165 ∧ (labels.sublistsLen 3).all (fun
      | [i,j,k] => decide (det i j k≠0) | _ => false)=true := by decide +kernel

theorem different_hidden_vertices :
    A.all (fun a => inside 1 2 a 0)=true ∧ B.all (fun b => inside 0 2 b 1)=true := by decide +kernel

theorem six_repair_hexagons :
    [A,B].all (fun core => (T.sublistsLen 2).all (fun pair => convex (pair++core)))=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem all_seven_subsets_fail :
    (labels.sublistsLen 7).length=330 ∧ (labels.sublistsLen 7).any convex=false := by decide +kernel

#print axioms all_triples_general
#print axioms different_hidden_vertices
#print axioms six_repair_hexagons
#print axioms all_seven_subsets_fail
end DifferentHiddenExample
