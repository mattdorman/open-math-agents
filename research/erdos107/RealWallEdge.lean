import OppositeWallEdge
import RationalWall

/-! # Competing cores in a real drawing

Both endpoints of the vertical move may have arbitrary real coordinates.
The four-point determinant test and the directed-edge test depend only on
orientation signs, so they can be evaluated in a simultaneous rational model.
-/

namespace E107RealWallEdge

open Filter Topology
open Finset SignType E107RationalWall E107AdjacentHull E107MutationWall E107OppositeWallEdge

private def drawing {m} (b : Fin m) (moved : Bool) (r : Parameters m ℚ) (order : StrictMono r.1) :
    Fin m ↪ Point := ⟨fun i => (r.1 i, height b moved r i),
      fun _ _ eq => order.injective (congrArg Prod.fst eq)⟩

/-- Four-point convexity test in the original drawing. -/
def Polygon {m} (b : Fin m) (p : Parameters m ℝ) (S : Finset (Fin m)) : Prop :=
  let f := turn b false p
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, 0 ≤ f i j k * f i j l * f i k l * f j k l

/-- The drawing is in general position on both sides, and the designated
triple is the only one whose orientation changes. -/
def Single {m} (b : Fin m) (p : Parameters m ℝ) (T : Finset (Fin m)) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    let f := turn b false p i j k * turn b true p i j k
    if ({i,j,k} : Finset (Fin m)) = T then f < 0 else 0 < f

private theorem signed_model {m} (b : Fin m) (p : Parameters m ℝ) (r : Parameters m ℚ)
    (regular : ∀ moved i j k, i ≠ j → i ≠ k → j ≠ k → turn b moved p i j k ≠ 0)
    (agree : ∀ moved i j k, turn b moved p i j k ≠ 0 →
      0 < turn b moved p i j k * ((turn b moved r i j k : ℚ) : ℝ)) :
    ∀ moved i j k, sign (turn b moved p i j k) = sign (turn b moved r i j k) := by
  intro moved i j k
  by_cases ij : i=j
  · subst j; simp [turn]
  by_cases ik : i=k
  · subst k; simp [turn,mul_comm]
  by_cases jk : j=k
  · subst k; simp [turn,mul_comm]
  rcases mul_pos_iff.mp (agree moved i j k (regular moved i j k ij ik jk)) with h|h
  · rw [sign_pos h.1,sign_pos (by exact_mod_cast h.2)]
  · rw [sign_neg h.1,sign_neg (by exact_mod_cast h.2)]

private theorem polygon_iff {m} {b : Fin m} {p : Parameters m ℝ} {r : Parameters m ℚ}
    (order : StrictMono r.1)
    (signs : ∀ i j k, sign (turn b false p i j k) = sign (turn b false r i j k))
    (S : Finset (Fin m)) : Polygon b p S ↔ ConvexSet (drawing b false r order) S := by
  let e := drawing b false r order
  have test (i j k l : Fin m) :
      (0 ≤ turn b false p i j k * turn b false p i j l * turn b false p i k l * turn b false p j k l) ↔
      0 ≤ four (e i) (e j) (e k) (e l) := by
    change _ ↔ 0 ≤ turn b false r i j k * turn b false r i j l * turn b false r i k l * turn b false r j k l
    rw [← sign_nonneg_iff (a := (_ : ℝ)), ← sign_nonneg_iff (a := (_ : ℚ))]
    simp only [sign_mul,signs]
  constructor
  · intro old z hz w hw s hs t ht
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hs
    obtain ⟨l,hl,rfl⟩ := mem_map.mp ht
    exact (test i j k l).mp (old i hi j hj k hk l hl)
  · intro poly i hi j hj k hk l hl
    exact (test i j k l).mpr (poly _ (mem_map_of_mem e hi) _ (mem_map_of_mem e hj)
      _ (mem_map_of_mem e hk) _ (mem_map_of_mem e hl))

private theorem rational_flip {m} {a b c : Fin m} {p : Parameters m ℝ} {r : Parameters m ℚ}
    (order : StrictMono r.1) (ab : a < b) (bc : b < c) (positive : 0 < turn b false p a b c)
    (single : Single b p {a,b,c})
    (signs : ∀ moved i j k, sign (turn b moved p i j k) = sign (turn b moved r i j k)) :
    VerticalFlip (drawing b false r order) (drawing b true r order) univ a b c := by
  have same (i j k : Fin m) :
      sign (turn b false p i j k * turn b true p i j k) =
      sign (turn b false r i j k * turn b true r i j k) := by simp only [sign_mul,signs]
  have products (i j k : Fin m) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      if ({i,j,k} : Finset (Fin m)) = {a,b,c}
      then turn b false r i j k * turn b true r i j k < 0
      else 0 < turn b false r i j k * turn b true r i j k := by
    have h := single i j k ij ik jk
    change (if _ then _ else _) at h
    split <;> rename_i eq
    · rw [if_pos eq] at h
      exact sign_eq_neg_one_iff.mp ((same i j k).symm.trans (sign_neg h))
    · rw [if_neg eq] at h
      exact sign_eq_one_iff.mp ((same i j k).symm.trans (sign_pos h))
  have gp (moved : Bool) : General (drawing b moved r order) univ := by
    intro s hs t ht u hu st su tu
    obtain ⟨i,_,rfl⟩ := mem_map.mp hs
    obtain ⟨j,_,rfl⟩ := mem_map.mp ht
    obtain ⟨k,_,rfl⟩ := mem_map.mp hu
    have h := products i j k (fun e => st (congrArg _ e)) (fun e => su (congrArg _ e))
      (fun e => tu (congrArg _ e))
    have ne : turn b false r i j k * turn b true r i j k ≠ 0 := by
      split at h <;> first | exact h.ne | exact h.ne'
    cases moved
    · exact (mul_ne_zero_iff.mp ne).1
    · exact (mul_ne_zero_iff.mp ne).2
  refine ⟨gp false, gp true, fun i _ j _ k _ => products i j k, subset_univ _,
    order ab, order bc, rfl, ?_, ?_⟩
  · intro i _ ne
    simp [drawing,height,ne]
  · exact sign_eq_one_iff.mp ((signs false a b c).symm.trans (sign_pos positive))

/-- A single rational model preserves all old triple signs and all four-point
tests at both endpoints of a legal real wall. The new middle ordinate is v. -/
theorem rational_model_near {m} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a < b) (bc : b < c) (rise : y b < v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (G : (Fin m → ℝ × ℝ) → Prop)
    (near : ∀ᶠ z : Parameters m ℝ in 𝓝 (x,y,v), G (fun i => (z.1 i,z.2.1 i))) :
    ∃ p q : Fin m ↪ Point, G (fun i => (((p i).1 : ℝ), ((p i).2 : ℝ))) ∧ VerticalFlip p q univ a b c ∧
      (∀ i j k, sign (turn b false (x,y,v) i j k) = sign (area (p i) (p j) (p k))) ∧
      (∀ S, Polygon b (x,y,v) S ↔ ConvexSet p S) ∧
      (∀ S, Polygon b (x, height b true (x,y,v), v) S ↔ ConvexSet q S) := by
  let p : Parameters m ℝ := (x,y,v)
  obtain ⟨X,Y,V,test,mon,_,agree⟩ := rational_vertical_wall_near b x y v order rise
    {z | G (fun i => (z.1 i,z.2.1 i))} near
  let r : Parameters m ℚ := (X,Y,V)
  have regular : ∀ moved i j k, i ≠ j → i ≠ k → j ≠ k → turn b moved p i j k ≠ 0 := by
    intro moved i j k ij ik jk
    have h := single i j k ij ik jk
    have ne : turn b false p i j k * turn b true p i j k ≠ 0 := by
      change (if _ then _ else _) at h
      split at h <;> first | exact h.ne | exact h.ne'
    cases moved
    · exact (mul_ne_zero_iff.mp ne).1
    · exact (mul_ne_zero_iff.mp ne).2
  have signs := signed_model b p r regular agree
  have wall := rational_flip (r := r) mon ab bc positive single signs
  refine ⟨drawing b false r mon,drawing b true r mon,test,wall,signs false,polygon_iff mon (signs false),?_⟩
  let p' : Parameters m ℝ := (p.1,height b true p,p.2.2)
  let r' : Parameters m ℚ := (r.1,height b true r,r.2.2)
  have compared (i j k) : sign (turn b false p' i j k) = sign (turn b false r' i j k) :=
    signs true i j k
  exact polygon_iff (r := r') mon compared

/-- All four-point tests at both endpoints are preserved in one rational model. -/
theorem rational_model {m} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a < b) (bc : b < c) (rise : y b < v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c}) :
    ∃ p q : Fin m ↪ Point, VerticalFlip p q univ a b c ∧
      (∀ i j k, sign (turn b false (x,y,v) i j k) = sign (area (p i) (p j) (p k))) ∧
      (∀ S, Polygon b (x,y,v) S ↔ ConvexSet p S) ∧
      (∀ S, Polygon b (x, height b true (x,y,v), v) S ↔ ConvexSet q S) := by
  obtain ⟨p,q,_,walls⟩ := rational_model_near order ab bc rise positive single (fun _ => True)
    (Eventually.of_forall (fun _ => trivial))
  exact ⟨p,q,walls⟩

/-- At every legal positive-to-negative vertical flip in a real drawing,
a prescribed nonempty core passes all three deletion tests and fails with
the whole triple exactly when it forms a convex polygon with a,c and lies
strictly to the right of the directed line a→c. -/
theorem competing_core_iff {m} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a < b) (bc : b < c) (rise : y b < v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    {K : Finset (Fin m)} (sep : Disjoint K ({a,b,c} : Finset (Fin m))) (nonempty : K.Nonempty) :
    ((∀ i ∈ ({a,b,c} : Finset (Fin m)), ∀ j ∈ ({a,b,c} : Finset (Fin m)), i ≠ j →
        Polygon b (x,y,v) (insert i (insert j K))) ∧ ¬Polygon b (x,y,v) (K ∪ {a,b,c})) ↔
      Polygon b (x,y,v) (insert a (insert c K)) ∧ ∀ i ∈ K, turn b false (x,y,v) a c i < 0 := by
  obtain ⟨p,q,wall,signs,poly,_⟩ := rational_model order ab bc rise positive single
  have side (i : Fin m) : turn b false (x,y,v) a c i < 0 ↔ area (p a) (p c) (p i) < 0 := by
    rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, signs]
  change ((∀ i ∈ _, ∀ j ∈ _, i ≠ j → Polygon b (x,y,v) _) ∧ ¬Polygon b (x,y,v) _) ↔
    Polygon b (x,y,v) _ ∧ ∀ i ∈ K, turn b false (x,y,v) a c i < 0
  simp only [poly,side]
  exact E107OppositeWallEdge.competing_core_iff wall (subset_univ K) sep nonempty

#print axioms rational_model_near
#print axioms rational_model
#print axioms competing_core_iff
end E107RealWallEdge
