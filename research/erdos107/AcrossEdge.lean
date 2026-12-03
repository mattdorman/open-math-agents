import RepairDegrees

/-! # Extending a convex polygon across an edge

A point across the line through two fixed vertices extends the polygon if
its quadruple with those vertices and each remaining vertex is convex.
-/

namespace E107AcrossEdge
open Finset E107AdjacentHull E107RepairClique E107ExtensionGeometry
open scoped Classical

private theorem restrict_poly {S T : Finset Point} (old : E107AdjacentHull.Poly S) (sub : T ⊆ S) : E107AdjacentHull.Poly T :=
  fun p hp q hq r hr s hs => old p (sub hp) q (sub hq) r (sub hr) s (sub hs)

private theorem add_fourth {a b c d : Point} (old : E107AdjacentHull.Poly {b,c,d})
    (face : 0 ≤ four a b c d) : E107AdjacentHull.Poly {a,b,c,d} := by
  apply (poly_insert a _).mpr
  refine ⟨old, (faces_insert a b {c,d}).mpr ⟨?_,?_⟩⟩
  · intro x hx y hy z hz
    simp only [mem_insert, mem_singleton] at hx hy hz
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
      simp [four, area, mul_comm]
  · intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    have back : 0 ≤ four a b d c := (quad_swap34 a b c d).symm ▸ face
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | assumption | simp [four, area, mul_comm]

/-- If all four-point tests across the edge pass, the new point extends the entire polygon. -/
theorem extend_across_edge {M P : Finset Point} {a c w : Point}
    (gp : GP M) (am : a∈M) (cm : c∈M) (wm : w∈M) (pm : P⊆M)
    (ac : a≠c) (wa : w≠a) (wc : w≠c) (ap : a∉P) (cp : c∉P) (wp : w∉P)
    (base : E107AdjacentHull.Poly (insert a (insert c P)))
    (side : ∀x∈P, area a c w * area a c x < 0)
    (quad : ∀x∈P, 0≤four a c w x) : E107AdjacentHull.Poly (insert w (insert a (insert c P))) := by
  classical
  let K : Finset Point := {a,c}
  have fresh {x : Point} (hx : x∈P) : x≠a ∧ x≠c ∧ x≠w :=
    ⟨fun eq=>ap (eq ▸ hx), fun eq=>cp (eq ▸ hx), fun eq=>wp (eq ▸ hx)⟩
  have old (x : Point) (hx : x∈P) : E107AdjacentHull.Poly (insert x K) := by
    apply restrict_poly base
    exact insert_subset (mem_insert_of_mem (mem_insert_of_mem hx))
      (insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..))))
  have one (x : Point) (hx : x∈P) : E107AdjacentHull.Poly (insert w (insert x K)) := by
    apply add_fourth (old x hx)
    have perm : four w x a c = four a c w x := by unfold four area; ring
    rw [perm]; exact quad x hx
  have five (x : Point) (hx : x∈P) (y : Point) (hy : y∈P) (xy : x≠y) :
      E107AdjacentHull.Poly {w,x,y,a,c} := by
    let Z : Finset Point := {w,x,y}
    have km : K⊆M := insert_subset am (singleton_subset_iff.mpr cm)
    have zm : Z⊆M := insert_subset wm (insert_subset (pm hx) (singleton_subset_iff.mpr (pm hy)))
    have dis : Disjoint K Z := by
      apply disjoint_left.mpr
      intro z zk ze
      simp only [K,Z,mem_insert,mem_singleton] at zk ze
      obtain ⟨xa,xc,_⟩ := fresh hx
      obtain ⟨ya,yc,_⟩ := fresh hy
      rcases zk with rfl|rfl <;> rcases ze with eq|eq|eq <;> grind
    have size : Z.card=3 := by simp [Z,xy,(fresh hx).2.2.symm,(fresh hy).2.2.symm]
    have pairXY : E107AdjacentHull.Poly (insert x (insert y K)) := by
      apply restrict_poly base
      refine insert_subset (mem_insert_of_mem (mem_insert_of_mem hx)) ?_
      refine insert_subset (mem_insert_of_mem (mem_insert_of_mem hy)) ?_
      exact insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..)))
    have pairs : ∀u∈Z,∀v∈Z,u≠v → E107AdjacentHull.Poly (insert u (insert v K)) := by
      intro u hu v hv uv
      have wx := one x hx
      have wy := one y hy
      have xw := insert_comm w x K ▸ wx
      have yw := insert_comm w y K ▸ wy
      have yx := insert_comm x y K ▸ pairXY
      simp only [Z,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | contradiction | assumption
    have split : Splits K Z := ⟨a,by simp [K],c,by simp [K],w,by simp [Z],x,by simp [Z],
      ac,(fresh hx).2.2.symm,side x hx⟩
    have unionM := union_subset km zm
    obtain ⟨H,sub,_,count,poly⟩ := crossing_forces_gain
      (M:=K∪Z) (fun p hp q hq r hr=>gp p (unionM hp) q (unionM hq) r (unionM hr))
      subset_union_left subset_union_right dis size.ge pairs (Or.inl split)
    have total : (K∪Z).card=K.card+3 := by rw [card_union_of_disjoint dis,size]
    have full : H=K∪Z := eq_of_subset_of_card_le sub (total.trans count.symm).le
    apply restrict_poly (full ▸ poly)
    intro z hz
    simp only [K,Z,mem_union,mem_insert,mem_singleton] at hz ⊢
    tauto
  let B : Finset Point := {w,a}
  let Q := insert c P
  have bm : B⊆M := insert_subset wm (singleton_subset_iff.mpr am)
  have qm : Q⊆M := insert_subset cm pm
  have dis : Disjoint B Q := by
    apply disjoint_left.mpr
    intro z hz inQ
    simp only [B,Q,mem_insert,mem_singleton] at hz inQ
    rcases hz with rfl|rfl <;> rcases inQ with eq|hit <;> contradiction
  have pairs : ∀x∈Q,∀y∈Q,x≠y → E107AdjacentHull.Poly (insert x (insert y B)) := by
    intro x hx y hy xy
    rcases mem_insert.mp hx with rfl|px
    · have py := (mem_insert.mp hy).resolve_left xy.symm
      apply restrict_poly (one y py)
      intro z hz
      simp only [B,K,mem_insert,mem_singleton] at hz ⊢
      tauto
    rcases mem_insert.mp hy with rfl|py
    · apply restrict_poly (one x px)
      intro z hz
      simp only [B,K,mem_insert,mem_singleton] at hz ⊢
      tauto
    · apply restrict_poly (five x px y py xy)
      intro z hz
      simp only [B,mem_insert,mem_singleton] at hz ⊢
      tauto
  have sub := union_subset bm qm
  have localGP : GP (B∪Q) := fun x hx y hy z hz => gp x (sub hx) y (sub hy) z (sub hz)
  apply (poly_insert w _).mpr
  refine ⟨base,(faces_insert w a Q).mpr ⟨?_,?_⟩⟩
  · intro x hx y hy z hz
    by_cases xy : x=y
    · subst y; simp [four,area,mul_comm]
    by_cases xz : x=z
    · subst z; simp [four,area,mul_comm]
    by_cases yz : y=z
    · subst z; simp [four,area,mul_comm]
    have face := ((poly_insert a Q).mp base).2 x hx y hy z hz
    have three := (triple_iff_at localGP dis (show a∈B by simp [B]) pairs hx hy hz xy xz yz).mpr face
    exact three w (by simp [B]) x (by simp) y (by simp) z (by simp)
  · intro x hx y hy
    by_cases xy : x=y
    · subst y; simp [four,area,mul_comm]
    exact pairs x hx y hy xy w (by simp [B]) a (by simp [B]) x (by simp) y (by simp)

#print axioms extend_across_edge
end E107AcrossEdge
