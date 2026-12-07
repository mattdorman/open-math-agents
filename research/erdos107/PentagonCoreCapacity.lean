import PentagonRectangle
import ResidualPentagonChains

/-! # A convex old core occupies each pentagon rectangle at most once

When a convex-independent set contains both anchor endpoints, two
distinct vertices below their chord have the same strict order in both
ray coordinates. Two such vertices in a pentagon rectangle give a
convex heptagon. This applies to cores of arbitrary size.
-/
namespace E107PentagonCoreCapacity
open Finset
open E107MutationSaturation (Point orient)
open E107OpposedTriples (Positive)
open E107PentagonRectangle (A B s t triangle InRect Increases)
open scoped Classical

/-- Weakly opposite ray orders put y in the closed triangle ABx, including the cases of tied coordinates. -/
theorem triangle_of_weak {x y : Point} (hx : x.2<0) (hy : y.2<0)
    (near : s x ≤ s y) (far : t y ≤ t x) : y∈triangle x := by
  let a := -y.2 * (t x - t y)
  let b := -y.2 * (s y - s x)
  let c := y.2/x.2
  have ha : 0≤a := mul_nonneg (neg_nonneg.mpr hy.le) (sub_nonneg.mpr far)
  have hb : 0≤b := mul_nonneg (neg_nonneg.mpr hy.le) (sub_nonneg.mpr near)
  have hc : 0≤c := (div_pos_of_neg_of_neg hy hx).le
  have total : a+b+c=1 := by
    dsimp [a,b,c,s,t]
    field_simp [hx.ne,hy.ne]
    ring
  have weighted : a • A + b • B + c • x = y := by
    apply Prod.ext
    · change a*0 + b*1 + c*x.1=y.1
      dsimp [a,b,c,s,t]
      field_simp [hx.ne,hy.ne]
      ring
    · change a*0 + b*0 + c*x.2=y.2
      dsimp [c]
      field_simp [hx.ne]
      ring
  let weights : Fin 3 → ℝ := ![a,b,c]
  let corners : Fin 3 → Point := ![A,B,x]
  have nonneg (i : Fin 3) (_ : i∈(univ : Finset (Fin 3))) : 0≤weights i := by
    fin_cases i <;> first | exact ha | exact hb | exact hc
  have sum : ∑ i ∈ univ, weights i=1 := by simpa [Fin.sum_univ_succ,weights,add_assoc] using total
  have vertices (i : Fin 3) (_ : i∈(univ : Finset (Fin 3))) : corners i∈convexHull ℝ {A,B,x} := by
    apply subset_convexHull
    fin_cases i <;> simp [corners]
  have h := (convex_convexHull ℝ ({A,B,x} : Set Point)).sum_mem nonneg sum vertices
  simpa [Fin.sum_univ_succ,weights,corners,←add_assoc,weighted,triangle] using h

private theorem outside_triangle {C : Set Point} (core : ConvexIndependent ℝ ((↑) : C → Point))
    (atA : A∈C) (atB : B∈C) {x y : Point} (memX : x∈C) (memY : y∈C)
    (low : y.2<0) (ne : x≠y) : y∉triangle x := by
  have a : A≠y := by rintro rfl;exact (lt_irrefl (0:ℝ)) low
  have b : B≠y := by rintro rfl;exact (lt_irrefl (0:ℝ)) low
  have includeVertices : ({A,B,x} : Set Point)⊆C \ {y} := by
    intro z hz
    rcases (show z=A ∨ z=B ∨ z=x by simpa using hz) with rfl|rfl|rfl
    · exact ⟨atA,a⟩
    · exact ⟨atB,b⟩
    · exact ⟨memX,ne⟩
  intro mem
  exact (convexIndependent_set_iff_notMem_convexHull_sdiff.mp core y memY) (convexHull_mono includeVertices mem)

/-- Any two distinct vertices of a convex core below the anchors are strictly comparable in both ray coordinates. -/
theorem comparable {C : Set Point} (core : ConvexIndependent ℝ ((↑) : C → Point))
    (atA : A∈C) (atB : B∈C) {x y : Point} (memX : x∈C) (memY : y∈C)
    (hx : x.2<0) (hy : y.2<0) (ne : x≠y) : Increases x y ∨ Increases y x := by
  have notY (near : s x ≤ s y) (far : t y ≤ t x) : False :=
    outside_triangle core atA atB memX memY hy ne (triangle_of_weak hx hy near far)
  have notX (near : s y ≤ s x) (far : t x ≤ t y) : False :=
    outside_triangle core atA atB memY memX hx ne.symm (triangle_of_weak hy hx near far)
  rcases le_total (s x) (s y) with forward|reverse
  · have ordered : t x < t y := lt_of_not_ge (notY forward)
    exact Or.inl ⟨lt_of_not_ge (fun back => notX back ordered.le),ordered⟩
  · have ordered : t y < t x := lt_of_not_ge (notX reverse)
    exact Or.inr ⟨lt_of_not_ge (fun back => notY back ordered.le),ordered⟩

/-- Two members of a convex core lying in the same window complete this pentagon to a convex seven. -/
theorem pair_heptagon {u v w : Point} (pent : Positive ![A,B,u,v,w])
    {C : Set Point} (core : ConvexIndependent ℝ ((↑) : C → Point)) (atA : A∈C) (atB : B∈C)
    {x y : Point} (memX : x∈C) (memY : y∈C) (hx : x.2<0) (hy : y.2<0) (ne : x≠y)
    (rx : InRect u w x) (ry : InRect u w y) : ConvexIndependent ℝ ![A,x,y,B,u,v,w] := by
  rcases comparable core atA atB memX memY hx hy ne with up|down
  · exact E107MutationSaturation.convex_of_order ((E107PentagonRectangle.positive_iff_rectangle pent hx hy).mpr ⟨rx,ry,up⟩)
  · have alt := E107MutationSaturation.convex_of_order
      ((E107PentagonRectangle.positive_iff_rectangle pent hy hx).mpr ⟨ry,rx,down⟩)
    let swap := (Equiv.swap (1:Fin 7) 2).toEmbedding
    have order : ![A,y,x,B,u,v,w] ∘ swap = ![A,x,y,B,u,v,w] := by funext i;fin_cases i <;> rfl
    exact order ▸ alt.comp_embedding swap

/-- In an indexed convex core, absence of this kind of heptagon bounds the number of old indices in each rectangle by one. -/
theorem rectangle_capacity {ι : Type*} {f : ι → Point} (core : ConvexIndependent ℝ f)
    (atA : A∈Set.range f) (atB : B∈Set.range f) (old : Finset ι) (low : ∀ i∈old, (f i).2<0)
    {u v w : Point} (pent : Positive ![A,B,u,v,w])
    (avoid : ∀ i∈old, ∀ j∈old, i≠j → ¬ConvexIndependent ℝ ![A,f i,f j,B,u,v,w]) :
    (old.filter fun i => InRect u w (f i)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨mi,ri⟩ := mem_filter.mp hi
  obtain ⟨mj,rj⟩ := mem_filter.mp hj
  by_contra ne
  exact avoid i mi j mj ne (pair_heptagon pent core.range atA atB (Set.mem_range_self i) (Set.mem_range_self j)
    (low i mi) (low j mj) (core.injective.ne ne) ri rj)

/-- On an aligned chain, a rectangle contains every intermediate vertex between two of its members. -/
theorem rectangle_interval {u w x y z : Point} (xy : Increases x y) (yz : Increases y z)
    (hx : InRect u w x) (hz : InRect u w z) : InRect u w y :=
  ⟨hx.1.trans xy.1,yz.2.trans hz.2⟩

/-- Any two members in an increasing finite chain produce consecutive members starting at the first. -/
theorem adjacent_in_rectangle {n : ℕ} {f : Fin n → Point} (aligned : ∀i j, i<j → Increases (f i) (f j))
    {u w : Point} {i j : Fin n} (ij : i<j) (fi : InRect u w (f i)) (fj : InRect u w (f j)) :
    ∃ k : Fin n, k.val=i.val+1 ∧ InRect u w (f k) := by
  have bound : i.val+1 ≤ j.val := ij
  let k : Fin n := ⟨i.val+1,lt_of_le_of_lt bound j.isLt⟩
  refine ⟨k,rfl,?_⟩
  rcases eq_or_lt_of_le (show k≤j from bound) with eq|lt
  · exact eq ▸ fj
  · exact rectangle_interval (aligned i k (show i.val < i.val+1 by omega)) (aligned k j lt) fi fj

open E107SeedFamily (I)
open E107SeedRepair (Word Fits)
open E107ResidualPentagons (front polygon pentagon)

/-- The actual seven stationary vertices given by any twice-occupied named rectangle. -/
theorem named_pair {p : I → Point} {sig : Word} (fit : Fits p sig) (a : p 0=A) (b : p 1=B) (k : Fin 4)
    {C : Set Point} (core : ConvexIndependent ℝ ((↑) : C → Point)) (atA : A∈C) (atB : B∈C)
    {x y : Point} (memX : x∈C) (memY : y∈C) (hx : x.2<0) (hy : y.2<0) (ne : x≠y)
    (rx : InRect (p (front k).1) (p (front k).2.2) x) (ry : InRect (p (front k).1) (p (front k).2.2) y) :
    ConvexIndependent ℝ (polygon p x y (front k)) := by
  have pent : Positive ![A,B,p (front k).1,p (front k).2.1,p (front k).2.2] := by
    simpa only [pentagon,a,b] using E107ResidualPentagons.front_positive fit k
  simpa only [polygon,a,b] using pair_heptagon pent core atA atB memX memY hx hy ne rx ry

/-- Each of the four named flank pentagons has unit capacity on a convex old core in a normalized drawing. -/
theorem named_capacity {p : I → Point} {sig : Word} (fit : Fits p sig) (a : p 0=A) (b : p 1=B)
    {ι : Type*} {f : ι → Point} (core : ConvexIndependent ℝ f)
    (atA : A∈Set.range f) (atB : B∈Set.range f) (old : Finset ι) (low : ∀ i∈old, (f i).2<0)
    (k : Fin 4) (avoid : ∀ i∈old, ∀j∈old, i≠j → ¬ConvexIndependent ℝ (polygon p (f i) (f j) (front k))) :
    (old.filter fun i => InRect (p (front k).1) (p (front k).2.2) (f i)).card≤1 := by
  apply rectangle_capacity core atA atB old low
  · simpa only [pentagon,a,b] using E107ResidualPentagons.front_positive fit k
  · simpa only [polygon,a,b] using avoid

/-- Consequently, across the four windows there are at most four incidences with core vertices. -/
theorem named_incidence_bound {p : I → Point} {sig : Word} (fit : Fits p sig) (a : p 0=A) (b : p 1=B)
    {ι : Type*} {f : ι → Point} (core : ConvexIndependent ℝ f)
    (atA : A∈Set.range f) (atB : B∈Set.range f) (old : Finset ι) (low : ∀ i∈old, (f i).2<0)
    (avoid : ∀ k : Fin 4, ∀ i∈old, ∀j∈old, i≠j → ¬ConvexIndependent ℝ (polygon p (f i) (f j) (front k))) :
    (∑ k : Fin 4, (old.filter fun i => InRect (p (front k).1) (p (front k).2.2) (f i)).card) ≤ 4 := by
  simpa using sum_le_sum (s:=univ) (fun k _ => named_capacity fit a b core atA atB old low k (avoid k))

#print axioms named_pair
#print axioms named_incidence_bound
#print axioms adjacent_in_rectangle
#print axioms triangle_of_weak
#print axioms comparable
#print axioms pair_heptagon
#print axioms rectangle_capacity
#print axioms named_capacity
end E107PentagonCoreCapacity
