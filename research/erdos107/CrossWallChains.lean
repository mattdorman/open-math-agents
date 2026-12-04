import ChainForcing
import WallEdgeChart

/-! # Gluing convex chains on opposite sides of a critical edge

Two polygons with a common edge on opposite sides glue to a convex polygon
precisely when every cross pair forms a convex quadrilateral with the edge.
This detects surviving heptagons using two or three vertices from the inner
chain of a disappearing hexagon.
-/

namespace E107CrossWallChains

open Finset E107AdjacentHull E107EdgeChainChart
open scoped Classical

private theorem nonzero_at_ends {a c x : Point} (h : area a c x ≠ 0) : x ≠ a ∧ x ≠ c := by
  constructor <;> rintro rfl <;> apply h <;> simp [area,mul_comm]

private theorem merge_root {M A B : Finset Point} {a : Point} (gp : GP M) (am : a ∈ M)
    (asub : A ⊆ M) (bsub : B ⊆ M) (fresh : a ∉ A ∪ B)
    (left : E107AdjacentHull.Poly (insert a A)) (right : E107AdjacentHull.Poly (insert a B))
    (addLeft : ∀ v ∈ B, E107AdjacentHull.Poly (insert v (insert a A)))
    (addRight : ∀ u ∈ A, E107AdjacentHull.Poly (insert u (insert a B))) :
    E107AdjacentHull.Poly (insert a (A ∪ B)) := by
  have faces : Faces a (A ∪ B) := by
    intro i hi j hj k hk
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj <;>
      rcases mem_union.mp hk with hk|hk
    · exact left a (by simp) i (by simp [hi]) j (by simp [hj]) k (by simp [hk])
    · exact addLeft k hk a (by simp) i (by simp [hi]) j (by simp [hj]) k (by simp)
    · exact addLeft j hj a (by simp) i (by simp [hi]) j (by simp) k (by simp [hk])
    · exact addRight i hi a (by simp) i (by simp) j (by simp [hj]) k (by simp [hk])
    · exact addLeft i hi a (by simp) i (by simp) j (by simp [hj]) k (by simp [hk])
    · exact addRight j hj a (by simp) i (by simp [hi]) j (by simp) k (by simp [hk])
    · exact addRight k hk a (by simp) i (by simp [hi]) j (by simp [hj]) k (by simp)
    · exact right a (by simp) i (by simp [hi]) j (by simp [hj]) k (by simp [hk])
  exact (poly_insert a _).mpr ⟨E107RepairClique.poly_of_root_faces gp am (union_subset asub bsub) fresh faces, faces⟩

/-- All cross-quadrilateral tests are necessary and sufficient for gluing
the two chains. The conclusion concerns their entire union. -/
theorem glue_iff {M U V : Finset Point} {a c : Point} (gp : GP M) (am : a ∈ M) (cm : c ∈ M)
    (us : U ⊆ M) (vs : V ⊆ M) (ac : a ≠ c) (above : ∀ u ∈ U, 0 < area a c u)
    (below : ∀ v ∈ V, area a c v < 0) (upper : E107AdjacentHull.Poly (insert a (insert c U)))
    (lower : E107AdjacentHull.Poly (insert a (insert c V))) :
    E107AdjacentHull.Poly (insert a (insert c (U ∪ V))) ↔
      ∀ u ∈ U, ∀ v ∈ V, 0 ≤ four a c u v := by
  have awayU {u} (hu : u ∈ U) := nonzero_at_ends (above u hu).ne'
  have awayV {v} (hv : v ∈ V) := nonzero_at_ends (below v hv).ne
  have dis : Disjoint U V := disjoint_left.mpr (fun _ hu hv => (above _ hu).not_gt (below _ hv))
  constructor
  · intro all u hu v hv
    exact all a (by simp) c (by simp) u (by simp [hu]) v (by simp [hv])
  · intro cross
    have sets : insert c U ∪ insert c V = insert c (U ∪ V) := by ext; simp
    rw [← sets]
    apply merge_root gp am (insert_subset cm us) (insert_subset cm vs) _ upper lower
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · simpa only [insert_eq_of_mem (show v ∈ insert a (insert v U) by simp)] using upper
      exact E107AcrossEdge.extend_across_edge gp am cm (vs hv) us ac (awayV hv).1 (awayV hv).2
        (fun h => (awayU h).1 rfl) (fun h => (awayU h).2 rfl) (fun h => disjoint_left.mp dis h hv)
        upper (fun u hu => mul_neg_of_neg_of_pos (below v hv) (above u hu))
        (fun u hu => (quad_swap34 a c u v).symm ▸ cross u hu v hv)
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · simpa only [insert_eq_of_mem (show u ∈ insert a (insert u V) by simp)] using lower
      exact E107AcrossEdge.extend_across_edge gp am cm (us hu) vs ac (awayU hu).1 (awayU hu).2
        (fun h => (awayV h).1 rfl) (fun h => (awayV h).2 rfl) (fun h => disjoint_left.mp dis hu h)
        lower (fun v hv => mul_neg_of_pos_of_neg (above u hu) (below v hv)) (cross u hu)
    · simp only [mem_union,mem_insert,not_or]
      exact ⟨⟨ac,fun h => (awayU h).1 rfl⟩,ac,fun h => (awayV h).1 rfl⟩

#print axioms glue_iff

private theorem seven_from_chains {n : ℕ} {M U : Finset Point} {a c : Point} {z : Fin n → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a ≠ c) (us : U ⊆ M) (zs : ∀ i, z i ∈ M)
    (above : ∀ u ∈ U, 0 < area a c u) (below : ∀ i, area a c (z i) < 0)
    (upper : E107AdjacentHull.Poly (insert a (insert c U)))
    (atA : E107ChainForcing.Angular a z) (atC : E107ChainForcing.Angular c z)
    (cross : ∀ u ∈ U, ∀ i, 0 ≤ four a c u (z i)) (turns : Turns z) (size : U.card + n = 5) :
    ∃ S ⊆ M, S.card = 7 ∧ E107AdjacentHull.Poly S := by
  let V := points z
  have inV (v : Point) (hv : v ∈ V) : ∃ i, z i = v := by
    obtain ⟨i,_,eq⟩ := mem_image.mp hv
    exact ⟨i,eq⟩
  have vs : V ⊆ M := by intro v hv; obtain ⟨i,rfl⟩ := inV v hv; exact zs i
  have neg (v) (hv : v ∈ V) : area a c v < 0 := by
    obtain ⟨i,rfl⟩ := inV v hv; exact below i
  have rev (i) : 0 < area c a (z i) := by
    rw [show area c a (z i) = -area a c (z i) by unfold area; ring]
    exact neg_pos.mpr (below i)
  have lower : E107AdjacentHull.Poly (insert a (insert c V)) := by
    rw [insert_comm]
    exact (polygon_iff_turns rev atC atA).mpr turns
  have full := (glue_iff gp am cm us vs ac above neg upper lower).mpr
    (fun u hu v hv => by obtain ⟨i,rfl⟩ := inV v hv; exact cross u hu i)
  have dis : Disjoint U V := disjoint_left.mpr (fun _ hu hv => (above _ hu).not_gt (neg _ hv))
  have freeA : a ∉ U ∪ V := by
    intro mem
    rcases mem_union.mp mem with h|h
    · exact (nonzero_at_ends (above a h).ne').1 rfl
    · exact (nonzero_at_ends (neg a h).ne).1 rfl
  have freeC : c ∉ U ∪ V := by
    intro mem
    rcases mem_union.mp mem with h|h
    · exact (nonzero_at_ends (above c h).ne').2 rfl
    · exact (nonzero_at_ends (neg c h).ne).2 rfl
  refine ⟨_,insert_subset am (insert_subset cm (union_subset us vs)),?_,full⟩
  rw [card_insert_of_notMem (by simp [ac,freeA]),card_insert_of_notMem freeC,
    card_union_of_disjoint dis,show V.card = n from E107ChainForcing.size_of_angular atA,size]

/-- Three old inner vertices and two opposite vertices in common angular
order already give seven when all six cross pairs complete the edge. -/
theorem two_over_three {M U : Finset Point} {a c : Point} {z : Fin 2 → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a ≠ c) (us : U ⊆ M) (zs : ∀ i, z i ∈ M)
    (size : U.card = 3) (above : ∀ u ∈ U, 0 < area a c u) (below : ∀ i, area a c (z i) < 0)
    (upper : E107AdjacentHull.Poly (insert a (insert c U)))
    (atA : E107ChainForcing.Angular a z) (atC : E107ChainForcing.Angular c z)
    (cross : ∀ u ∈ U, ∀ i, 0 ≤ four a c u (z i)) :
    ∃ S ⊆ M, S.card = 7 ∧ E107AdjacentHull.Poly S :=
  seven_from_chains gp am cm ac us zs above below upper atA atC cross
    (fun i j k ij jk => by omega) (by omega)

private theorem rise_over_two {n : ℕ} {M U : Finset Point} {a c : Point} {z : Fin n → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a ≠ c) (us : U ⊆ M) (zs : ∀ i, z i ∈ M)
    (size : U.card = 2) (above : ∀ u ∈ U, 0 < area a c u) (below : ∀ i, area a c (z i) < 0)
    (upper : E107AdjacentHull.Poly (insert a (insert c U)))
    (atA : E107ChainForcing.Angular a z) (atC : E107ChainForcing.Angular c z)
    (cross : ∀ u ∈ U, ∀ i, 0 ≤ four a c u (z i))
    (rise : ∃ i j k : Fin n, i < j ∧ j < k ∧ 0 ≤ area (z i) (z j) (z k)) :
    ∃ S ⊆ M, S.card = 7 ∧ E107AdjacentHull.Poly S := by
  obtain ⟨i,j,k,ij,jk,turn⟩ := rise
  let f : Fin 3 → Fin n := ![i,j,k]
  have order : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
    intro t; fin_cases t <;> first | exact ij | exact jk)
  have triple : Turns (z ∘ f) := by
    intro u v w uv vw
    have h1 : u = 0 := by omega
    have h2 : v = 1 := by omega
    have h3 : w = 2 := by omega
    subst u; subst v; subst w
    exact turn
  exact seven_from_chains gp am cm ac us (fun t => zs (f t)) above (fun t => below (f t)) upper
    (fun u v uv => atA _ _ (order uv)) (fun u v uv => atC _ _ (order uv))
    (fun u hu t => cross u hu (f t)) triple (by omega)

/-- With two old inner vertices it suffices to have seven opposite vertices
in common angular order compatible with both. A nonnegative inner triple
glues across the edge. Otherwise the seven candidates themselves form a cap. -/
theorem seven_over_two {M U : Finset Point} {a c : Point} {z : Fin 7 → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a ≠ c) (us : U ⊆ M) (zs : ∀ i, z i ∈ M)
    (size : U.card = 2) (above : ∀ u ∈ U, 0 < area a c u) (below : ∀ i, area a c (z i) < 0)
    (upper : E107AdjacentHull.Poly (insert a (insert c U)))
    (atA : E107ChainForcing.Angular a z) (atC : E107ChainForcing.Angular c z)
    (cross : ∀ u ∈ U, ∀ i, 0 ≤ four a c u (z i)) :
    ∃ S ⊆ M, S.card = 7 ∧ E107AdjacentHull.Poly S := by
  by_cases rise : ∃ i j k : Fin 7, i < j ∧ j < k ∧ 0 ≤ area (z i) (z j) (z k)
  · exact rise_over_two gp am cm ac us zs size above below upper atA atC cross rise
  · have cap : E107ChainForcing.StrictCap z := fun i j k ij jk =>
      lt_of_not_ge (fun h => rise ⟨i,j,k,ij,jk,h⟩)
    refine ⟨points z,?_,E107ChainForcing.size_of_angular atA,E107ChainForcing.cap_poly cap⟩
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact zs i

#print axioms two_over_three
#print axioms seven_over_two

/-- Below the first height of an increasing endpoint chord, an interleaving
ray makes a positive turn. Only comparisons in the two ray orders are used. -/
private theorem inversion_turn {a c p q r : Point} (hp : 0 < area a c p) (hq : 0 < area a c q)
    (hr : 0 < area a c r) (first : 0 < area a p q) (last : 0 < area a q r)
    (under : 0 < area c q p) (up : 0 < area c p r) : 0 < area p q r := by
  let f := chart a c p
  have xp : (f p).1 < (f q).1 := (ray_orders hp hp hq).1.mpr first
  have xr : (f q).1 < (f r).1 := (ray_orders hp hq hr).1.mpr last
  have yq : (f q).2 < (f p).2 := (ray_orders hp hq hp).2.mpr under
  have yr : (f p).2 < (f r).2 := (ray_orders hp hp hr).2.mpr up
  have turn : 0 < area (f p) (f q) (f r) := sub_pos.mpr
    ((mul_neg_of_neg_of_pos (sub_neg.mpr yq) (sub_pos.mpr (xp.trans xr))).trans
      (mul_pos (sub_pos.mpr xp) (sub_pos.mpr yr)))
  exact sign_eq_one_iff.mp ((E107WallEdgeChart.chart_sign hp hp hq hr).symm.trans (sign_pos turn))

/-- Six aligned points over a fixed old pair suffice if a seventh ray lies
between their extreme rays at c and before their first ray at a. That
seventh candidate may fail every cross test with the old polygon. -/
theorem discordant_over_two {n : ℕ} {M U : Finset Point} {a c : Point} {z : Fin n → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a ≠ c) (us : U ⊆ M) (zs : ∀ i, z i ∈ M)
    (size : U.card = 2) (above : ∀ u ∈ U, 0 < area a c u) (below : ∀ i, area a c (z i) < 0)
    (upper : E107AdjacentHull.Poly (insert a (insert c U))) (atC : E107ChainForcing.Angular c z)
    (f : Fin 6 → Fin n) (ord : StrictMono f) (atA : E107ChainForcing.Angular a (z ∘ f))
    (cross : ∀ u ∈ U, ∀ i, 0 ≤ four a c u (z (f i))) {q : Fin n}
    (lo : f 0 < q) (hi : q < f (Fin.last 5)) (outOfOrder : 0 < area a (z q) (z (f 0))) :
    ∃ S ⊆ M, S.card = 7 ∧ E107AdjacentHull.Poly S := by
  by_cases rise : ∃ i j k : Fin 6, i < j ∧ j < k ∧ 0 ≤ area (z (f i)) (z (f j)) (z (f k))
  · exact rise_over_two gp am cm ac us (fun i => zs (f i)) size above (fun i => below (f i)) upper
      atA (fun i j ij => atC _ _ (ord ij)) cross rise
  · have cap : E107ChainForcing.StrictCap (z ∘ f) := fun i j k ij jk =>
      lt_of_not_ge (fun h => rise ⟨i,j,k,ij,jk,h⟩)
    have height (i) : 0 < area c a (z i) := by
      rw [show area c a (z i) = -area a c (z i) by unfold area; ring]
      exact neg_pos.mpr (below i)
    have cup := inversion_turn (height (f 0)) (height q) (height (f (Fin.last 5)))
      (atC _ _ lo) (atC _ _ hi) outOfOrder (atA 0 (Fin.last 5) (by decide))
    have sub : points z ⊆ M := by
      intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact zs i
    have ambient := insert_subset cm sub
    have localGP : GP (insert c (points z)) := fun u hu v hv w hw => gp u (ambient hu) v (ambient hv) w (ambient hw)
    obtain ⟨card,poly⟩ := E107ChainForcing.cap_with_three_cup (k := 4) atC localGP f ord q lo hi cup cap
    refine ⟨_,insert_subset (zs q) ?_,card,poly⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact zs (f i)

#print axioms discordant_over_two

private theorem nonzero_gaps {a c o x y : Point} (hx : area a c x ≠ 0) (hy : area a c y ≠ 0) :
    (area a c x * area a c y) * ((chart a c o y).1 - (chart a c o x).1) = area a c o * area a x y ∧
    (area a c x * area a c y) * ((chart a c o y).2 - (chart a c o x).2) = area a c o * area c x y := by
  constructor <;> dsimp only [chart] <;> field_simp [hx,hy] <;> unfold area <;> ring

private theorem cross_in_chart {a c o u v : Point} (ho : 0 < area a c o)
    (hu : 0 < area a c u) (hv : area a c v < 0) :
    0 ≤ four a c u v ↔ (chart a c o u).1 ≤ (chart a c o v).1 ∧ (chart a c o v).2 ≤ (chart a c o u).2 := by
  obtain ⟨first,last⟩ := nonzero_gaps (o := o) hu.ne' hv.ne
  have below := mul_neg_of_pos_of_neg hu hv
  have increasing : area a u v < area c u v := by
    have eq : area c u v - area a u v = area a c u - area a c v := by unfold area; ring
    linarith
  have one : (chart a c o u).1 ≤ (chart a c o v).1 ↔ area a u v ≤ 0 := by
    constructor
    · intro h
      by_contra! pos
      exact (mul_nonpos_of_nonpos_of_nonneg below.le (sub_nonneg.mpr h)).not_gt (first ▸ mul_pos ho pos)
    · intro h
      by_contra! neg
      exact (mul_nonpos_of_nonneg_of_nonpos ho.le h).not_gt (first ▸ mul_pos_of_neg_of_neg below (sub_neg.mpr neg))
  have two : (chart a c o v).2 ≤ (chart a c o u).2 ↔ 0 ≤ area c u v := by
    constructor
    · intro h
      by_contra! neg
      exact (mul_nonneg_of_nonpos_of_nonpos below.le (sub_nonpos.mpr h)).not_gt (last ▸ mul_neg_of_pos_of_neg ho neg)
    · intro h
      by_contra! pos
      exact (mul_nonneg ho.le h).not_gt (last ▸ mul_neg_of_neg_of_pos below (sub_pos.mpr pos))
  rw [one,two,show four a c u v = (area a c u * area a c v) * (area a u v * area c u v) by unfold four; ring]
  constructor
  · intro good
    have opposite : area a u v * area c u v ≤ 0 := by
      by_contra! both
      exact good.not_gt (mul_neg_of_neg_of_pos below both)
    constructor
    · by_contra! pos
      exact opposite.not_gt (mul_pos pos (pos.trans increasing))
    · by_contra! neg
      exact opposite.not_gt (mul_pos_of_neg_of_neg (increasing.trans neg) neg)
  · rintro ⟨nonpos,nonneg⟩
    exact mul_nonneg_of_nonpos_of_nonpos below.le (mul_nonpos_of_nonpos_of_nonneg nonpos nonneg)

/-- For two angularly ordered chains on opposite sides, two endpoint
comparisons decide every cross-quadrilateral test. In an affine chart
normalizing ac to a horizontal segment, these comparisons bound the
intersections of all cross segments with the line ac. -/
theorem extremal_cross_tests {m n : ℕ} {a c : Point} {p : Fin (m+1) → Point} {z : Fin (n+1) → Point}
    (above : ∀ i, 0 < area a c (p i)) (below : ∀ j, area a c (z j) < 0)
    (pa : E107ChainForcing.Angular a p) (pc : E107ChainForcing.Angular c p)
    (za : E107ChainForcing.Angular a z) (zc : E107ChainForcing.Angular c z) :
    (∀ i j, 0 ≤ four a c (p i) (z j)) ↔
      (chart a c (p 0) (p (Fin.last m))).1 ≤ (chart a c (p 0) (z 0)).1 ∧
      (chart a c (p 0) (z (Fin.last n))).2 ≤ (chart a c (p 0) (p 0)).2 := by
  let f := chart a c (p 0)
  have monoP : StrictMono (fun i => (f (p i)).1) ∧ StrictMono (fun i => (f (p i)).2) :=
    ⟨fun i j ij => (ray_orders (above 0) (above i) (above j)).1.mpr (pa i j ij),
     fun i j ij => (ray_orders (above 0) (above i) (above j)).2.mpr (pc i j ij)⟩
  have monoZ : StrictMono (fun i => (f (z i)).1) ∧ StrictMono (fun i => (f (z i)).2) := by
    constructor
    all_goals
      intro i j ij
      obtain ⟨one,two⟩ := nonzero_gaps (o := p 0) (below i).ne (below j).ne
      have plus := mul_pos_of_neg_of_neg (below i) (below j)
      apply sub_pos.mp
      apply (mul_pos_iff_of_pos_left plus).mp
    · exact one.symm ▸ mul_pos (above 0) (za i j ij)
    · exact two.symm ▸ mul_pos (above 0) (zc i j ij)
  have cross (i j) := cross_in_chart (above 0) (above i) (below j)
  constructor
  · intro all
    exact ⟨((cross _ _).mp (all (Fin.last m) 0)).1,((cross _ _).mp (all 0 (Fin.last n))).2⟩
  · rintro ⟨one,two⟩ i j
    apply (cross i j).mpr
    exact ⟨(monoP.1.monotone (Fin.le_last i)).trans (one.trans (monoZ.1.monotone (Fin.zero_le j))),
      (monoZ.2.monotone (Fin.le_last j)).trans (two.trans (monoP.2.monotone (Fin.zero_le i)))⟩

#print axioms extremal_cross_tests

end E107CrossWallChains
