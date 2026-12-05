import MonotonePath

/- The chord and vertical interpolation arguments are from the checked-in
   proof of Erdos107.variants.ersz_bounds, in its ErdosSzekeresLower namespace. -/
namespace E107MonotoneLift.Chords

abbrev Point := ℝ × ℝ

def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

lemma chord {K : Set Point} (hK : Convex ℝ K) {a b c : Point} (ha : a ∈ K) (hc : c ∈ K)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    ∃ p ∈ K, p.1 = b.1 ∧ orient a b c = (c.1 - a.1) * (p.2 - b.2) := by
  have hden : 0 < c.1 - a.1 := by linarith
  let t := (b.1 - a.1) / (c.1 - a.1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hab.le) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have he : t * (c.1 - a.1) = b.1 - a.1 := div_mul_cancel₀ _ hden.ne'
  let p := (1 - t) • a + t • c
  refine ⟨p, hK ha hc (sub_nonneg.2 ht1) ht0 (by ring), ?_, ?_⟩
  · change (1 - t) * a.1 + t * c.1 = b.1
    linarith only [he]
  · change orient a b c = (c.1 - a.1) * ((1 - t) * a.2 + t * c.2 - b.2)
    unfold orient
    linear_combination -(c.2 - a.2) * he

lemma between_vertical {K : Set Point} (hK : Convex ℝ K) {p b q : Point}
    (hp : p ∈ K) (hq : q ∈ K) (hpx : p.1 = b.1) (hqx : q.1 = b.1)
    (hpy : p.2 < b.2) (hqy : b.2 < q.2) : b ∈ K := by
  have hden : 0 < q.2 - p.2 := by linarith
  let t := (b.2 - p.2) / (q.2 - p.2)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hpy.le) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have he : t * (q.2 - p.2) = b.2 - p.2 := div_mul_cancel₀ _ hden.ne'
  have hm : (1 - t) • p + t • q ∈ K := hK hp hq (sub_nonneg.2 ht1) ht0 (by ring)
  have heq : (1 - t) • p + t • q = b := by
    apply Prod.ext
    · change (1 - t) * p.1 + t * q.1 = b.1
      rw [hpx, hqx]
      ring
    · change (1 - t) * p.2 + t * q.2 = b.2
      linarith only [he]
  exact heq ▸ hm

end E107MonotoneLift.Chords

namespace E107MonotoneLift
open Finset
noncomputable section

abbrev Plane := ℝ × ℝ
def point {n} (x y : Fin n → ℝ) (i : Fin n) : Plane := (x i,y i)
def oriented {n} (x y : Fin n → ℝ) (i j k : Fin n) := Chords.orient (point x y i) (point x y j) (point x y k)
def trip {n} {i j k : Fin n} (ij : i<j) (jk : j<k) : Triple n :=
  ⟨{i,j,k},by simp [ij.ne,jk.ne,(ij.trans jk).ne]⟩

theorem trip_labels {n} {i j k : Fin n} (ij : i<j) (jk : j<k) :
    lab (trip ij jk) 0=i ∧ lab (trip ij jk) 1=j ∧ lab (trip ij jk) 2=k := by
  let v : Fin 3 → Fin n := ![i,j,k]
  have mono : StrictMono v := Fin.strictMono_iff_lt_succ.mpr (by
    intro z
    fin_cases z <;> first | exact ij | exact jk)
  have same := orderEmbOfFin_unique (trip ij jk).property (f:=v) (by
    intro z
    fin_cases z <;> simp [trip,v]) mono
  exact ⟨(congrFun same 0).symm,(congrFun same 1).symm,(congrFun same 2).symm⟩

theorem det_trip {n} (x y : Fin n → ℝ) {i j k : Fin n} (ij : i<j) (jk : j<k) :
    det x y (trip ij jk) = oriented x y i j k := by
  obtain ⟨a,b,c⟩ := trip_labels ij jk
  simp only [det,a,b,c,oriented,Chords.orient,point]
  ring

theorem label_mem {n} (q : Triple n) (i : Fin 3) : lab q i ∈ q.val :=
  q.val.orderEmbOfFin_mem q.property i

/-- All chords in the subset spanning i lie above it. -/
def Lower {n} (w : Word n) (T : Finset (Fin n)) (i : Fin n) :=
  ∀q : Triple n, q.val⊆T → lab q 1=i → w q
/-- All chords in the subset spanning i lie below it. -/
def Upper {n} (w : Word n) (T : Finset (Fin n)) (i : Fin n) :=
  ∀q : Triple n, q.val⊆T → lab q 1=i → ¬w q
def Polygon {n} (w : Word n) (T : Finset (Fin n)) := ∀i∈T, Lower w T i ∨ Upper w T i
def HasPolygon {n} (w : Word n) (k : ℕ) := ∃T : Finset (Fin n), T.card=k ∧ Polygon w T
def Independent {n} (x y : Fin n → ℝ) (T : Finset (Fin n)) :=
  ConvexIndependent ℝ ((↑) : ↥(T.image (point x y) : Set Plane) → Plane)

private def xx : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
private def yy : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
private def slope {n} (x y : Fin n→ℝ) (F : Plane →ₗ[ℝ] ℝ) (i j : Fin n) :=
  (F (point x y j)-F (point x y i))/(x j-x i)

/-- Separate a lower or upper vertex by choosing a strict slope between
every incident left chord and every incident right chord. -/
private theorem expose {n} (x y : Fin n→ℝ) (hx : StrictMono x) (T : Finset (Fin n))
    (i : Fin n) (F : Plane →ₗ[ℝ] ℝ)
    (split : ∀a∈T, ∀b∈T, a < i → i < b → slope x y F a i < slope x y F i b) :
    ∃L : Plane →ₗ[ℝ] ℝ, ∀q∈T, q≠i → L (point x y i)<L (point x y q) := by
  classical
  let A := T.filter (fun a=>a < i)
  let B := T.filter (fun b=>i < b)
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨a,am,top⟩ := A.exists_max_image (fun a=>slope x y F a i) ha
      obtain ⟨b,bm,bot⟩ := B.exists_min_image (slope x y F i) hb
      obtain ⟨at',ai⟩ := mem_filter.mp am
      obtain ⟨bt,ib⟩ := mem_filter.mp bm
      obtain ⟨m,lo,hi⟩ := exists_between (split a at' b bt ai ib)
      refine ⟨F - m • xx,?_⟩
      intro q qm ne
      change F (point x y i)-m*x i < F (point x y q)-m*x q
      rcases lt_or_gt_of_ne ne with qi|iq
      · have bound := (top q (mem_filter.mpr ⟨qm,qi⟩)).trans_lt lo
        have relation := (div_lt_iff₀ (sub_pos.mpr (hx qi))).mp bound
        linarith
      · have bound := hi.trans_le (bot q (mem_filter.mpr ⟨qm,iq⟩))
        have relation := (lt_div_iff₀ (sub_pos.mpr (hx iq))).mp bound
        linarith
    · refine ⟨-xx,?_⟩
      intro q qm ne
      rcases lt_or_gt_of_ne ne with qi|iq
      · exact neg_lt_neg (hx qi)
      · exact (hb ⟨q,mem_filter.mpr ⟨qm,iq⟩⟩).elim
  · refine ⟨xx,?_⟩
    intro q qm ne
    rcases lt_or_gt_of_ne ne with qi|iq
    · exact (ha ⟨q,mem_filter.mpr ⟨qm,qi⟩⟩).elim
    · exact hx iq

theorem trip_in {n} {i j k : Fin n} (ij : i<j) (jk : j<k) {S : Finset (Fin n)}
    (a : i∈S) (b : j∈S) (c : k∈S) : (trip ij jk).val⊆S :=
  insert_subset a (insert_subset b (singleton_subset_iff.mpr c))

/-- Chord orientations with middle label i determine whether i is individually
extreme in any induced subconfiguration of a fixed-abscissa realization. -/
theorem extreme_iff {n} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q, det x y q≠0)
    (T : Finset (Fin n)) {i : Fin n} (im : i∈T) :
    (point x y i ∉ convexHull ℝ ((T.image (point x y) : Set Plane) \ {point x y i})) ↔
      Lower (word x y) T i ∨ Upper (word x y) T i := by
  classical
  let p := point x y
  constructor
  · intro extreme
    by_contra none
    rw [not_or] at none
    obtain ⟨t,ts,tm,neg⟩ : ∃t : Triple n, t.val⊆T ∧ lab t 1=i ∧ ¬word x y t := by
      simpa only [Lower,not_forall,Classical.not_imp,exists_prop] using none.1
    obtain ⟨s,ss,sm,pos⟩ : ∃s : Triple n, s.val⊆T ∧ lab s 1=i ∧ word x y s := by
      simpa only [Upper,not_forall,Classical.not_imp,not_not,exists_prop] using none.2
    let K := convexHull ℝ ((T.image p : Set Plane) \ {p i})
    have Kconv := convex_convexHull ℝ ((T.image p : Set Plane) \ {p i})
    have mem (q : Fin n) (qt:q∈T) (ne:q≠i) : p q∈K :=
      subset_convexHull _ _ ⟨mem_image_of_mem p qt,fun eq=>ne (hx.injective (congrArg Prod.fst eq))⟩
    have chords (q : Triple n) (sub : q.val⊆T) (mid : lab q 1=i) :
        ∃z∈K, z.1 = (p i).1 ∧ det x y q = (x (lab q 2)-x (lab q 0))*(z.2-(p i).2) := by
      obtain ⟨left,right⟩ := ordered q
      have li : lab q 0 < i := mid ▸ left
      have ir : i < lab q 2 := mid ▸ right
      have ch := Chords.chord Kconv (mem _ (sub (label_mem q 0)) li.ne)
        (mem _ (sub (label_mem q 2)) ir.ne') (show (p (lab q 0)).1 < (p i).1 from hx li)
        (show (p i).1 < (p (lab q 2)).1 from hx ir)
      have area : det x y q=Chords.orient (p (lab q 0)) (p (lab q 1)) (p (lab q 2)) := by
        unfold det Chords.orient p point
        ring
      rw [area,mid]
      exact ch
    obtain ⟨u,um,ux,ue⟩ := chords t ts tm
    obtain ⟨v,vm,vx,ve⟩ := chords s ss sm
    have minus : det x y t < 0 := lt_of_le_of_ne (not_lt.mp neg) (gp t)
    have down : u.2<(p i).2 := sub_neg.mp (neg_of_mul_neg_right (ue ▸ minus)
      (sub_nonneg.mpr (hx ((ordered t).1.trans (ordered t).2)).le))
    change 0 < det x y s at pos
    have up : (p i).2<v.2 := sub_pos.mp (pos_of_mul_pos_right (ve ▸ pos)
      (sub_nonneg.mpr (hx ((ordered s).1.trans (ordered s).2)).le))
    exact extreme (Chords.between_vertical Kconv um vm ux vx down up)
  · intro side
    have support : ∃L : Plane →ₗ[ℝ] ℝ, ∀q∈T, q≠i → L (p i)<L (p q) := by
      rcases side with lower|upper
      · apply expose x y hx T i yy
        intro a am b bm ai ib
        have h := lower (trip ai ib) (trip_in ai ib am im bm) (trip_labels ai ib).2.1
        change 0<det x y (trip ai ib) at h
        rw [det_trip] at h
        apply (div_lt_div_iff₀ (sub_pos.mpr (hx ai)) (sub_pos.mpr (hx ib))).mpr
        change (y i-y a)*(x b-x i) < (y b-y i)*(x i-x a)
        unfold oriented Chords.orient point at h
        linarith
      · apply expose x y hx T i (-yy)
        intro a am b bm ai ib
        have h := upper (trip ai ib) (trip_in ai ib am im bm) (trip_labels ai ib).2.1
        have hn := lt_of_le_of_ne (not_lt.mp h) (gp (trip ai ib))
        rw [det_trip] at hn
        apply (div_lt_div_iff₀ (sub_pos.mpr (hx ai)) (sub_pos.mpr (hx ib))).mpr
        change (-y i- -y a)*(x b-x i) < (-y b- -y i)*(x i-x a)
        unfold oriented Chords.orient point at hn
        linarith
    obtain ⟨L,support⟩ := support
    have inside : (T.image p : Set Plane) \ {p i} ⊆ {q | L (p i)<L q} := by
      rintro q ⟨mem,out⟩
      obtain ⟨j,jm,rfl⟩:=mem_image.mp mem
      exact support j jm (fun eq=>out (congrArg p eq))
    intro inHull
    exact (lt_irrefl (L (p i))) (convexHull_min inside (convex_halfSpace_gt L.isLinear (L (p i))) inHull)

theorem polygon_iff {n} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q, det x y q≠0)
    (T : Finset (Fin n)) : Polygon (word x y) T ↔ Independent x y T := by
  classical
  rw [Independent,convexIndependent_set_iff_notMem_convexHull_sdiff]
  constructor
  · intro poly p pm
    obtain ⟨i,im,rfl⟩ := mem_image.mp pm
    exact (extreme_iff x y hx gp T im).mpr (poly i im)
  · intro all i im
    exact (extreme_iff x y hx gp T im).mp (all _ (mem_image_of_mem _ im))

#print axioms extreme_iff
#print axioms polygon_iff
end
end E107MonotoneLift
