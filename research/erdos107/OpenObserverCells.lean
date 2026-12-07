import FiniteSecantExtension
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Order.Interval.Set.Infinite

/-! # Placing arbitrarily many observers in an open cell

New points can occupy any two specified nonempty open sets while
introducing no additional collinear triples. If one point of the fixed
configuration lies on exactly one of its secants, the enlarged drawing
still admits a sufficiently small vertical move crossing that secant alone. -/

namespace E107OpenObserverCells
open Finset Set
open E107MutationSaturation (Point orient)
open scoped Classical

private theorem fresh (s : Finset Point) {U : Set Point} (ou : IsOpen U) (nu : U.Nonempty) :
    ∃ q ∈ U, (∀ a ∈ s, q.1 ≠ a.1) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → orient a b q ≠ 0 := by
  obtain ⟨p, hp⟩ := nu
  obtain ⟨ε, ep, ball⟩ := Metric.isOpen_iff.mp ou p hp
  have interval (u : ℝ) : (Ioo (u-ε) (u+ε)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨x, hx, xfree⟩ := (interval p.1).exists_notMem_finset (s.image Prod.fst)
  let height (ab : Point × Point) := ab.1.2 +
    (ab.2.2-ab.1.2) * (x-ab.1.1) / (ab.2.1-ab.1.1)
  obtain ⟨y, hy, yfree⟩ := (interval p.2).exists_notMem_finset ((s ×ˢ s).image height)
  have inside (a b : ℝ) (bounds : b ∈ Ioo (a-ε) (a+ε)) : dist b a < ε :=
    (abs_lt.mpr ⟨by linarith [bounds.1], by linarith [bounds.2]⟩ : |b-a|<ε)
  have xne (a : Point) (ha : a∈s) : x ≠ a.1 :=
    fun e => xfree (e ▸ mem_image_of_mem Prod.fst ha)
  refine ⟨(x,y), ball (show max (dist x p.1) (dist y p.2) < ε from
    max_lt (inside _ _ hx) (inside _ _ hy)), xne, ?_⟩
  intro a ha b hb ne zero
  change (b.1-a.1)*(y-a.2)-(b.2-a.2)*(x-a.1)=0 at zero
  by_cases dx : b.1-a.1=0
  · have dy : b.2≠a.2 := fun e => ne (Prod.ext (sub_eq_zero.mp dx) e).symm
    rw [dx, zero_mul, zero_sub, neg_eq_zero] at zero
    exact (mul_ne_zero (sub_ne_zero.mpr dy) (sub_ne_zero.mpr (xne a ha))) zero
  · have e : height (a,b)=y := by
      dsimp [height]
      field_simp [dx]
      linarith [show (b.1-a.1)*(y-a.2)=y*(b.1-a.1)-a.2*(b.1-a.1) by ring]
    exact yfree (e ▸ mem_image_of_mem height (mem_product.mpr ⟨ha,hb⟩))

/-- Any collinear triple of distinct members of the enlarged set already
lay in the original set. The original set may include a wall triple. -/
def NoNewTriples (s t : Finset Point) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a≠b → a≠c → b≠c → orient a b c=0 →
    a∈s ∧ b∈s ∧ c∈s

def KeepsAbscissae (s t : Finset Point) : Prop :=
  Set.InjOn Prod.fst (↑s : Set Point) → Set.InjOn Prod.fst (↑t : Set Point)

private theorem add_fresh {s t : Finset Point} (old : NoNewTriples s t) {q : Point}
    (away : ∀ a∈t, ∀ b∈t, a≠b → orient a b q≠0) : NoNewTriples s (insert q t) := by
  intro a ha b hb c hc ab ac bc zero
  by_cases aq : a=q
  · subst a
    have hbt := mem_of_mem_insert_of_ne hb ab.symm
    have hct := mem_of_mem_insert_of_ne hc ac.symm
    have rot : orient b c q=orient q b c := by unfold orient; ring
    exact (away b hbt c hct bc (rot.trans zero)).elim
  by_cases bq : b=q
  · subst b
    have hat := mem_of_mem_insert_of_ne ha aq
    have hct := mem_of_mem_insert_of_ne hc bc.symm
    have rot : orient c a q=orient a q c := by unfold orient; ring
    exact (away c hct a hat ac.symm (rot.trans zero)).elim
  by_cases cq : c=q
  · subst c
    exact (away a (mem_of_mem_insert_of_ne ha aq) b (mem_of_mem_insert_of_ne hb bq) ab zero).elim
  exact old a (mem_of_mem_insert_of_ne ha aq) b (mem_of_mem_insert_of_ne hb bq)
    c (mem_of_mem_insert_of_ne hc cq) ab ac bc zero

theorem clone (s : Finset Point) {U : Set Point} (ou : IsOpen U) (nu : U.Nonempty)
    (n : ℕ) : ∃ t : Finset Point, t.card=n ∧ Disjoint s t ∧ (↑t : Set Point) ⊆ U ∧
      NoNewTriples s (s ∪ t) ∧ KeepsAbscissae s (s ∪ t) := by
  induction n with
  | zero => exact ⟨∅, rfl, Finset.disjoint_empty_right _, by simp, by
      rw [Finset.union_empty]
      intro a ha b hb c hc _ _ _ _
      exact ⟨ha,hb,hc⟩, by simp [KeepsAbscissae]⟩
  | succ n ih =>
    obtain ⟨t, count, apart, inside, old, oldX⟩ := ih
    obtain ⟨q, qu, uniqueX, away⟩ := fresh (s∪t) ou nu
    have nq : q ∉ s∪t := fun h => uniqueX q h rfl
    have qt : q∉t := fun h => nq (mem_union_right _ h)
    have qs : q∉s := fun h => nq (mem_union_left _ h)
    refine ⟨insert q t, (card_insert_of_notMem qt).trans (congrArg (·+1) count),
      (Finset.disjoint_insert_right.mpr ⟨qs,apart⟩), ?_, ?_, ?_⟩
    · intro a ha
      exact (mem_insert.mp ha).elim (fun h => h ▸ qu) (fun h=>inside h)
    · simpa only [Finset.union_insert] using add_fresh old away
    · intro original
      rw [Finset.union_insert, Finset.coe_insert, Set.injOn_insert (show q ∉ (↑(s∪t) : Set Point) from nq)]
      refine ⟨oldX original, ?_⟩
      rintro ⟨a,ha,eq⟩
      exact uniqueX a ha eq.symm

theorem two_cells (s : Finset Point) {U V : Set Point} (ou : IsOpen U) (nu : U.Nonempty)
    (ov : IsOpen V) (nv : V.Nonempty) (n k : ℕ) :
    ∃ t w : Finset Point, t.card=n ∧ w.card=k ∧ Disjoint s t ∧ Disjoint (s ∪ t) w ∧
      (↑t : Set Point) ⊆ U ∧ (↑w : Set Point) ⊆ V ∧ NoNewTriples s (s ∪ t ∪ w) ∧
      KeepsAbscissae s (s ∪ t ∪ w) := by
  obtain ⟨t,ct,dt,it,ht,xt⟩ := clone s ou nu n
  obtain ⟨w,cw,dw,iw,hw,xw⟩ := clone (s∪t) ov nv k
  refine ⟨t,w,ct,cw,dt,dw,it,iw,?_, xw ∘ xt⟩
  intro a ha b hb c hc ab ac bc zero
  obtain ⟨ha,hb,hc⟩ := hw a ha b hb c hc ab ac bc zero
  exact ht a ha b hb c hc ab ac bc zero

/-- A sample point off finitely many specified lines has an open observer
cell on which every specified orientation sign agrees with the sample. -/
theorem sign_neighborhood (lines : Finset (Point × Point)) (p : Point)
    (off : ∀ ab∈lines, orient ab.1 ab.2 p≠0) :
    ∃ U : Set Point, IsOpen U ∧ p∈U ∧ ∀ z∈U, ∀ ab∈lines,
      0<orient ab.1 ab.2 p * orient ab.1 ab.2 z := by
  let side (ab : Point × Point) := {z : Point | 0<orient ab.1 ab.2 p * orient ab.1 ab.2 z}
  refine ⟨⋂ ab∈lines, side ab, isOpen_biInter_finset ?_, ?_, ?_⟩
  · intro ab _; apply isOpen_lt continuous_const; unfold orient; fun_prop
  · exact Set.mem_iInter.mpr fun ab => Set.mem_iInter.mpr fun h => mul_self_pos.mpr (off ab h)
  · intro z hz ab h; exact Set.mem_iInter.mp (Set.mem_iInter.mp hz ab) h

def shift (m : Point) (d : ℝ) : Point := (m.1, m.2+d)

open Filter Topology in
private theorem nearby (s : Finset Point) (m : Point) : ∃ d : ℝ, 0<d ∧
    ∀ a∈s, ∀ b∈s, orient a b m≠0 →
      0 < orient a b (shift m (-d)) * orient a b (shift m d) := by
  let lines := (s ×ˢ s).filter fun ab => orient ab.1 ab.2 m≠0
  have safe : ∀ᶠ d : ℝ in 𝓝 0, ∀ ab∈lines,
      0<orient ab.1 ab.2 (shift m (-d))*orient ab.1 ab.2 (shift m d) := by
    apply (eventually_all_finset lines).mpr
    intro ab mem
    have continuous : Continuous (fun d : ℝ =>
        orient ab.1 ab.2 (shift m (-d))*orient ab.1 ab.2 (shift m d)) := by
      unfold orient shift
      fun_prop
    apply continuousAt_const.eventually_lt continuous.continuousAt
    simpa [shift] using (mul_self_pos.mpr (mem_filter.mp mem).2)
  obtain ⟨ε,ep,all⟩ := Metric.eventually_nhds_iff.mp safe
  have half : 0<ε/2 := by linarith
  refine ⟨ε/2,half,fun a ha b hb nz => all
    (show dist (ε/2) 0 < ε by rw [Real.dist_eq,sub_zero,abs_of_pos half]; linarith)
    (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,nz⟩)⟩

/-- At a wall configuration, suppose only the anchor pair A,C is collinear
with the mover. Enlarging by independent choices in open cells preserves
a single legal vertical flip. The two endpoint signs are strict in every case. -/
theorem legal_flip {s t : Finset Point} {m A C : Point} (mt : m∈t) (newPts : NoNewTriples s t)
    (on_line : orient A C m=0) (transverse : A.1≠C.1)
    (only : ∀ a∈s, ∀ b∈s, a≠m → b≠m → a≠b → orient a b m=0 →
      (a=A ∧ b=C) ∨ (a=C ∧ b=A)) :
    ∃ d : ℝ, 0<d ∧ ∀ a∈t, ∀ b∈t, a≠m → b≠m → a≠b →
      let value := orient a b (shift m (-d)) * orient a b (shift m d)
      if (a=A ∧ b=C) ∨ (a=C ∧ b=A) then value<0 else 0<value := by
  obtain ⟨d,dp,safe⟩ := nearby t m
  have flipped (u v : Point) (on : orient u v m=0) (dx : u.1≠v.1) :
      orient u v (shift m (-d))*orient u v (shift m d)<0 := by
    have id : orient u v (shift m (-d))*orient u v (shift m d) =
        (orient u v m)^2-((v.1-u.1)*d)^2 := by unfold orient shift; ring
    rw [id,on,zero_pow (by decide),zero_sub,neg_lt_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr dx.symm) dp.ne')
  refine ⟨d,dp,?_⟩
  intro a ha b hb am bm ab
  dsimp only
  split
  · rename_i pair
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact flipped _ _ on_line transverse
    · exact flipped _ _ ((by unfold orient; ring : orient a b m = -orient b a m).trans
        (neg_eq_zero.mpr on_line)) transverse.symm
  · rename_i pair
    apply safe a ha b hb
    intro zero
    obtain ⟨oa,ob,_⟩ := newPts a ha b hb m mt ab am bm zero
    exact pair (only a oa b ob am bm ab zero)

/-- The stationary points remain in general position if the original
stationary points were. Together with the strict endpoint products this
covers all triples in both drawings. -/
theorem fixed_ordinary {s t : Finset Point} {m : Point} (newPts : NoNewTriples s t)
    (regular : ∀ a∈s, ∀ b∈s, ∀ c∈s, a≠m → b≠m → c≠m →
      a≠b → a≠c → b≠c → orient a b c≠0) :
    ∀ a∈t, ∀ b∈t, ∀ c∈t, a≠m → b≠m → c≠m → a≠b → a≠c → b≠c → orient a b c≠0 := by
  intro a ha b hb c hc am bm cm ab ac bc zero
  obtain ⟨oa,ob,oc⟩ := newPts a ha b hb c hc ab ac bc zero
  exact regular a oa b ob c oc am bm cm ab ac bc zero

#print axioms clone
#print axioms two_cells
#print axioms sign_neighborhood
#print axioms legal_flip
#print axioms fixed_ordinary
end E107OpenObserverCells
