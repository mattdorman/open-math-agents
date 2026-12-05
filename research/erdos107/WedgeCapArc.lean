import CommonSixObservers
import OpposedTriples
import QuartetNecessity

/-! # How many cap vertices can accompany an opposite-side observer?

The vertices incident to a consecutive run of visible cap edges form a
clockwise chain in increasing ray order from the observer. Any three of
them make a negative quartet with that observer. The opposite boundary
chain attains the resulting bound. -/
namespace E107WedgeCapArc
open Finset
open E107MutationSaturation (Point orient)
open E107StationaryChains (Negative)
open E107OpposedTriples (Positive sees)
open E107CommonSixCap (visible)
open scoped Classical
noncomputable section

private theorem cycle (a b c : Point) : orient a b c = orient b c a := by unfold orient;ring
private theorem swap (a b c : Point) : orient a b c = -orient b a c := by unfold orient;ring

def cyclic {n : ℕ} (i j k : Fin n) :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

private theorem cyclic_negative {q : Fin 6→Point} (neg : Negative q) {i j k}
    (cy : cyclic i j k) : orient (q i) (q j) (q k)<0 := by
  rcases cy with ⟨ij,jk⟩|⟨jk,ki⟩|⟨ki,ij⟩
  · exact neg _ _ _ ij jk
  · exact (cycle ..).trans_lt (neg _ _ _ jk ki)
  · exact (cycle (q k) (q i) (q j)).symm.trans_lt (neg _ _ _ ki ij)

def startAt (e i : Fin 6) := e+i

private instance {n} (i j k : Fin n) : Decidable (cyclic i j k) := by unfold cyclic;infer_instance
private theorem rotate_order : ∀e i j k : Fin 6, i<j → j<k →
    cyclic (startAt e i) (startAt e j) (startAt e k) := by decide +kernel

theorem rotate_cap {q : Fin 6→Point} (cap : Negative q) (e : Fin 6) : Negative (q ∘ startAt e) :=
  fun i j k ij jk => cyclic_negative cap (rotate_order e i j k ij jk)

private def axis (a c z : Point) : Point := (z.1+(c.1-a.1),z.2+(c.2-a.2))

private theorem above_axis {a c z p : Point} (below : orient a c z < 0) (above : 0 < orient a c p) :
    0 < orient z (axis a c z) p := by
  have id : orient z (axis a c z) p = orient a c p-orient a c z := by unfold orient axis;ring
  exact id.trans_gt (sub_pos.mpr (below.trans above))

private def key (z h o p : Point) := orient z o p / orient z h p

private theorem key_lt {z h o p q : Point} (ho : 0<orient z h o) (hp : 0<orient z h p)
    (hq : 0<orient z h q) : key z h o p < key z h o q ↔ 0<orient z p q := by
  rw [key,key,div_lt_div_iff₀ hp hq]
  have formula : orient z o q*orient z h p - orient z o p*orient z h q = orient z h o*orient z p q := by
    unfold orient;ring
  rw [←sub_pos,formula,mul_pos_iff_of_pos_left ho]

/-- With the chain strictly above the observer in one fixed direction,
consecutive ray comparisons imply every ray comparison. -/
theorem chain_views {n} {a c z : Point} (p : Fin (n+1)→Point) (below : orient a c z<0)
    (above : ∀i, 0<orient a c (p i))
    (edges : ∀i:Fin n,0<orient z (p i.castSucc) (p i.succ)) : sees z p := by
  let h:=axis a c z
  let rank:=key z h (p 0) ∘ p
  have pos i : 0<orient z h (p i) := above_axis below (above i)
  have cmp (i j) : rank i < rank j ↔ 0<orient z (p i) (p j) := key_lt (pos 0) (pos i) (pos j)
  have monotone : StrictMono rank := Fin.strictMono_iff_lt_succ.mpr (fun i => (cmp _ _).mpr (edges i))
  exact fun i j ij => (cmp i j).mp (monotone ij)

/-- No convex set containing the observer contains three vertices of a
clockwise chain it sees in increasing ray order. -/
theorem at_most_two {n} {z : Point} {p : Fin n→Point} (cap : Negative p) (rays : sees z p)
    {H : Finset Point} (hz : z∈H) (ind : ConvexIndependent ℝ ((↑) : ↥(H:Set Point) → Point)) :
    (univ.filter (fun i => p i ∈ H)).card ≤ 2 := by
  classical
  by_contra! more
  let S := univ.filter (fun i => p i ∈ H)
  let f := S.orderEmbOfCardLe (show 3≤S.card from more)
  have mem (i : Fin 3) : p (f i) ∈ H := (mem_filter.mp (S.orderEmbOfCardLe_mem _ i)).2
  have a := f.strictMono (by decide : (0:Fin 3)<1)
  have b := f.strictMono (by decide : (1:Fin 3)<2)
  have pos := mul_pos (mul_pos (rays _ _ a) (rays _ _ (a.trans b))) (rays _ _ b)
  have check := E107QuartetNecessity.nonnegative ind hz (mem 0) (mem 1) (mem 2)
  exact check.not_gt (mul_neg_of_pos_of_neg pos (cap _ _ _ a b))

private theorem distinct_images {n m} {f : Fin n → Fin m} (inj : Function.Injective f) (P : Fin m→Prop) :
    ∃S ⊆ (univ.filter P), S.card=(univ.filter (fun i=>P (f i))).card ∧
      (univ.filter P \ S).card ≤ m-n := by
  classical
  let range := univ.image f
  let S := range.filter P
  have eq : S=(univ.filter (fun i=>P (f i))).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨mem,ok⟩:=mem_filter.mp hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp mem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,ok⟩)
    · intro hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(mem_filter.mp hi).2⟩
  have sub : S⊆univ.filter P := by intro x hx;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  refine ⟨S,sub,eq ▸ card_image_of_injective _ inj,?_⟩
  have ds : (univ.filter P \ S) ⊆ rangeᶜ := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_compl.mpr (fun h => b (mem_filter.mpr ⟨h,(mem_filter.mp a).2⟩))
  apply (card_le_card ds).trans
  rw [card_compl,show range.card=n by simp [range,card_image_of_injective _ inj]]
  simp

def arcIndex {n : ℕ} (e : Fin 6) (within : n ≤ 6) (i : Fin n) : Fin 6 :=
  startAt e (Fin.castLE within i)

/-- A run of v consecutive visible edges permits at most 7-v of the six
cap labels in any convex set containing the observer. Other vertices of
the convex set can be anywhere. -/
theorem visible_run_bound {a c z : Point} {q : Fin 6→Point} (cap : Negative q)
    (below : orient a c z < 0) (above : ∀i,0 < orient a c (q i))
    (e : Fin 6) {v : ℕ} (short : v < 6)
    (edges : ∀ i : Fin v, 0 < orient (q (arcIndex e (by omega) i.castSucc)) (q (arcIndex e (by omega) i.succ)) z)
    {H : Finset Point} (hz : z∈H) (ind : ConvexIndependent ℝ ((↑) : ↥(H:Set Point) → Point)) :
    (univ.filter (fun i => q i∈H)).card ≤ 7-v := by
  classical
  let cast : Fin (v+1) → Fin 6 := Fin.castLE (by omega)
  let f := startAt e ∘ cast
  have incl : StrictMono cast := fun _ _ lt=>lt
  have ng : Negative (q ∘ f) := fun i j k ij jk => rotate_cap cap e _ _ _ (incl ij) (incl jk)
  have ray := chain_views (q ∘ f) below (fun i=>above _) (by
    intro i
    exact (cycle z _ _).trans_gt (edges i))
  have small := at_most_two ng ray hz ind
  have inf : Function.Injective f := fun _ _ eq => incl.injective (add_left_cancel eq)
  obtain ⟨S,sub,sz,rest⟩ := distinct_images inf (fun i=>q i∈H)
  rw [card_sdiff_of_subset sub] at rest
  change (univ.filter fun i => q (f i)∈H).card ≤ 2 at small
  have sc : S.card ≤ 2 := by
    rw [sz]
    convert small using 1; congr 1; ext i; simp
  have r : (univ.filter (fun i => q i ∈ H)).card - S.card ≤ 6-(v+1) := by
    convert rest using 2; congr 1; ext i; simp
  omega


private def precedes {n} (enough : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1,by split <;> omega⟩
private def follows {n} (enough : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val+1<n then i.val+1 else 0,by split <;> omega⟩

/-- A positive cyclic ordering exposes each vertex across the diagonal
through its two neighbors. -/
theorem convex_positive {n} (enough : 3 ≤ n) {p : Fin n→Point} (chain : Positive p) :
    ConvexIndependent ℝ p := by
  have positive {i j k} (h : cyclic i j k) : 0<orient (p i) (p j) (p k) := by
    rcases h with ⟨ij,jk⟩|⟨jk,ki⟩|⟨ki,ij⟩
    · exact chain _ _ _ ij jk
    · exact (cycle ..).trans_gt (chain _ _ _ jk ki)
    · exact (cycle (p k) (p i) (p j)).symm.trans_gt (chain _ _ _ ki ij)
  intro S i inside
  by_contra outside
  let l:=precedes enough i
  let r:=follows enough i
  have pat : cyclic l i r ∧ ∀j, j≠i → j=l ∨ j=r ∨ cyclic l r j := by
    constructor
    · by_cases a : i.val=0 <;> by_cases b : i.val+1<n <;>
        simp only [cyclic,l,r,precedes,follows,a,b,if_true,if_false,Fin.lt_def] <;> first | omega | (split <;> omega)
    · intro j different
      have diff : j.val≠i.val := fun eq=>different (Fin.ext eq)
      by_cases a : i.val=0 <;> by_cases b : i.val+1<n <;>
        simp only [cyclic,l,r,precedes,follows,a,b,if_true,if_false,Fin.lt_def,Fin.ext_iff] <;> first | omega | (split <;> omega)
  have neg : orient (p l) (p r) (p i)<0 := by
    have eq : orient (p l) (p r) (p i) = -orient (p l) (p i) (p r) := by unfold orient;ring
    exact eq.trans_lt (neg_lt_zero.mpr (positive pat.1))
  let H : Set Point := {z | 0 ≤ orient (p l) (p r) z}
  have closed : Convex ℝ H := by
    intro u hu w hw s t hs ht sum
    change 0 ≤ orient (p l) (p r) (s • u + t • w)
    have affine : orient (p l) (p r) (s • u + t • w) =
      s * orient (p l) (p r) u + t * orient (p l) (p r) w := by
      change ((p r).1-(p l).1)*(s*u.2+t*w.2-(p l).2)-((p r).2-(p l).2)*(s*u.1+t*w.1-(p l).1)=_
      unfold orient;rw [show t=1-s by linarith];ring
    exact affine ▸ add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hw)
  have subset : p '' S ⊆ H := by
    rintro _ ⟨j,hj,rfl⟩
    change 0 ≤ orient (p l) (p r) (p j)
    rcases pat.2 j (fun eq=>outside (eq ▸ hj)) with h|h|h
    · simp [h,orient]
    · simp [h,orient,mul_comm]
    · exact (positive h).le
  exact neg.not_ge (convexHull_min subset closed inside)

def backIndex (e v : Fin 6) (i : Fin (6-v.val+1)) : Fin 6 := e-Fin.ofNat 6 i.val

private theorem back_table : ∀ e v : Fin 6, 0<v →
    (∀ i j k : Fin (6-v.val+1), i<j → j<k →
      cyclic (backIndex e v k) (backIndex e v j) (backIndex e v i)) ∧
    (∀ i : Fin (6-v.val), ∃ t : Fin 6, v ≤ t ∧
      e+t=backIndex e v i.succ ∧ e+t+1=backIndex e v i.castSucc) := by decide +kernel

/-- The retained far boundary is a positive chain in the ray order of the observer. -/
theorem far_turns {a c z : Point} {q : Fin 6→Point} (cap : Negative q)
    (below : orient a c z < 0) (above : ∀i,0 < orient a c (q i))
    (e v : Fin 6) (nonempty : 0<v)
    (dark : ∀ t : Fin 6, v ≤ t → orient (q (e+t)) (q (e+t+1)) z < 0) :
    Positive (q ∘ backIndex e v) ∧ sees z (q ∘ backIndex e v) := by
  let w:=q ∘ backIndex e v
  have turns : Positive w := by
    intro i j k ij jk
    have neg := cyclic_negative cap ((back_table e v nonempty).1 i j k ij jk)
    have eq : orient (w i) (w j) (w k) = -orient (w k) (w j) (w i) := by unfold orient;ring
    exact eq.trans_gt (neg_pos.mpr neg)
  have view : sees z w := chain_views w below (fun i=>above _) (by
    intro i
    obtain ⟨t,vt,lo,hi⟩:=(back_table e v nonempty).2 i
    have neg:=dark t vt
    rw [hi,lo] at neg
    have eq : orient z (w i.castSucc) (w i.succ) = -orient (w i.succ) (w i.castSucc) z := by unfold orient;ring
    exact eq.trans_gt (neg_pos.mpr neg))
  exact ⟨turns,view⟩

/-- The far boundary from tangent to tangent has 7-v cap vertices.
All of them together with the observer are in convex position. -/
theorem far_chain {a c z : Point} {q : Fin 6→Point} (cap : Negative q)
    (below : orient a c z < 0) (above : ∀i,0 < orient a c (q i))
    (e v : Fin 6) (nonempty : 0<v)
    (dark : ∀ t : Fin 6, v ≤ t → orient (q (e+t)) (q (e+t+1)) z < 0) :
    ConvexIndependent ℝ (Fin.cons z (q ∘ backIndex e v)) := by
  obtain ⟨turns,view⟩:=far_turns cap below above e v nonempty dark
  apply convex_positive (show 3 ≤ (6-v.val+1)+1 by omega)
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
      exact view _ _ jk | exact turns _ _ _ ij jk

def Run (f : Fin 6→Bool) (e v : Fin 6) : Prop :=
  ∀ t : Fin 6, f (e+t)=decide (t<v)
private instance (f e v) : Decidable (Run f e v) := by unfold Run;infer_instance

private theorem one_run : ∀ f : Fin 6→Bool, (∃i,f i=true) → (∃i,f i=false) →
    (∀i j, f (i-1)=false → f i=true → f (j-1)=false → f j=true → i=j) →
    ∃ e v : Fin 6, 0<v ∧ Run f e v := by decide +kernel

/-- The visible edges form one nonempty proper cyclic run. -/
theorem visibility_run {a c z : Point} {q : Fin 6→Point} (cap : Negative q)
    (below : orient a c z < 0) (above : ∀i,0 < orient a c (q i))
    (regular : ∀i,orient (q i) (q (i+1)) z≠0) :
    ∃e v : Fin 6, 0<v ∧ Run (visible q z) e v := by
  let h:=axis a c z
  let score:=key z h (q 0) ∘ q
  have pos i : 0<orient z h (q i) := above_axis below (above i)
  have cmp (i j) : score i < score j ↔ 0<orient z (q i) (q j) := key_lt (pos 0) (pos i) (pos j)
  have yes (i) : (visible q z i=true) ↔ score i < score (i+1) := by
    unfold visible
    rw [decide_eq_true_eq,←cycle z,cmp]
  apply one_run
  · obtain ⟨i,_,low⟩ := (univ:Finset (Fin 6)).exists_min_image score univ_nonempty
    refine ⟨i,(yes i).mpr (lt_of_le_of_ne (low _ (mem_univ _)) ?_)⟩
    intro eq
    have nonpos : orient z (q i) (q (i+1)) ≤ 0 := le_of_not_gt (fun h=>eq.not_lt ((cmp _ _).mpr h))
    have nonneg : 0 ≤ orient z (q i) (q (i+1)) := by
      by_contra! neg
      have opp : 0<orient z (q (i+1)) (q i) := (show orient z (q (i+1)) (q i)= -orient z (q i) (q (i+1)) by unfold orient;ring).trans_gt (neg_pos.mpr neg)
      exact eq.not_gt ((cmp _ _).mpr opp)
    exact regular i ((cycle z _ _).symm.trans (le_antisymm nonpos nonneg))
  · obtain ⟨i,_,high⟩ := (univ:Finset (Fin 6)).exists_max_image score univ_nonempty
    exact ⟨i,Bool.eq_false_iff.mpr fun hi => (high _ (mem_univ _)).not_gt ((yes i).mp hi)⟩
  · intro i j li hi lj hj
    by_contra ne
    have a := E107CommonSixCap.min_ray cap i regular li hi j (Ne.symm ne)
    have b := E107CommonSixCap.min_ray cap j regular lj hj i ne
    have eq : orient z (q i) (q j)= -orient z (q j) (q i) := by unfold orient;ring
    exact a.not_gt (eq.trans_lt (neg_lt_zero.mpr b))

private theorem run_count : ∀ f : Fin 6 → Bool, ∀ e v : Fin 6, Run f e v →
    (univ.filter fun i=>f i=true).card=v.val ∧
    ∀ i : Fin v.val, f (arcIndex e (by omega) i.castSucc)=true ∧
      arcIndex e (by omega) i.succ=arcIndex e (by omega) i.castSucc+1 := by decide +kernel

/-- If an exterior observer sees v of the six cap edges, a convex set
through it can retain at most 7-v cap vertices. The far boundary in the
second conclusion has that many vertices and attains the bound. -/
theorem capacity {a c z : Point} {q : Fin 6→Point} (cap : Negative q)
    (below : orient a c z < 0) (above : ∀i,0 < orient a c (q i))
    (regular : ∀i,orient (q i) (q (i+1)) z≠0) :
    ∃ e v : Fin 6, 0<v ∧ (univ.filter fun i=>visible q z i=true).card=v.val ∧
      (∀H : Finset Point, z∈H → ConvexIndependent ℝ ((↑) : ↥(H:Set Point) → Point) →
        (univ.filter fun i=>q i∈H).card ≤ 7-v.val) ∧
      ConvexIndependent ℝ (Fin.cons z (q ∘ backIndex e v)) := by
  obtain ⟨e,v,nonempty,run⟩:=visibility_run cap below above regular
  obtain ⟨count,edge⟩:=run_count _ _ _ run
  refine ⟨e,v,nonempty,count,?_,?_⟩
  · intro H hz ind
    exact visible_run_bound cap below above e v.isLt (fun i=>by
      rw [(edge i).2]
      exact of_decide_eq_true (edge i).1) hz ind
  · apply far_chain cap below above e v nonempty
    intro i vi
    have dark : visible q z (e+i)=false := (run i).trans (decide_eq_false vi.not_gt)
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false dark)) (regular _)

#print axioms visible_run_bound
#print axioms far_chain
#print axioms visibility_run
#print axioms capacity
end
end E107WedgeCapArc
