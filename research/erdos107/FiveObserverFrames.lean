import OldChainCriterion
import StationaryChainSemantics

/-! # Two overlapping quartets of five opposite-side observers

If the first and last four observers both give convex quartets, either
one of those quartets or the quartet omitting the middle observer is a
four-cup or four-cap. A nonconvex quartet instead supplies a positive
old triple in every common ray order given by a four-vertex flank frame.
The two flank frames may induce different orders on their old vertices.
-/

namespace E107FiveObserverFrames
open Finset E107MutationSaturation E107OpposedTriples E107OldChainCriterion
open E107QuartetNecessity (four)

private theorem weighted_sign {r s t A B C : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (eq : t*B=r*A+s*C) (same : decide (0 < A)=decide (0 < C)) :
    decide (0 < A)=decide (0 < B) := by
  by_cases pos : 0<A
  · have hc : 0<C := of_decide_eq_true (same ▸ decide_eq_true pos)
    exact (decide_eq_true pos).trans
      (decide_eq_true ((mul_pos_iff_of_pos_left ht).mp (eq.trans_gt (add_pos (mul_pos hr pos) (mul_pos hs hc))))).symm
  · have hc : ¬0<C := of_decide_eq_false (same ▸ decide_eq_false pos)
    have hb : ¬0<B := fun h => (mul_pos ht h).not_ge (eq.trans_le (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt pos))
      (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hc))))
    exact (decide_eq_false pos).trans (decide_eq_false hb).symm

/-- An increasing angular order obeys the four-triple packet law even if
the original abscissae do not give that order. -/
theorem angular_packet {n : ℕ} {y : Fin n → Point} {z : Point} (angle : sees z y) :
    E107StationaryChains.Packet (E107StationaryChains.word y) := by
  intro a b c d ab bc cd
  let D (u v : Fin n) := orient z (y u) (y v)
  have positive (i j) (ij : i<j) : 0 < D i j := angle i j ij
  dsimp only [E107StationaryChains.word]
  refine ⟨weighted_sign (positive a d (ab.trans (bc.trans cd))) (positive a b ab) (positive a c (ab.trans bc)) ?_,
    weighted_sign (positive b d (bc.trans cd)) (positive a b ab) (positive b c bc) ?_,
    weighted_sign (positive c d cd) (positive a c (ab.trans bc)) (positive b c bc) ?_,
    weighted_sign (positive c d cd) (positive a d (ab.trans (bc.trans cd))) (positive b d (bc.trans cd)) ?_⟩
  all_goals dsimp only [D]; unfold orient; ring

private theorem even_packet {A B C D : ℝ} (a : A≠0) (b : B≠0) (c : C≠0) (d : D≠0)
    (product : 0 ≤ A*B*C*D)
    (packet :
      (decide (0<A)=decide (0<C) → decide (0<A)=decide (0<B)) ∧
      (decide (0<A)=decide (0<D) → decide (0<A)=decide (0<B)) ∧
      (decide (0<A)=decide (0<D) → decide (0<A)=decide (0<C)) ∧
      (decide (0<B)=decide (0<D) → decide (0<B)=decide (0<C))) :
    (decide (0<A)=decide (0<B)) ∧ (decide (0<C)=decide (0<D)) := by
  have sg (v : ℝ) (nz : v≠0) : SignType.sign v = if 0<v then 1 else -1 := by
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sign_neg h,h.not_gt]
    · simp [sign_pos h,h]
  rw [←not_lt,←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ a,sg _ b,sg _ c,sg _ d] at product
  by_cases ha : 0<A <;> by_cases hb : 0<B <;> by_cases hc : 0<C <;> by_cases hd : 0<D <;>
    simp_all <;> grind

def firstFour : Fin 4 ↪o Fin 5 := Fin.castLEOrderEmb (by decide)
def lastFour : Fin 4 ↪o Fin 5 := Fin.succOrderEmb 4
def outerFour : Fin 4 ↪o Fin 5 := OrderEmbedding.ofStrictMono ![0,1,3,4] (by decide +kernel)

/-- Two overlapping convex quartets force two consecutive equal-sign
turns. The only possible witnesses needed are the first, last, and outer
four labels in angular order. -/
theorem three_choices {y : Fin 5 → Point} {z : Point} (angle : sees z y)
    (reg : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0)
    (first : 0 ≤ four (y 0) (y 1) (y 2) (y 3))
    (last : 0 ≤ four (y 1) (y 2) (y 3) (y 4)) :
    ∃ f : Fin 4 ↪o Fin 5, (f=firstFour ∨ f=lastFour ∨ f=outerFour) ∧
      ((0 < orient (y (f 0)) (y (f 1)) (y (f 2))) ↔
        0 < orient (y (f 1)) (y (f 2)) (y (f 3))) := by
  let w := E107StationaryChains.word y
  have law : E107StationaryChains.Packet w := angular_packet angle
  have signs (i j k l : Fin 5) (ij : i<j) (jk : j<k) (kl : k<l)
      (prod : 0≤four (y i) (y j) (y k) (y l)) :
      w i j k=w i j l ∧ w i k l=w j k l :=
    even_packet (reg _ _ _ ij jk) (reg _ _ _ ij (jk.trans kl)) (reg _ _ _ (ij.trans jk) kl)
      (reg _ _ _ jk kl) prod (law _ _ _ _ ij jk kl)
  have lo := signs 0 1 2 3 (by decide) (by decide) (by decide) first
  have hi := signs 1 2 3 4 (by decide) (by decide) (by decide) last
  have convert (f : Fin 4 ↪o Fin 5)
      (same : w (f 0) (f 1) (f 2)=w (f 1) (f 2) (f 3)) :
      (0 < orient (y (f 0)) (y (f 1)) (y (f 2))) ↔ 0 < orient (y (f 1)) (y (f 2)) (y (f 3)) := by
    change decide _=decide _ at same
    simpa only [decide_eq_decide] using same
  by_cases a : w 0 1 2=w 1 2 3
  · exact ⟨firstFour,Or.inl rfl,convert firstFour a⟩
  by_cases b : w 1 2 3=w 2 3 4
  · exact ⟨lastFour,Or.inr (Or.inl rfl),convert lastFour b⟩
  have same : w 0 1 2=w 2 3 4 := by
    cases c : w 1 2 3 <;> cases x : w 0 1 2 <;> cases t : w 2 3 4 <;> simp_all
  exact ⟨outerFour,Or.inr (Or.inr rfl),convert outerFour (lo.1.symm.trans (same.trans hi.2.symm))⟩

private theorem joined_in {S : Finset Point} {p : Fin 3 → Point} {q : Fin 4 → Point}
    (pm : ∀i,p i∈S) (qm : ∀i,q i∈S) (ind : ConvexIndependent ℝ (joined p q)) : HasSeven S := by
  classical
  refine ⟨univ.image (joined p q),?_,by rw [card_image_of_injective _ ind.injective]; rfl,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    induction i using Fin.addCases (m:=3) (n:=4)
    · simpa only [joined,Fin.addCases_left] using pm _
    · simpa only [joined,Fin.addCases_right] using qm _
  · have h : (↑(univ.image (joined p q)) : Set Point) = Set.range (joined p q) := by simp
    rw [h]; exact ind.range

private theorem reverse3 (a b c : Point) : orient c b a = -orient a b c := by unfold orient;ring

/-- A convex quartet may be read in any order. This version starts from
four nonpositive triples in some enumeration. -/
private theorem product_of_cap {y : Fin 4 → Point} (cap : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k) ≤ 0)
    (a b c d : Fin 4) : 0 ≤ four (y a) (y b) (y c) (y d) := by
  classical
  let p (i : ℕ) := y ⟨i%4,Nat.mod_lt _ (by decide)⟩
  have h : E107SignedSplit.Polygon (E107SignedSplit.turnColor p) (range 4) := by
    intro i hi j hj k hk l hl ij jk kl
    have bound := mem_range.mp hl
    have i0 : i=0 := by omega
    have j1 : j=1 := by omega
    have k2 : k=2 := by omega
    have l3 : l=3 := by omega
    subst i; subst j; subst k; subst l
    change (decide (0 < orient (y 0) (y 1) (y 2)) = decide (0 < orient (y 0) (y 1) (y 3))) ∧
      decide (0 < orient (y 0) (y 2) (y 3)) = decide (0 < orient (y 1) (y 2) (y 3))
    simp only [decide_eq_false (not_lt_of_ge (cap 0 1 2 (by decide) (by decide))),
      decide_eq_false (not_lt_of_ge (cap 0 1 3 (by decide) (by decide))),
      decide_eq_false (not_lt_of_ge (cap 0 2 3 (by decide) (by decide))),
      decide_eq_false (not_lt_of_ge (cap 1 2 3 (by decide) (by decide))),and_self]
  have mem (t : Fin 4) : y t ∈ (range 4).image p := by
    apply mem_image.mpr
    exact ⟨t.val,mem_range.mpr t.isLt,congrArg y (Fin.ext (Nat.mod_eq_of_lt t.isLt))⟩
  exact E107SignedSplit.image_polygon p h _ (mem a) _ (mem b) _ (mem c) _ (mem d)

private theorem three_pos {y : Fin 3 → Point} (p : 0 < orient (y 0) (y 1) (y 2)) : Positive y := by
  intro i j k ij jk
  have a : i=0 := by omega
  have b : j=1 := by omega
  have c : k=2 := by omega
  subst i; subst j; subst k;exact p

/-- Four seed vertices may use their own enumeration of these four old
points. A nonconvex old quartet supplies a positive triple in that
enumeration, hence a seven with all four seed vertices. -/
theorem frame_or_convex {S : Finset Point} (w y : Fin 4 → Point) (e : Equiv.Perm (Fin 4))
    (wm : ∀i,w i∈S) (ym : ∀i,y i∈S) (pos : Positive w)
    (rays : ∀i,sees (y i) w) (frame : ∀i,sees (w i) (y ∘ e)) :
    HasSeven S ∨ 0 ≤ four (y 0) (y 1) (y 2) (y 3) := by
  by_cases yes : ∃i j k : Fin 4, i<j ∧ j<k ∧ 0<orient (y (e i)) (y (e j)) (y (e k))
  · obtain ⟨i,j,k,ij,jk,up⟩ := yes
    let h : Fin 3 → Fin 4 := ![i,j,k]
    have mono : StrictMono h := Fin.strictMono_iff_lt_succ.mpr (by intro t;fin_cases t <;> first | exact ij | exact jk)
    let u := y ∘ e ∘ h
    exact Or.inl (joined_in (p:=u) (q:=w) (fun a=>ym _) wm
      (joined_convex u w (three_pos up) pos (fun a b c bc=>frame a _ _ (mono bc)) (fun a=>rays _)))
  · right
    have cap : ∀i j k : Fin 4, i<j → j<k → orient ((y ∘ e) i) ((y ∘ e) j) ((y ∘ e) k)≤0 :=
      fun i j k ij jk=>le_of_not_gt (fun h=>yes ⟨i,j,k,ij,jk,h⟩)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      product_of_cap cap (e.symm 0) (e.symm 1) (e.symm 2) (e.symm 3)

structure FlankFour (S : Finset Point) (y : Fin 4 → Point) where
  points : Fin 4 → Point
  order : Equiv.Perm (Fin 4)
  inside : ∀i, points i∈S
  positive : Positive points
  rays : ∀i,sees (y i) points
  views : ∀i,sees (points i) (y ∘ order)

/-- Five observers suffice even if their own increasing order has no
positive or negative four-chain. The four-seed flank for each old
quartet may have a different order of its four observers. -/
theorem five_with_flanks {S : Finset Point} (p q : Fin 3 → Point) (y : Fin 5 → Point)
    (pm : ∀i,p i∈S) (qm : ∀i,q i∈S) (ym : ∀i,y i∈S)
    (pp : Positive p) (qq : Positive q) (pr : ∀i,sees (y i) p) (qr : ∀i,sees (y i) q)
    (front : ∀i,sees (p i) y) (back : ∀i,sees (q i) (y ∘ Fin.rev))
    (reg : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0)
    (left : FlankFour S (y ∘ firstFour)) (right : FlankFour S (y ∘ lastFour)) : HasSeven S := by
  rcases frame_or_convex left.points _ left.order left.inside (fun i=>ym _) left.positive left.rays left.views with done|a
  · exact done
  rcases frame_or_convex right.points _ right.order right.inside (fun i=>ym _) right.positive right.rays right.views with done|b
  · exact done
  obtain ⟨f,_,same⟩ := three_choices (front 0) reg a b
  let v := y ∘ f
  have up (i) : sees (p i) v := fun j k jk => front i _ _ (f.strictMono jk)
  have down (i) : sees (q i) (v ∘ Fin.rev) := by
    intro j k jk
    have rev := f.strictMono (Fin.rev_lt_rev.mpr jk)
    simpa only [v,Function.comp_apply,Fin.rev_rev] using back i _ _ (Fin.rev_lt_rev.mpr rev)
  by_cases first : 0 < orient (v 0) (v 1) (v 2)
  · exact joined_in pm (fun i=>ym _) (joined_convex p v pp
      (sequence_four _ _ (up 0) first (same.mp first)) (fun i=>pr _) up)
  · have last := mt same.mpr first
    have a := lt_of_le_of_ne (le_of_not_gt first) (reg _ _ _ (f.strictMono (by decide : (0:Fin 4)<1)) (f.strictMono (by decide : (1:Fin 4)<2)))
    have b := lt_of_le_of_ne (le_of_not_gt last) (reg _ _ _ (f.strictMono (by decide : (1:Fin 4)<2)) (f.strictMono (by decide : (2:Fin 4)<3)))
    exact joined_in (q:=v ∘ Fin.rev) qm (fun i=>ym _) (joined_convex q _ qq
      (sequence_four _ _ (down 0) ((reverse3 (v 1) (v 2) (v 3)).trans_gt (neg_pos.mpr b))
        ((reverse3 (v 0) (v 1) (v 2)).trans_gt (neg_pos.mpr a))) (fun i=>qr _) down)

/-- Restrict a middle ordering of the old points to four chosen labels.
The two overlapping choices need not have the same restricted permutation. -/
private noncomputable def restrict_frame {n : ℕ} {S : Finset Point} (y : Fin n → Point)
    (w : Fin 4 → Point) (rank : Fin n ↪ Fin n) (e : Fin 4 ↪ Fin n)
    (inside : ∀ i,w i∈S) (positive : Positive w) (rays : ∀i,sees (y i) w)
    (eyes : ∀s i j, rank i < rank j → 0 < orient (w s) (y i) (y j)) :
    FlankFour S (y ∘ e) := by
  let key : Fin 4 → Fin n := rank ∘ e
  let order := Tuple.sort key
  have strict : StrictMono (key ∘ order) := (Tuple.monotone_sort key).strictMono_of_injective
    ((rank.injective.comp e.injective).comp order.injective)
  exact ⟨w,order,inside,positive,fun i => rays _,fun i j k jk => eyes i _ _ (strict jk)⟩

/-- A positive triple at either end and a positive four in a third view
work for *every* five selected observers. Only the order in the middle
view is recorded by the rank. -/
theorem every_five_of_three_views {n : ℕ} (p q : Fin 3 → Point) (w : Fin 4 → Point)
    (y : Fin n → Point) (rank : Fin n ↪ Fin n)
    (pp : Positive p) (qq : Positive q) (ww : Positive w)
    (pr : ∀i,sees (y i) p) (qr : ∀i,sees (y i) q) (wr : ∀i,sees (y i) w)
    (front : ∀i,sees (p i) y) (back : ∀i,sees (q i) (y ∘ Fin.rev))
    (middle : ∀s i j, rank i < rank j → 0 < orient (w s) (y i) (y j))
    (reg : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0)
    (f : Fin 5 ↪o Fin n) {S : Finset Point} (pm : ∀i,p i∈S) (qm : ∀i,q i∈S)
    (wm : ∀i,w i∈S) (ym : ∀i, y (f i)∈S) : HasSeven S := by
  let old := y ∘ f
  have reverse (i) : sees (q i) (old ∘ Fin.rev) := by
    intro a b ab
    have lt := f.strictMono (Fin.rev_lt_rev.mpr ab)
    simpa only [old,Function.comp_apply,Fin.rev_rev] using back i _ _ (Fin.rev_lt_rev.mpr lt)
  apply five_with_flanks p q old pm qm ym pp qq (fun i => pr _) (fun i => qr _)
    (fun i j k jk => front i _ _ (f.strictMono jk)) reverse
    (fun i j k ij jk => reg _ _ _ (f.strictMono ij) (f.strictMono jk))
  · exact restrict_frame y w rank (firstFour.toEmbedding.trans f.toEmbedding) wm ww wr middle
  · exact restrict_frame y w rank (lastFour.toEmbedding.trans f.toEmbedding) wm ww wr middle

#print axioms angular_packet
#print axioms three_choices
#print axioms frame_or_convex
#print axioms five_with_flanks
#print axioms every_five_of_three_views
end E107FiveObserverFrames
