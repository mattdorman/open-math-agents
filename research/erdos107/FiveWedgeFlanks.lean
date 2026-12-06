import CommonSixObservers
import OpposedTriples
import OldChainCriterion

/-! # Five observers in one cap wedge and four flank vertices

An observer beyond two successive clockwise cap edges sees the outer
endpoints in forward order. Four flank vertices forming a positive
chain can counterbalance this pair. If each line through two of the five
observers separates every chosen flank vertex from both outer endpoints,
a positive triple of observers gives a four-plus-three heptagon, or the
whole reverse five-chain gives a two-plus-five heptagon.
-/
namespace E107FiveWedgeFlanks

open Finset E107MutationSaturation E107CommonSixCap E107OpposedTriples
open E107OldChainCriterion (HasSeven)

def concatenate {l r : ℕ} (p : Fin l → Point) (y : Fin r → Point) (i : Fin (l+r)) : Point :=
  Fin.addCases (m:=l) (n:=r) (motive:=fun _ => Point) p y i

private theorem concatenate_positive {l r} {p : Fin l → Point} {y : Fin r → Point}
    (left : E107OpposedTriples.Positive p) (right : E107OpposedTriples.Positive y)
    (rays : ∀ k, sees (y k) p) (eyes : ∀ i, sees (p i) y) :
    E107OpposedTriples.Positive (concatenate p y) := by
  intro i j k
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases
  all_goals simp only [concatenate,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left => exact left _ _ _ ij jk
  case left.left.right i j k =>
    rw [show orient (p i) (p j) (y k) = orient (y k) (p i) (p j) by unfold orient;ring]
    exact rays k _ _ ij
  case left.right.right i j k =>
    exact eyes i j k (Nat.lt_of_add_lt_add_left (show l+j.val < l+k.val from jk))
  case right.right.right i j k =>
    exact right i j k (Nat.lt_of_add_lt_add_left (show l+i.val < l+j.val from ij))
      (Nat.lt_of_add_lt_add_left (show l+j.val < l+k.val from jk))
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk; omega

/-- Gluing two mutually visible positive chains of total size seven. -/
theorem seven_from_chains {l r : ℕ} (size : l+r=7) {S : Finset Point}
    (p : Fin l→Point) (y : Fin r→Point) (ps : ∀ i, p i ∈ S) (ys : ∀ i, y i ∈ S)
    (left : E107OpposedTriples.Positive p) (right : E107OpposedTriples.Positive y)
    (rays : ∀ k, sees (y k) p) (eyes : ∀ i, sees (p i) y) : HasSeven S := by
  classical
  let z : Fin 7 → Point := concatenate p y ∘ Fin.cast size.symm
  have pos := concatenate_positive left right rays eyes
  have yes := convex_of_order (v:=z) (fun _ _ _ ij jk => pos _ _ _ ij jk)
  refine ⟨univ.image z,?_,by rw [card_image_of_injective _ yes.injective];rfl,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩:=mem_image.mp hq
    change concatenate p y (Fin.cast size.symm i)∈S
    generalize Fin.cast size.symm i=j
    induction j using Fin.addCases with
    | left k => simpa only [concatenate,Fin.addCases_left] using ps k
    | right k => simpa only [concatenate,Fin.addCases_right] using ys k
  · have range_eq : ((univ.image z : Finset Point) : Set Point) = Set.range z := by simp
    rw [range_eq]; exact yes.range

/-- Among five ordered points there is a positive triple or all five
in reverse order have positive turns. -/
theorem three_or_five (y : Fin 5→Point)
    (ordinary : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0) :
    (∃ e : Fin 3 ↪o Fin 5, E107OpposedTriples.Positive (y ∘ e)) ∨ E107OpposedTriples.Positive (y ∘ Fin.rev) := by
  by_cases up : ∃i j k, i<j ∧ j<k ∧ 0 < orient (y i) (y j) (y k)
  · obtain ⟨i,j,k,ij,jk,pos⟩:=up
    let f : Fin 3 → Fin 5 := ![i,j,k]
    have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
      intro h;fin_cases h <;> first | exact ij | exact jk)
    refine Or.inl ⟨OrderEmbedding.ofStrictMono f inc,?_⟩
    intro a b c ab bc
    have ha : a=0 := by omega
    have hb : b=1 := by omega
    have hc : c=2 := by omega
    subst a;subst b;subst c;exact pos
  · right
    intro a b c ab bc
    have cb := Fin.rev_lt_rev.mpr bc
    have ba := Fin.rev_lt_rev.mpr ab
    have neg := lt_of_le_of_ne (le_of_not_gt (fun bad => up ⟨_,_,_,cb,ba,bad⟩)) (ordinary _ _ _ cb ba)
    have eq : orient (y a.rev) (y b.rev) (y c.rev) = -orient (y c.rev) (y b.rev) (y a.rev) := by unfold orient;ring
    exact eq.trans_gt (neg_pos.mpr neg)

/-- The two outside cap vertices are a common ordered pair for every
observer in this wedge, including observers that see further cap edges. -/
theorem wedge_pair {a c : Point} {q : Fin 6→Point} {z : Point} (j : Fin 6) (k : Fin 3)
    (high : ∀i, 0<orient a c (q i)) (below : orient a c z<0) (wedge : InWedge q j k z) :
    let e := wedgeStart j k
    0 < orient z (q e) (q (e+1+1)) := by
  let e := wedgeStart j k
  let h : Point := (z.1+c.1-a.1,z.2+c.2-a.2)
  have side (i : Fin 6) : 0 < orient z h (q i) := by
    have eq : orient z h (q i)=orient a c (q i)-orient a c z := by dsimp [h,orient];ring
    exact eq.trans_gt (sub_pos.mpr (below.trans (high _)))
  have one : 0<orient z (q e) (q (e+1)) := by
    rw [show orient z (q e) (q (e+1))=orient (q e) (q (e+1)) z by unfold orient;ring]
    exact wedge.1
  have two : 0<orient z (q (e+1)) (q (e+1+1)) := by
    rw [show orient z (q (e+1)) (q (e+1+1))=orient (q (e+1)) (q (e+1+1)) z by unfold orient;ring]
    exact wedge.2
  have eq : orient z h (q (e+1))*orient z (q e) (q (e+1+1)) =
      orient z h (q e)*orient z (q (e+1)) (q (e+1+1)) + orient z h (q (e+1+1))*orient z (q e) (q (e+1)) := by
    unfold orient;ring
  exact (mul_pos_iff_of_pos_left (side _)).mp (eq.trans_gt (add_pos (mul_pos (side _) two) (mul_pos (side _) one)))

/-- Four flank vertices and five old points in the cap wedge give an
actual stationary seven. The only secants needing the separation check
are the ten lines through old pairs. -/
theorem five_with_flanks {S : Finset Point} {a c : Point} (q : Fin 6→Point) (j : Fin 6) (k : Fin 3)
    (p : Fin 4→Point) (y : Fin 5→Point) (caps : ∀i,q i∈S) (ps : ∀i,p i∈S) (ys : ∀i,y i∈S)
    (high : ∀i,0<orient a c (q i)) (below : ∀i, orient a c (y i)<0)
    (wedge : ∀i, InWedge q j k (y i)) (flank : E107OpposedTriples.Positive p)
    (common : ∀i,sees (y i) p) (order : sees (p 0) y)
    (split : ∀ t i h b, i<h → (b=wedgeStart j k ∨ b=wedgeStart j k+1+1) →
      orient (p t) (y i) (y h)*orient (q b) (y i) (y h)<0)
    (ordinary : ∀ i h l, i<h → h<l → orient (y i) (y h) (y l)≠0) : HasSeven S := by
  let e := wedgeStart j k
  have other {b} (role : b=e ∨ b=e+1+1) (i h : Fin 5) (ih : i<h) : orient (q b) (y i) (y h)<0 :=
    neg_of_mul_neg_right (split 0 i h b ih role) (order i h ih).le
  have forward (t : Fin 4) : sees (p t) y := fun i h ih =>
    pos_of_mul_neg_right ((mul_comm _ _).trans_lt (split t i h e ih (Or.inl rfl))) (other (Or.inl rfl) i h ih).le
  rcases three_or_five y ordinary with ⟨f,up⟩|down
  · exact seven_from_chains (by decide : 4+3=7) p (y ∘ f) ps (fun i=>ys (f i)) flank up
      (fun i=>common (f i)) (fun t i h ih=>forward t _ _ (f.strictMono ih))
  · let pair : Fin 2→Point := ![q e,q (e+1+1)]
    have role (i : Fin 2) : ∃ b, (b=e ∨ b=e+1+1) ∧ pair i=q b := by
      fin_cases i
      · exact ⟨e,Or.inl rfl,rfl⟩
      · exact ⟨_,Or.inr rfl,rfl⟩
    apply seven_from_chains (by decide : 2+5=7) pair (y ∘ Fin.rev) _ (fun i=>ys i.rev)
      (fun _ _ _ ab bc=>by omega) down
    · intro i h l hl
      have hh : h=0 := by omega
      have ll : l=1 := by omega
      subst h;subst l
      exact wedge_pair j k high (below i.rev) (wedge i.rev)
    · intro b i h ih
      obtain ⟨v,hv,ev⟩:=role b
      rw [ev]
      have neg:=other hv h.rev i.rev (Fin.rev_lt_rev.mpr ih)
      change 0<orient (q v) (y i.rev) (y h.rev)
      rw [show orient (q v) (y i.rev) (y h.rev) = -orient (q v) (y h.rev) (y i.rev) by unfold orient;ring]
      exact neg_pos.mpr neg
    · intro i;obtain ⟨b,_,eq⟩:=role i;exact eq ▸ caps b

#print axioms three_or_five
#print axioms wedge_pair
#print axioms five_with_flanks
end E107FiveWedgeFlanks
