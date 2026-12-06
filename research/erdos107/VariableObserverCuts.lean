import FourEndpointViews
import FixedSwapStationary

/-! # Exact mixed-chain criterion with unrestricted observer cuts

For two finite sets strictly separated by a line, every mixed heptagon
has a positive chain on each side. The ray order of each selected chain
only needs checking at the first and last points of the other chain.
Observers outside those selected chains can have arbitrary ray orders.
-/
namespace E107VariableObserverCuts
open Finset E107MutationSaturation E107OpposedTriples E107FourEndpointViews E107OldChainCriterion
open E107FixedSwapStationary (GeneralOn)
open E107QuartetNecessity (four)
open scoped Classical

private theorem cycle (p q r : Point) : orient p q r=orient r p q := by unfold orient;ring
private theorem swap (p q r : Point) : orient q p r= -orient p q r := by unfold orient;ring

/-- In a convex two-and-two quartet, a secant through two points of one
side cannot split the two points of the other side. The affine circuit
identity applied to the separating height proves this directly. -/
theorem secant_sign {a c p q u v : Point}
    (hp : 0<orient a c p) (hq : 0<orient a c q)
    (hu : orient a c u<0) (hv : orient a c v<0)
    (good : 0≤four p q u v) (one : 0<orient p q u) (nz : orient p q v≠0) :
    0<orient p q v := by
  by_contra no
  have two := lt_of_le_of_ne (le_of_not_gt no) nz
  have diff : orient p u v < orient q u v := by
    have id : orient q u v - orient p u v=orient p q u-orient p q v := by unfold orient;ring
    linarith only [id,two,one]
  have prod : orient p u v * orient q u v ≤ 0 := by
    by_contra! pos
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg one two) pos).not_ge
      (by simpa only [four,mul_assoc] using good)
  have le : orient p u v ≤ 0 := le_of_not_gt (fun pos => prod.not_gt (mul_pos pos (pos.trans diff)))
  have ge : 0 ≤ orient q u v := le_of_not_gt (fun neg => prod.not_gt (mul_pos_of_neg_of_neg (diff.trans neg) neg))
  have id : orient q u v*orient a c p - orient p u v*orient a c q +
      orient p q v*orient a c u - orient p q u*orient a c v=0 := by unfold orient;ring
  linarith only [id,mul_nonneg ge hp.le,mul_nonpos_of_nonpos_of_nonneg le hq.le,
    mul_pos_of_neg_of_neg two hu,mul_neg_of_pos_of_neg one hv]

private theorem enumerate {S : Finset Point} {z a c : Point} {n : ℕ}
    (size : S.card=n) (lo : orient a c z<0) (high : ∀u∈S, 0<orient a c u)
    (distinct : ∀u∈S,∀v∈S,u≠v → orient z u v≠0) :
    ∃ s : Fin n → Point, (∀i,s i∈S) ∧ Function.Injective s ∧ sees z s := by
  classical
  let h (p : Point) := orient a c p-orient a c z
  let f (p : Point) := (c.1-a.1)*(p.1-z.1)+(c.2-a.2)*(p.2-z.2)
  let key (p : Point) := -(f p / h p)
  have pos {p} (hp : p∈S) : 0<h p := sub_pos.mpr (lo.trans (high p hp))
  have length : 0<(c.1-a.1)^2+(c.2-a.2)^2 := by
    by_contra! nonpos
    have x : c.1=a.1 := by nlinarith only [sq_nonneg (c.1-a.1),sq_nonneg (c.2-a.2),nonpos]
    have y : c.2=a.2 := by nlinarith only [sq_nonneg (c.1-a.1),sq_nonneg (c.2-a.2),nonpos]
    simp [orient,x,y] at lo
  have cmp {u v} (hu : u∈S) (hv : v∈S) : key u < key v ↔ 0 < orient z u v := by
    have id : f u*h v - f v*h u=((c.1-a.1)^2+(c.2-a.2)^2)*orient z u v := by dsimp [f,h,orient];ring
    change -(f u / h u) < -(f v/h v) ↔ _
    rw [neg_lt_neg_iff,div_lt_div_iff₀ (pos hv) (pos hu),←sub_pos,id,mul_pos_iff_of_pos_left length]
  have unique : Set.InjOn key S := by
    intro u hu v hv eq
    by_contra ne
    rcases lt_or_gt_of_ne (distinct u hu v hv ne) with neg|yes
    · have other : 0 < orient z v u := by
        rw [show orient z v u= -orient z u v by unfold orient;ring]; exact neg_pos.mpr neg
      exact ((cmp hv hu).mpr other).ne eq.symm
    · exact ((cmp hu hv).mpr yes).ne eq
  let T := S.image key
  have card : T.card=n := (card_image_of_injOn unique).trans size
  let e := T.orderEmbOfFin card
  have select (i) : ∃p∈S, key p=e i := mem_image.mp (T.orderEmbOfFin_mem card i)
  choose s member value using select
  have inj : Function.Injective s := by
    intro i j eq
    exact e.injective ((value i).symm.trans ((congrArg key eq).trans (value j)))
  exact ⟨s,member,inj,fun i j ij=>(cmp (member i) (member j)).mp
    ((value i).symm ▸ (value j).symm ▸ e.strictMono ij)⟩

private theorem shared_view {S H : Finset Point} (gp : GeneralOn (S : Set Point)) (hs : H⊆S)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point)→Point))
    {z v a c : Point} (zm : z∈H) (vm : v∈H) (zl : orient a c z<0) (vl : orient a c v<0)
    {n} {s : Fin n → Point} (sm : ∀i,s i∈H) (hi : ∀i,0<orient a c (s i))
    (one : sees z s) : sees v s := by
  intro i j ij
  have start : 0<orient (s i) (s j) z := (cycle ..).trans_gt (one _ _ ij)
  have diff : s i≠s j := by rintro e;rw [e] at start;simp [orient] at start
  have apart (k) : s k≠v := fun e => (hi k).not_gt (e.symm ▸ vl)
  rw [←cycle (s i) (s j) v]
  exact secant_sign (hi _) (hi _) zl vl (E107QuartetNecessity.nonnegative ind (sm i) (sm j) zm vm) start
    (gp _ (hs (sm i)) _ (hs (sm j)) v (hs vm) diff (apart i) (apart j))

private theorem positive_from_eye {n} {s : Fin n → Point} {eye : Point} {S H : Finset Point}
    (gp : GeneralOn (S : Set Point)) (hs : H⊆S)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point)→Point))
    (mem : ∀i,s i∈H) (inside : eye∈H) (seen : sees eye s) (inj : Function.Injective s) : Positive s := by
  intro i j k ij jk
  have pos := mul_pos (mul_pos (seen _ _ ij) (seen _ _ (ij.trans jk))) (seen _ _ jk)
  have test := E107QuartetNecessity.nonnegative ind inside (mem i) (mem j) (mem k)
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left pos).mp test)
    (gp _ (hs (mem i)) _ (hs (mem j)) _ (hs (mem k)) (inj.ne ij.ne) (inj.ne (ij.trans jk).ne) (inj.ne jk.ne)).symm

/-- Each witness uses a nonempty chain on either side. The only mixed
tests are ray comparisons at their four endpoints. -/
structure EndpointChains (A B : Finset Point) where
  s : ℕ
  t : ℕ
  size : (s+1)+(t+1)=7
  left : Fin (s+1) → Point
  right : Fin (t+1) → Point
  leftIn : ∀i,left i∈A
  rightIn : ∀i,right i∈B
  leftCup : Positive left
  rightCup : Positive right
  firstOld : sees (right 0) left
  lastOld : sees (right (Fin.last t)) left
  firstSeed : sees (left 0) right
  lastSeed : sees (left (Fin.last s)) right

theorem EndpointChains.forces {A B : Finset Point} (w : EndpointChains A B) : HasSeven (A∪B) := by
  classical
  let f := join w.left w.right
  have ind := heptagon_from_ends w.size w.leftCup w.rightCup w.firstOld w.lastOld w.firstSeed w.lastSeed
  refine ⟨univ.image f,?_,by rw [card_image_of_injective _ ind.injective];simpa using w.size,?_⟩
  · intro v hv;obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    induction i using Fin.addCases
    · simpa only [f,join,Fin.addCases_left] using mem_union_left B (w.leftIn _)
    · simpa only [f,join,Fin.addCases_right] using mem_union_right A (w.rightIn _)
  · have eq : (↑(univ.image f) : Set Point)=Set.range f := by simp
    rw [eq];exact ind.range

/-- Exact mixed-or-pure characterization for arbitrary strictly separated
finite sets in real general position. Different observer pairs may cut
every other ray order differently. -/
theorem seven_iff_endpoint_chains {A B : Finset Point} {a c : Point}
    (high : ∀z∈A, 0<orient a c z) (low : ∀z∈B, orient a c z<0)
    (gp : GeneralOn ((A∪B : Finset Point) : Set Point)) :
    HasSeven (A∪B) ↔ HasSeven A ∨ HasSeven B ∨ Nonempty (EndpointChains A B) := by
  classical
  constructor
  · rintro ⟨H,inside,size,ind⟩
    by_cases ha : H⊆A
    · exact Or.inl ⟨H,ha,size,ind⟩
    by_cases hb : H⊆B
    · exact Or.inr (Or.inl ⟨H,hb,size,ind⟩)
    have left : (H∩A).Nonempty := by
      obtain ⟨z,hz,nb⟩:=not_subset.mp hb
      exact ⟨z,mem_inter.mpr ⟨hz,(mem_union.mp (inside hz)).resolve_right nb⟩⟩
    have right : (H∩B).Nonempty := by
      obtain ⟨z,hz,na⟩:=not_subset.mp ha
      exact ⟨z,mem_inter.mpr ⟨hz,(mem_union.mp (inside hz)).resolve_left na⟩⟩
    have dis : Disjoint (H∩A) (H∩B) := disjoint_left.mpr (fun z ha hb =>
      (high z (mem_inter.mp ha).2).not_gt (low z (mem_inter.mp hb).2))
    have union : (H∩A)∪(H∩B)=H := by rw [←inter_union_distrib_left,inter_eq_left.mpr inside]
    let s:=(H∩A).card-1
    let t:=(H∩B).card-1
    have sc : (H∩A).card=s+1 := by have _ := card_pos.mpr left; dsimp [s];omega
    have tc : (H∩B).card=t+1 := by have _ := card_pos.mpr right; dsimp [t];omega
    have total : (s+1)+(t+1)=7 := by rw [←sc,←tc,←card_union_of_disjoint dis,union,size]
    obtain ⟨x,xmem⟩:=left
    obtain ⟨z,zmem⟩:=right
    have zh := (mem_inter.mp zmem).1;have zo:=low z (mem_inter.mp zmem).2
    have xh := (mem_inter.mp xmem).1;have xp:=high x (mem_inter.mp xmem).2
    have hot (u) (hu : u∈H∩A) := high u (mem_inter.mp hu).2
    have cold (u) (hu : u∈H∩B) := low u (mem_inter.mp hu).2
    have away {u v} (pos : 0<orient a c u) (neg : orient a c v<0) : u≠v :=
      fun e=>pos.not_gt (e.symm ▸ neg)
    obtain ⟨f,fmem,fi,fz⟩ := enumerate sc zo hot (fun u hu v hv ne =>
      gp _ (inside zh) _ (inside (mem_inter.mp hu).1) _ (inside (mem_inter.mp hv).1)
        (away (hot u hu) zo).symm (away (hot v hv) zo).symm ne)
    have xneg : orient c a x<0 := (swap a c x).trans_lt (neg_lt_zero.mpr xp)
    have rev (u) (hu : u∈H∩B) : 0<orient c a u := (swap a c u).trans_gt (neg_pos.mpr (cold _ hu))
    obtain ⟨g,gmem,gi,gx⟩ := enumerate tc xneg rev (fun u hu v hv ne =>
      gp _ (inside xh) _ (inside (mem_inter.mp hu).1) _ (inside (mem_inter.mp hv).1)
        (away xp (cold u hu)) (away xp (cold v hv)) ne)
    have fh i := (mem_inter.mp (fmem i)).1;have gh i := (mem_inter.mp (gmem i)).1
    have allF (j) : sees (g j) f :=
      shared_view gp inside ind zh (gh _) zo (cold _ (gmem j)) fh (fun i=>hot _ (fmem i)) fz
    have allG (i) : sees (f i) g := shared_view gp inside ind xh (fh _) xneg
      ((swap a c _).trans_lt (neg_lt_zero.mpr (hot _ (fmem i)))) gh (fun j=>rev _ (gmem j)) gx
    exact Or.inr (Or.inr ⟨⟨s,t,total,f,g,fun i=>(mem_inter.mp (fmem i)).2,
      fun j=>(mem_inter.mp (gmem j)).2,positive_from_eye gp inside ind fh zh fz fi,
      positive_from_eye gp inside ind gh xh gx gi,allF _,allF _,allG _,allG _⟩⟩)
  · rintro (a|b|w)
    · obtain ⟨H,sub,seven,ind⟩:=a;exact ⟨H,sub.trans subset_union_left,seven,ind⟩
    · obtain ⟨H,sub,seven,ind⟩:=b;exact ⟨H,sub.trans subset_union_right,seven,ind⟩
    · obtain ⟨pattern⟩ := w
      exact pattern.forces

/-- The actual wall has both fixed anchors on the separating line.
Shift that line halfway toward the closest old point, so the same exact
endpoint test applies with the anchors retained as ordinary seed vertices. -/
theorem seven_iff_at_anchor_line {A B : Finset Point} {a c : Point}
    (old : B.Nonempty) (high : ∀z∈A, 0≤orient a c z) (low : ∀z∈B, orient a c z<0)
    (gp : GeneralOn ((A∪B : Finset Point) : Set Point)) :
    HasSeven (A∪B) ↔ HasSeven A ∨ HasSeven B ∨ Nonempty (EndpointChains A B) := by
  obtain ⟨z,oz,top⟩ := B.exists_max_image (fun p => orient a c p) old
  let u : Point := ((a.1+z.1)/2,(a.2+z.2)/2)
  let v : Point := (u.1+c.1-a.1,u.2+c.2-a.2)
  have h (p) : orient u v p = orient a c p - orient a c z/2 := by dsimp [u,v,orient];ring
  have negative := low z oz
  apply seven_iff_endpoint_chains (a:=u) (c:=v) _ _ gp
  · intro p mem;rw [h];linarith only [high p mem,negative]
  · intro p mem;rw [h];linarith only [top p mem,negative]

#print axioms secant_sign
#print axioms EndpointChains.forces
#print axioms seven_iff_endpoint_chains
#print axioms seven_iff_at_anchor_line
end E107VariableObserverCuts
