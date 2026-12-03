import PairExtensions

/-! # A heptagon forced by 27 convex hexagons

The input is an incidence family on fourteen labels. Its interpretation is
uniform over injective placements in rational general position. The finite
checks concern labels only. The implication from the incidence checks to a
convex heptagon uses the four-point product and the pentad identity. -/

namespace E107InteriorRepairPattern
open Finset E107AdjacentHull E107RepairClique

section Rules
variable {n : ℕ} (p : Fin n ↪ Point)

/-- All four-point tests hold on the image of a set of labels. -/
def ConvexLabels (T : Finset (Fin n)) : Prop := E107AdjacentHull.Poly (T.map p)

/-- The ambient image contains seven points in convex position. -/
def HasSeven : Prop := ∃H⊆(univ : Finset (Fin n)).map p, H.card=7 ∧ E107AdjacentHull.Poly H

theorem extend_six {K T : Finset (Fin n)} {r u v w : Fin n}
    (gp : GP ((univ : Finset (Fin n)).map p)) (avoid : ¬HasSeven p)
    (core : K.card=4) (root : r∈K) (separate : Disjoint K T)
    (pairs : ∀P⊆T, P.card=2 → ConvexLabels p (K∪P))
    (hu : u∈T) (hv : v∈T) (hw : w∈T) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
    four (p r) (p u) (p v) (p w)<0 := by
  have inc : K.map p ∪ T.map p ⊆ (univ : Finset (Fin n)).map p :=
    union_subset (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
  have localGP : GP (K.map p ∪ T.map p) :=
    fun a ha b hb c hc => gp a (inc ha) b (inc hb) c (inc hc)
  have dis : Disjoint (K.map p) (T.map p) := by
    rw [disjoint_left]
    rintro a ha hb
    obtain ⟨i,ik,rfl⟩ := mem_map.mp ha
    exact disjoint_left.mp separate ik (by simpa using hb)
  have pairImages (x : Point) (hx : x∈T.map p) (y : Point) (hy : y∈T.map p) (xy : x≠y) :
      E107AdjacentHull.Poly (insert x (insert y (K.map p))) := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    have ij : i≠j := fun eq=>xy (congrArg p eq)
    have known := pairs {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (card_pair ij)
    simpa [ConvexLabels,map_union,union_comm (K.map p),insert_union,singleton_union] using known
  by_contra! nonneg
  have into {x : Fin n} (xt : x∈T) : p x∈T.map p := by simpa using xt
  have fresh {x : Fin n} (xt : x∈T) : x∉K := fun bad=>disjoint_left.mp separate bad xt
  have good := (triple_iff_at localGP dis (show p r∈K.map p by simpa using root) pairImages
    (into hu) (into hv) (into hw) (p.injective.ne uv) (p.injective.ne uw) (p.injective.ne vw)).mpr nonneg
  apply avoid
  refine ⟨_,insert_subset (inc (mem_union_right _ (into hu))) (insert_subset (inc (mem_union_right _ (into hv)))
    (insert_subset (inc (mem_union_right _ (into hw))) (map_subset_map.mpr (subset_univ _)))),?_,good⟩
  rw [card_insert_of_notMem (by simp [uv,uw,fresh hu]),card_insert_of_notMem (by simp [vw,fresh hv]),
    card_insert_of_notMem (by simpa using fresh hw),card_map,core]

private theorem product_even {s₁ s₂ s₃ s₄ : Bool} {q₁ q₂ q₃ q₄ : ℚ}
    (a : if s₁ then q₁<0 else 0<q₁) (b : if s₂ then q₂<0 else 0<q₂)
    (c : if s₃ then q₃<0 else 0<q₃) (d : if s₄ then q₄<0 else 0<q₄)
    (even : Bool.xor s₁ s₂=Bool.xor s₃ s₄) : 0<q₁*q₂*q₃*q₄ := by
  have mulFlag {i j : Bool} {x y : ℚ} (hx : if i then x<0 else 0<x) (hy : if j then y<0 else 0<y) :
      if Bool.xor i j then x*y<0 else 0<x*y := by
    cases i <;> cases j <;> first | exact mul_pos hx hy | exact mul_pos_of_neg_of_neg hx hy |
      exact mul_neg_of_pos_of_neg hx hy | exact mul_neg_of_neg_of_pos hx hy
  have ab := mulFlag a b
  have cd := mulFlag c d
  rw [even] at ab
  rw [mul_assoc (q₁*q₂)]
  cases e : Bool.xor s₃ s₄ <;> simp only [e,if_true,ite_false,Bool.false_eq_true] at ab cd <;>
    first | exact mul_pos ab cd | exact mul_pos_of_neg_of_neg ab cd

/-- Even defects on the four faces containing the root force the remaining
quadruple to be convex. The signs refer to the actual four-point products. -/
theorem complete_pentad {r a b c d : Point} {s₁ s₂ s₃ s₄ : Bool}
    (ab : if s₁ then four r a b c<0 else 0<four r a b c)
    (ac : if s₂ then four r a b d<0 else 0<four r a b d)
    (ad : if s₃ then four r a c d<0 else 0<four r a c d)
    (bc : if s₄ then four r b c d<0 else 0<four r b c d)
    (even : Bool.xor s₁ s₂=Bool.xor s₃ s₄) : 0≤four a b c d :=
  (mul_nonneg_iff_of_pos_left (product_even ab ac ad bc even)).mp (pentad r a b c d)

/-- The sign of a four-point product depends only on its underlying four-set. -/
theorem four_nonnegative_iff {a b c d : Point} :
    0≤four a b c d ↔ E107AdjacentHull.Poly {a,b,c,d} := by
  constructor
  · intro base
    have small {S : Finset Point} (size : S.card≤3) : E107AdjacentHull.Poly S := by
      intro i hi j hj k hk l hl
      by_contra! bad
      obtain ⟨ij,ik,il,jk,jl,kl⟩ := distinct_of_four_neg bad
      have sub : ({i,j,k,l} : Finset Point)⊆S :=
        insert_subset hi (insert_subset hj (insert_subset hk (singleton_subset_iff.mpr hl)))
      have fourSize : ({i,j,k,l} : Finset Point).card=4 := by simp [ij,ik,il,jk,jl,kl]
      have := card_le_card sub
      omega
    apply (poly_insert a _).mpr
    refine ⟨small (by have v:=card_insert_le b ({c,d}:Finset Point)
                      have y:=card_insert_le c ({d}:Finset Point)
                      simp only [card_singleton] at y
                      omega),?_⟩
    intro i hi j hj k hk
    by_contra! bad
    obtain ⟨_,_,_,ij,ik,jk⟩ := distinct_of_four_neg bad
    simp only [mem_insert,mem_singleton] at hi hj hk
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;>
      first | contradiction | (apply bad.not_ge;simpa only [quad_swap23,quad_swap34] using base)
  · exact fun h=>h a (by simp) b (by simp) c (by simp) d (by simp)

end Rules

abbrev Label := Fin 14

/-- Label 0 is the common root of the pentad inferences. The seven tested
labels split into a group of four and a group of three. -/
def target : Finset Label := {4,5,6,7,8,9,10}
def root : Label := 0
def rightGroup : Finset Label := {8,9,10}
private def tripleFlag (T : Finset Label) : Bool :=
  decide (2≤(T.filter (·∈rightGroup)).card)

/-- True when at least two of the three labels have the distinguished color. -/
def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

def defect (i j k : Label) : Bool := tripleFlag {i,j,k}

/-- The 27 given hexagons. The order of vertices within each entry has no
geometric significance. -/
def hexagons : List (Finset Label) := [
  {0,1,2,3,4,8},{0,1,2,3,4,9},{0,1,2,3,4,10},
  {0,1,2,3,5,8},{0,1,2,3,5,9},{0,1,2,3,5,10},
  {0,1,2,3,6,8},{0,1,2,3,6,9},{0,1,2,3,6,10},
  {0,1,2,3,7,8},{0,1,2,3,7,9},{0,1,2,3,7,10},{0,1,2,3,8,9},
  {0,4,5,6,7,8},{0,4,5,6,7,9},{0,4,5,6,7,10},
  {0,8,10,11,12,13},{0,9,10,11,12,13},
  {1,2,3,4,8,10},{1,2,3,4,9,10},{1,2,3,5,8,10},{1,2,3,5,9,10},
  {1,2,3,6,8,10},{1,2,3,6,9,10},{1,2,3,7,8,10},{1,2,3,7,9,10},
  {8,9,10,11,12,13}]

private def quartets : List (Finset Label) :=
  [{0,1,2,3},{1,2,3,4},{1,2,3,5},{1,2,3,6},{1,2,3,7},{10,11,12,13}]

/-- When the quartet does not contain the main root, the rooted quadruple
contains one label of the quartet and the three labels outside it. -/
private def repair (S K : Finset Label) : Bool :=
  let Q := insert root S
  let T := Q\K
  decide ((Q∩K).card=1 ∧ T.card=3 ∧ K.card=4) &&
    decide ((T.powersetCard 2).filter (fun E=>K∪E∈hexagons) = T.powersetCard 2)

private def given (Q : Finset Label) : Bool := hexagons.any (fun S=>decide (Q⊆S))

private def passed (T : Finset Label) : Bool :=
  if tripleFlag T then quartets.any (repair T) else given (insert root T)

private def triples : List (Finset Label) := [
  {4,5,6},{4,5,7},{4,5,8},{4,5,9},{4,5,10},
  {4,6,7},{4,6,8},{4,6,9},{4,6,10},{4,7,8},
  {4,7,9},{4,7,10},{4,8,9},{4,8,10},{4,9,10},
  {5,6,7},{5,6,8},{5,6,9},{5,6,10},{5,7,8},
  {5,7,9},{5,7,10},{5,8,9},{5,8,10},{5,9,10},
  {6,7,8},{6,7,9},{6,7,10},{6,8,9},{6,8,10},
  {6,9,10},{7,8,9},{7,8,10},{7,9,10},{8,9,10}]

private theorem all_triples : target.powersetCard 3 = triples.toFinset := by decide +kernel

/- A certificate on the 35 unordered triples. Each test either exhibits a
convex input containing the rooted four-set or finds a repair quartet with
all three required pair hexagons present. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem root_table (T : Finset Label) (mem : T∈target.powersetCard 3) : passed T = true := by
  have allEntries : triples.all passed=true := by decide +kernel
  apply List.all_eq_true.mp allEntries T
  exact List.mem_toFinset.mp (all_triples ▸ mem)

private theorem defect_majority (i j k : Label) (ij:i≠j) (ik:i≠k) (jk:j≠k) :
    defect i j k = majority (decide (i∈rightGroup)) (decide (j∈rightGroup)) (decide (k∈rightGroup)) := by
  by_cases hi : i∈rightGroup <;> by_cases hj : j∈rightGroup <;> by_cases hk : k∈rightGroup <;>
    simp [defect,tripleFlag,majority,filter_insert,filter_singleton,hi,hj,hk,ij,ik,jk]

/-- Each pair occurs in two triples of a four-set. Consequently the four
majority-of-three signs always have even parity. -/
theorem majority_even (a b c d : Bool) :
    Bool.xor (majority a b c) (majority a b d) = Bool.xor (majority a c d) (majority b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem from_given (p : Label ↪ Point)
    (seeds : ∀S∈hexagons,ConvexLabels p S) {i j k l : Label}
    (h : given {i,j,k,l}=true) : 0≤four (p i) (p j) (p k) (p l) := by
  obtain ⟨S,hs,ss⟩ := List.any_eq_true.mp h
  have sub : ({i,j,k,l} : Finset Label)⊆S := of_decide_eq_true ss
  have member {a : Label} (ha : a∈({i,j,k,l} : Finset Label)) : p a∈S.map p := by
    simpa using sub ha
  exact seeds S hs _ (member (by simp)) _ (member (by simp)) _ (member (by simp)) _ (member (by simp))

private theorem from_repair (p : Label ↪ Point) (gp : GP ((univ : Finset Label).map p))
    (seeds : ∀S∈hexagons,ConvexLabels p S) (avoid : ¬HasSeven p) {i j k : Label}
    {K : Finset Label} (checked : repair {i,j,k} K=true) : four (p root) (p i) (p j) (p k)<0 := by
  let Q : Finset Label := {root,i,j,k}
  let T := Q\K
  have split : decide ((Q∩K).card=1 ∧ T.card=3 ∧ K.card=4)=true ∧
      decide ((T.powersetCard 2).filter (fun E=>K∪E∈hexagons) = T.powersetCard 2)=true := by
    simpa only [repair,Bool.and_eq_true] using checked
  have sizes : (Q∩K).card=1 ∧ T.card=3 ∧ K.card=4 := of_decide_eq_true split.1
  have eqList : (T.powersetCard 2).filter (fun E=>K∪E∈hexagons) = T.powersetCard 2 :=
    of_decide_eq_true split.2
  have data : (Q∩K).card=1 ∧ T.card=3 ∧ K.card=4 ∧ ∀E∈T.powersetCard 2, K∪E∈hexagons :=
    ⟨sizes.1,sizes.2.1,sizes.2.2,by
      intro E he
      have inside : E ∈ (T.powersetCard 2).filter (fun Y=>K∪Y∈hexagons) := by
        rw [eqList]
        exact he
      exact (mem_filter.mp inside).2⟩
  obtain ⟨a,eqOne⟩ := card_eq_one.mp data.1
  have one : a∈Q∩K := eqOne ▸ mem_singleton_self a
  have ak := (mem_inter.mp one).2
  obtain ⟨u,v,w,uv,uw,vw,tri⟩ := card_eq_three.mp data.2.1
  have dis : Disjoint K T :=
    disjoint_left.mpr (fun _ hK hT=>(mem_sdiff.mp hT).2 hK)
  have repairNeg := extend_six p gp avoid data.2.2.1 ak dis
    (fun E sub size => seeds _ (data.2.2.2 E (mem_powersetCard.mpr ⟨sub,size⟩)))
    (show u∈T by simp [tri]) (show v∈T by simp [tri]) (show w∈T by simp [tri]) uv uw vw
  by_contra! good
  have all := four_nonnegative_iff.mp good
  have image : Q.map p = {p root,p i,p j,p k} := by simp [Q]
  have attach {b : Label} (h : b∈Q) : p b∈({p root,p i,p j,p k} : Finset Point) := by
    rw [←image]
    simpa using h
  have inQ {b : Label} (h : b∈T) : b∈Q := sdiff_subset h
  exact repairNeg.not_ge (all _ (attach (mem_inter.mp one).1) _ (attach (inQ (by simp [tri])))
    _ (attach (inQ (by simp [tri]))) _ (attach (inQ (by simp [tri]))))

/-- The named 27 hexagons on 14 labels force a convex seven in every
general-position rational realization, regardless of the other quadruples. -/
theorem interior_heptagon (p : Label ↪ Point) (gp : GP ((univ : Finset Label).map p))
    (seeds : ∀S∈hexagons, ConvexLabels p S) : HasSeven p := by
  classical
  by_contra avoid
  have rootFace {i j k : Label} (hi : i∈target) (hj : j∈target) (hk : k∈target)
      (ij:i≠j) (ik:i≠k) (jk:j≠k) :
      if defect i j k then four (p root) (p i) (p j) (p k)<0 else 0<four (p root) (p i) (p j) (p k) := by
    have member : ({i,j,k} : Finset Label) ∈ target.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)),card_triple_eq_three_iff.mpr ⟨ij,ik,jk⟩⟩
    have hit := root_table _ member
    change passed {i,j,k}=true at hit
    change (if defect i j k then quartets.any (repair {i,j,k}) else given {root,i,j,k})=true at hit
    have apart {u : Label} (hu : u∈target) : root≠u := fun eq=>(by decide +kernel : root∉target) (eq ▸ hu)
    have inside (i : Label) : p i∈(univ : Finset Label).map p := by simp
    cases sign : defect i j k <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at hit ⊢
    · exact quad_pos_of_gp gp (inside root) (inside i) (inside j) (inside k)
        (p.injective.ne (apart hi)) (p.injective.ne (apart hj)) (p.injective.ne (apart hk))
        (p.injective.ne ij) (p.injective.ne ik) (p.injective.ne jk) (from_given p seeds hit)
    · obtain ⟨K,_,hK⟩ := List.any_eq_true.mp hit
      exact from_repair p gp seeds avoid hK
  apply avoid
  refine ⟨target.map p,map_subset_map.mpr (subset_univ _),
    (card_map _).trans (show target.card=7 by decide +kernel),?_⟩
  intro a ha b hb c hc d hd
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hd
  by_contra! neg
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := distinct_of_four_neg neg
  have nij := fun eq=>ij (congrArg p eq)
  have nik := fun eq=>ik (congrArg p eq)
  have nil := fun eq=>il (congrArg p eq)
  have njk := fun eq=>jk (congrArg p eq)
  have njl := fun eq=>jl (congrArg p eq)
  have nkl := fun eq=>kl (congrArg p eq)
  apply neg.not_ge
  apply complete_pentad (rootFace hi hj hk nij nik njk) (rootFace hi hj hl nij nil njl)
    (rootFace hi hk hl nik nil nkl) (rootFace hj hk hl njk njl nkl)
  rw [defect_majority _ _ _ nij nik njk,defect_majority _ _ _ nij nil njl,
      defect_majority _ _ _ nik nil nkl,defect_majority _ _ _ njk njl nkl]
  exact majority_even ..

end E107InteriorRepairPattern
#print axioms E107InteriorRepairPattern.extend_six
#print axioms E107InteriorRepairPattern.four_nonnegative_iff
#print axioms E107InteriorRepairPattern.complete_pentad
#print axioms E107InteriorRepairPattern.majority_even
#print axioms E107InteriorRepairPattern.interior_heptagon
