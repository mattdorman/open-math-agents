import EdgeChainChart
import EarDiagonal
import AcrossEdge

/-! # Convex polygons forced by competing angular chains

For every consecutive triple of a proposed long cap, a second angular
chain shares that triple and already has all its other turns positive or
zero. A nonnegative candidate turn completes a rooted polygon. Otherwise
the proposed cap is strictly concave and a point on the opposite side
of its endpoint chord completes a polygon without the observer.
-/

namespace E107ChainForcing
open Finset E107AdjacentHull E107EdgeChainChart
open scoped Classical

abbrev Angular {m : ℕ} (h : Point) (p : Fin m→Point) : Prop :=
  ∀i j, i < j → 0 < area h (p i) (p j)

def triple {k : ℕ} {α : Type*} (p : Fin (k+2)→α) (i : Fin k) : α×α×α :=
  (p i.castSucc.castSucc,p i.succ.castSucc,p i.succ.succ)

def turn {k : ℕ} (p : Fin (k+2)→Point) (i : Fin k) : ℚ :=
  area (p i.castSucc.castSucc) (p i.succ.castSucc) (p i.succ.succ)

/-- A candidate completion at one turn. The common ordered triple is
specified by its indices in the original angular chart. -/
structure Threat {k m : ℕ} (x : Fin m→Point) (p : Fin (k+2)→Fin m) (i : Fin k) where
  path : Fin (k+2)→Fin m
  order : StrictMono path
  missing : Fin k
  shared : triple path missing=triple p i
  others : ∀j, j≠missing → 0 ≤ turn (x ∘ path) j

def StrictCap {n : ℕ} (p : Fin n→Point) : Prop :=
  ∀i j k, i < j → j < k → area (p i) (p j) (p k) < 0

private theorem field_turn {k : ℕ} {p : Fin (k+2)→Point} {i j l : Fin (k+2)}
    (ij : j.val=i.val+1) (jl : l.val=j.val+1) :
    ∃ t : Fin k, turn p t=area (p i) (p j) (p l) := by
  let t : Fin k := ⟨i.val,by have := l.isLt; omega⟩
  refine ⟨t,?_⟩
  have a : t.castSucc.castSucc=i := Fin.ext rfl
  have b : t.succ.castSucc=j := Fin.ext (by change i.val+1=j.val; omega)
  have c : t.succ.succ=l := Fin.ext (by change i.val+1+1=l.val; omega)
  rw [turn,a,b,c]

private theorem neg_fill {h u v w z : Point}
    (uv : 0 < area h u v) (uw : 0 < area h u w) (vw : 0 < area h v w)
    (vz : 0 < area h v z) (wz : 0 < area h w z)
    (a : area u v w < 0) (b : area v w z < 0) :
    area u v z < 0 ∧ area u w z < 0 := by
  have left : area h v w*area u v z=area h v z*area u v w+area h u v*area v w z := by unfold area; ring
  have right : area h v w*area u w z=area h w z*area u v w+area h u w*area v w z := by unfold area; ring
  constructor
  · by_contra! bad
    exact (mul_nonneg vw.le bad).not_gt (left ▸ add_neg (mul_neg_of_pos_of_neg vz a) (mul_neg_of_pos_of_neg uv b))
  · by_contra! bad
    exact (mul_nonneg vw.le bad).not_gt (right ▸ add_neg (mul_neg_of_pos_of_neg wz a) (mul_neg_of_pos_of_neg uw b))

/-- Strictly negative consecutive turns propagate throughout an angular cap. -/
theorem cap_of_consecutive {k : ℕ} {h : Point} {p : Fin (k+2)→Point} (angular : Angular h p)
    (steps : ∀i,turn p i < 0) : StrictCap p := by
  intro i j l ij jl
  suffices ∀m, ∀i j l : Fin (k+2), l.val-i.val=m → i < j → j < l → area (p i) (p j) (p l) < 0 by
    exact this _ _ _ _ rfl ij jl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j l span ij jl
    have ijv : i.val < j.val := ij
    have jlv : j.val < l.val := jl
    by_cases left : j.val=i.val+1
    · by_cases right : l.val=j.val+1
      · obtain ⟨t,eq⟩ := field_turn (p:=p) left right
        exact eq ▸ steps t
      let w : Fin (k+2) := ⟨j.val+1,by omega⟩
      have jw : j < w := show j.val < j.val+1 by omega
      have wl : w < l := show j.val+1 < l.val by omega
      have first := ih (w.val-i.val) (by dsimp [w]; omega) i j w rfl ij jw
      have second := ih (l.val-j.val) (by omega) j w l rfl jw wl
      exact (neg_fill (angular _ _ ij) (angular _ _ (ij.trans jw)) (angular _ _ jw)
        (angular _ _ jl) (angular _ _ wl) first second).1
    · let w : Fin (k+2) := ⟨i.val+1,by omega⟩
      have iw : i < w := show i.val < i.val+1 by omega
      have wj : w < j := show i.val+1 < j.val by omega
      have first := ih (j.val-i.val) (by omega) i w j rfl iw wj
      have second := ih (l.val-w.val) (by dsimp [w]; omega) w j l rfl wj jl
      exact (neg_fill (angular _ _ iw) (angular _ _ ij) (angular _ _ wj)
        (angular _ _ (wj.trans jl)) (angular _ _ jl) first second).2

private theorem sorted_four {ι : Type*} [LinearOrder ι] (f : ι→Point)
    (all : ∀a b c d, a ≤ b → b ≤ c → c ≤ d → 0 ≤ four (f a) (f b) (f c) (f d))
    (a b c d : ι) : 0 ≤ four (f a) (f b) (f c) (f d) := by
  have last (w x y z : ι) (wx : w ≤ x) (xy : x ≤ y) : 0 ≤ four (f w) (f x) (f y) (f z) := by
    rcases le_total y z with yz|zy
    · exact all w x y z wx xy yz
    rcases le_total x z with xz|zx
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using all w x z y wx xz zy
    rcases le_total w z with wz|zw
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using all w z x y wz zx xy
    · simpa only [quad_swap12,quad_swap23,quad_swap34] using all z w x y zw wx xy
  wlog ab : a ≤ b generalizing a b
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using this b a (le_of_not_ge ab)
  rcases le_total b c with bc|cb
  · exact last a b c d ab bc
  rcases le_total a c with ac|ca
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using last a c b d ac cb
  · simpa only [quad_swap12,quad_swap23,quad_swap34] using last c a b d ca ab

private theorem points_poly {n : ℕ} {p : Fin n→Point}
    (good : ∀i j k l, i < j → j < k → k < l → 0 ≤ four (p i) (p j) (p k) (p l)) :
    E107AdjacentHull.Poly (points p) := by
  intro a ha b hb c hc d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hd
  apply sorted_four p _ i j k l
  intro w x y z wx xy yz
  rcases wx.eq_or_lt with rfl|wx
  · simp [four,area]
  rcases xy.eq_or_lt with rfl|xy
  · simp [four,area,mul_comm]
  rcases yz.eq_or_lt with rfl|yz
  · simp [four,area,mul_comm]
  exact good _ _ _ _ wx xy yz

private theorem pos_poly {n : ℕ} {p : Fin n→Point} (h : Turns p) : E107AdjacentHull.Poly (points p) := by
  intro a ha b hb c hc d hd
  apply points_poly (p:=p) _ a ha b hb c hc d hd
  intro i j k l ij jk kl
  exact mul_nonneg (mul_nonneg (mul_nonneg (h _ _ _ ij jk) (h _ _ _ ij (jk.trans kl)))
    (h _ _ _ (ij.trans jk) kl)) (h _ _ _ jk kl)

theorem cap_poly {n : ℕ} {p : Fin n→Point} (h : StrictCap p) : E107AdjacentHull.Poly (points p) := by
  apply points_poly
  intro i j k l ij jk kl
  have one := mul_pos_of_neg_of_neg (h _ _ _ ij jk) (h _ _ _ ij (jk.trans kl))
  have two := mul_pos_of_neg_of_neg (h _ _ _ (ij.trans jk) kl) (h _ _ _ jk kl)
  exact (show 0 < four (p i) (p j) (p k) (p l) by simpa only [four,mul_assoc] using mul_pos one two).le

private theorem cons_points {n : ℕ} (h : Point) (p : Fin n→Point) :
    points (Fin.cons h p)=insert h (points p) := by
  ext x
  simp only [points,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

theorem inj_of_angular {n : ℕ} {h : Point} {p : Fin n→Point} (angular : Angular h p) :
    Function.Injective p := by
  intro i j eq
  rcases lt_trichotomy i j with ij|same|ji
  · have pos := angular i j ij
    simp [eq,area,mul_comm] at pos
  · exact same
  · have pos := angular j i ji
    simp [eq,area,mul_comm] at pos

theorem size_of_angular {n : ℕ} {h : Point} {p : Fin n→Point} (angular : Angular h p) :
    (points p).card=n := by simp [points,card_image_of_injective _ (inj_of_angular angular)]

/-- A completed nonnegative angular chain gives an actual convex polygon
of one greater size through the observer. -/
theorem rooted_cup {k : ℕ} {h : Point} {p : Fin (k+2)→Point} (angular : Angular h p)
    (steps : ∀i, 0 ≤ turn p i) :
    (insert h (points p)).card=k+3 ∧ E107AdjacentHull.Poly (insert h (points p)) := by
  have whole := (turns_iff_consecutive angular).mpr (by
    intro i j l ij jl
    obtain ⟨t,eq⟩ := field_turn (p:=p) ij jl
    exact eq ▸ steps t)
  have fresh : h∉points p := by
    rintro hm
    obtain ⟨i,_,eq⟩ := mem_image.mp hm
    by_cases zero : i=0
    · have pos := angular 0 1 (by exact Fin.zero_lt_one)
      subst i
      rw [eq] at pos
      simp [area] at pos
    · have pos := angular 0 i (Fin.pos_iff_ne_zero.mpr zero)
      rw [eq] at pos
      simp [area,mul_comm] at pos
  refine ⟨by rw [card_insert_of_notMem fresh,size_of_angular angular],?_⟩
  rw [←cons_points]
  apply pos_poly
  intro i j l ij jl
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases l using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jl).elim |
      exact (angular _ _ jl).le | exact whole _ _ _ ij jl

private theorem image_sub {m n : ℕ} (x : Fin m→Point) (p : Fin n→Fin m) :
    points (x∘p)⊆points x := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact mem_image_of_mem x (mem_univ _)

private theorem completed_threat {k m : ℕ} {h : Point} {x : Fin m→Point}
    {p : Fin (k+2)→Fin m} {i : Fin k} (angular : Angular h x)
    (w : Threat x p i) (pos : 0 ≤ turn (x∘p) i) :
    (insert h (points (x∘w.path))).card=k+3 ∧ E107AdjacentHull.Poly (insert h (points (x∘w.path))) := by
  have equal := congrArg (fun a : Fin m × Fin m × Fin m => area (x a.1) (x a.2.1) (x a.2.2)) w.shared
  change turn (x∘w.path) w.missing=turn (x∘p) i at equal
  have missing : 0 ≤ turn (x∘w.path) w.missing := equal.symm ▸ pos
  have all (j : Fin k) : 0 ≤ turn (x∘w.path) j := by
    by_cases same : j=w.missing
    · exact same ▸ missing
    · exact w.others j same
  exact rooted_cup (fun i j ij => angular _ _ (w.order ij)) all

/-- A single positive completion suffices. If none occurs, all ordered
triples of the candidate cap have strictly negative orientation. -/
theorem threatened_chain_or_cap {k m : ℕ} {x : Fin m→Point} {h : Point}
    (angular : Angular h x) (p : Fin (k+2)→Fin m) (order : StrictMono p)
    (threats : ∀i, Nonempty (Threat x p i)) :
    (∃S⊆insert h (points x), h∈S ∧ S.card=k+3 ∧ E107AdjacentHull.Poly S) ∨ StrictCap (x∘p) := by
  by_cases neg : ∀i, turn (x∘p) i < 0
  · exact Or.inr (cap_of_consecutive (fun i j ij => angular _ _ (order ij)) neg)
  push Not at neg
  obtain ⟨i,pos⟩ := neg
  obtain ⟨w⟩ := threats i
  obtain ⟨size,poly⟩ := completed_threat angular w pos
  exact Or.inl ⟨_,insert_subset_insert h (image_sub x w.path),mem_insert_self ..,size,poly⟩


private theorem cycle (a b c : Point) : area a b c=area b c a := by unfold area; ring

/-- A cap of any size and a three-cup on the same two extreme rays form
a convex polygon. The added point may be anywhere strictly between those
rays. -/
theorem cap_with_three_cup {k m : ℕ} {h : Point} {x : Fin m→Point}
    (angular : Angular h x) (gp : GP (insert h (points x)))
    (p : Fin (k+2)→Fin m) (order : StrictMono p) (q : Fin m)
    (lo : p 0 < q) (hi : q < p (Fin.last (k+1)))
    (cup : 0 < area (x (p 0)) (x q) (x (p (Fin.last (k+1)))))
    (cap : StrictCap (x∘p)) :
    (insert (x q) (points (x∘p))).card=k+3 ∧ E107AdjacentHull.Poly (insert (x q) (points (x∘p))) := by
  classical
  let z : Fin (k+2) := Fin.last (k+1)
  let f := x∘p
  let a := f z
  let c := f 0
  let w := x q
  let O := points f
  let P := (O.erase a).erase c
  let M := insert h (insert w O)
  have oldAng : Angular h f := fun i j ij => angular _ _ (order ij)
  have inj := inj_of_angular oldAng
  have firstLast : (0 : Fin (k+2)) < z := show 0 < k+1 by omega
  have ac : a≠c := inj.ne firstLast.ne'
  have angAC : 0 < area h c a := oldAng _ _ firstLast
  have ah : a≠h := by intro eq; rw [eq] at angAC; simp [area,mul_comm] at angAC
  have hc : h≠c := by intro eq; rw [←eq] at angAC; simp [area] at angAC
  have avoidW (i : Fin (k+2)) : w≠f i := by
    intro eq
    have same : q=p i := inj_of_angular angular eq
    have low : (0 : Fin (k+2)) < i := order.lt_iff_lt.mp (same ▸ lo)
    have high : i < z := order.lt_iff_lt.mp (same ▸ hi)
    have bad := cap 0 i z low high
    exact bad.not_ge (by simpa only [Function.comp_apply,←same] using cup.le)
  have fresh : w∉O := by
    intro mem
    obtain ⟨i,_,eq⟩ := mem_image.mp mem
    exact avoidW i eq.symm
  have contains (i : Fin (k+2)) : f i∈O := mem_image_of_mem f (mem_univ i)
  have oldSub : O⊆M := fun _ hz => mem_insert_of_mem (mem_insert_of_mem hz)
  have am : a∈M := oldSub (contains z)
  have cm : c∈M := oldSub (contains 0)
  have wm : w∈M := mem_insert_of_mem (mem_insert_self ..)
  have sub : M⊆insert h (points x) :=
    insert_subset_insert h (insert_subset (mem_image_of_mem x (mem_univ q)) (image_sub x p))
  have gpM : GP M := fun u us v vs t ts => gp _ (sub us) _ (sub vs) _ (sub ts)
  have info {t} (ht : t∈P) : t≠c ∧ t≠a ∧ t∈O := by simpa only [P,mem_erase] using ht
  have pm : P⊆M := fun _ ht => oldSub (info ht).2.2
  have restore : insert a (insert c P)=O := by
    have inErase : c∈O.erase a := mem_erase.mpr ⟨ac.symm,contains 0⟩
    rw [show insert c P=O.erase a from insert_erase inErase,insert_erase (contains z)]
  have edgeA : Edge M a h := by
    refine ⟨am,mem_insert_self ..,ah,?_⟩
    intro t ht ta th
    rcases mem_insert.mp ht with eq|rest
    · exact (th eq).elim
    rcases mem_insert.mp rest with rfl|inside
    · rw [cycle]
      exact angular _ _ hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp inside
    rw [cycle]
    exact oldAng _ _ (lt_of_le_of_ne (Fin.le_last i) (fun eq => ta (congrArg f eq)))
  have edgeC : Edge M h c := by
    refine ⟨mem_insert_self ..,cm,hc,?_⟩
    intro t ht th tc
    rcases mem_insert.mp ht with eq|rest
    · exact (th eq).elim
    rcases mem_insert.mp rest with rfl|inside
    · exact angular _ _ lo
    obtain ⟨i,_,rfl⟩ := mem_image.mp inside
    exact oldAng _ _ (Fin.pos_iff_ne_zero.mpr (fun eq => tc (congrArg f eq)))
  have side (t) (ht : t∈P) : area a c w*area a c t < 0 := by
    obtain ⟨tc,ta,inside⟩ := info ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp inside
    have low := Fin.pos_iff_ne_zero.mpr (fun eq => tc (congrArg f eq))
    have high : i < z := lt_of_le_of_ne (Fin.le_last i) (fun eq => ta (congrArg f eq))
    rw [cycle a c w,cycle a c (f i)]
    exact mul_neg_of_pos_of_neg cup (cap 0 i z low high)
  have polygon := E107AcrossEdge.extend_across_edge gpM am cm wm pm ac (avoidW z) (avoidW 0)
    (fun hit => (info hit).2.1 rfl) (fun hit => (info hit).1 rfl) (fun hit => fresh (info hit).2.2)
    (restore ▸ cap_poly cap) side (fun t ht => (E107EarDiagonal.opposite_quad ac edgeA edgeC wm (pm ht) (side t ht)).le)
  rw [restore] at polygon
  refine ⟨?_,polygon⟩
  change (insert w O).card=k+3
  rw [card_insert_of_notMem fresh,size_of_angular oldAng]

/-- At arbitrary height n=k+3 the candidate paths need only their local
shared triples and known neighboring turns. The opposite three-cup then
forces a genuine n-point convex subset of the ambient configuration. -/
theorem threatened_chain_forces_polygon {k m : ℕ} {h : Point} {x : Fin m→Point}
    (angular : Angular h x) (gp : GP (insert h (points x)))
    (p : Fin (k+2)→Fin m) (order : StrictMono p) (q : Fin m)
    (lo : p 0 < q) (hi : q < p (Fin.last (k+1)))
    (cup : 0 < area (x (p 0)) (x q) (x (p (Fin.last (k+1)))))
    (threats : ∀i,Nonempty (Threat x p i)) :
    ∃S⊆insert h (points x), S.card=k+3 ∧ E107AdjacentHull.Poly S := by
  rcases threatened_chain_or_cap angular p order threats with ⟨S,sub,_,size,poly⟩|cap
  · exact ⟨S,sub,size,poly⟩
  obtain ⟨size,poly⟩ := cap_with_three_cup angular gp p order q lo hi cup cap
  exact ⟨_,(insert_subset (mem_image_of_mem x (mem_univ q)) (image_sub x p)).trans (subset_insert ..),size,poly⟩

/-- With a designated completion for each turn, one of those specific
rooted polygons works, or the cap with the specified point works. -/
theorem threatened_candidates {k m : ℕ} {h : Point} {x : Fin m→Point}
    (angular : Angular h x) (gp : GP (insert h (points x)))
    (p : Fin (k+2)→Fin m) (order : StrictMono p) (q : Fin m)
    (lo : p 0 < q) (hi : q < p (Fin.last (k+1)))
    (cup : 0 < area (x (p 0)) (x q) (x (p (Fin.last (k+1)))))
    (w : ∀i,Threat x p i) :
    (∃i, (insert h (points (x∘(w i).path))).card=k+3 ∧
      E107AdjacentHull.Poly (insert h (points (x∘(w i).path)))) ∨
    (insert (x q) (points (x∘p))).card=k+3 ∧ E107AdjacentHull.Poly (insert (x q) (points (x∘p))) := by
  by_cases neg : ∀i, turn (x∘p) i<0
  · exact Or.inr (cap_with_three_cup angular gp p order q lo hi cup
      (cap_of_consecutive (fun i j ij => angular _ _ (order ij)) neg))
  push Not at neg
  obtain ⟨i,pos⟩ := neg
  exact Or.inl ⟨i,completed_threat angular (w i) pos⟩

#print axioms threatened_candidates
#print axioms cap_poly
#print axioms inj_of_angular
#print axioms size_of_angular
#print axioms rooted_cup
#print axioms cap_of_consecutive
#print axioms threatened_chain_or_cap
#print axioms cap_with_three_cup
#print axioms threatened_chain_forces_polygon

end E107ChainForcing
