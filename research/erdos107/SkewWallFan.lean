import SkewWallBlocks

/-! # Shorter southeast blocks

The cups-caps recurrence with a fixed four-cup gives a five-cap on eleven
aligned labels and a six-cap on sixteen, unless an anchored hexagon already
exists. A pair or a single point in the southeast block completes seven.
-/
namespace E107SkewWallFan
open Finset SignType E107AdjacentHull E107EdgeChainChart E107WallEdgeChart E107SkewWallBlocks
open E107ChainForcing (Angular StrictCap)
open scoped Classical

/-- Every angular sequence of length n contains a four-cup or a k-cap. -/
def Bound (n k : ℕ) : Prop := ∀ {a : Point} {p : Fin n → Point}, Angular a p →
    (∃ e : Fin 4 ↪o Fin n, ConsecutiveTurns (p ∘ e)) ∨
      ∃ e : Fin k ↪o Fin n, StrictCap (p ∘ e)

private theorem cup_four {p : Fin 4 → Point} (first : 0≤area (p 0) (p 1) (p 2))
    (last : 0≤area (p 1) (p 2) (p 3)) : ConsecutiveTurns p := by
  intro i j k ij jk
  have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) := by omega
  rcases this with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> assumption

theorem four_four : Bound 7 4 := by
  intro a p ang
  obtain ⟨e,h⟩ := same_shift (fun i j k => 0≤area (p i) (p j) (p k))
  by_cases first : 0≤area (p (e 0)) (p (e 1)) (p (e 2))
  · exact Or.inl ⟨e,cup_four first (h.mp first)⟩
  · exact Or.inr ⟨e,E107ChainForcing.cap_of_consecutive (k:=2) (fun i j ij => ang _ _ (e.strictMono ij)) (by
      intro i; fin_cases i
      · exact lt_of_not_ge first
      · exact lt_of_not_ge (fun h' => first (h.mpr h')))⟩

private def appendMap {n k} (e : Fin (k+2) ↪o Fin n) (z : Fin n)
    (ez : e (Fin.last (k+1))<z) : Fin (k+3) ↪o Fin n := by
  let f (u : Fin (k+3)) := if h : u.val < k+2 then e ⟨u.val,h⟩ else z
  apply OrderEmbedding.ofStrictMono f
  intro u v uv
  have hu : u.val<k+2 := by omega
  by_cases hv : v.val<k+2
  · simp only [f,dif_pos hu,dif_pos hv]
    exact e.strictMono (show u.val < v.val from uv)
  · simp only [f,dif_pos hu,dif_neg hv]
    exact (e.monotone (Fin.le_last _)).trans_lt ez

private theorem increase_cap {n k} {p : Fin n → Point} {a : Point} (ang : Angular a p)
    (e : Fin (k+2) ↪o Fin n) (cap : StrictCap (p ∘ e)) (z : Fin n)
    (ez : e (Fin.last (k+1)) < z)
    (turn : area (p (e (Fin.last k).castSucc)) (p (e (Fin.last (k+1)))) (p z)<0) :
    StrictCap (p ∘ appendMap e z ez) := by
  let f := appendMap e z ez
  have pre (i : Fin (k+3)) (h : i.val<k+2) : f i=e ⟨i.val,h⟩ := by exact dif_pos h
  have post (i : Fin (k+3)) (h : ¬ i.val<k+2) : f i=z := by exact dif_neg h
  apply E107ChainForcing.cap_of_consecutive (k:=k+1) (fun i j h => ang _ _ (f.strictMono h))
  intro i
  let s := i.castSucc.castSucc
  let t := i.succ.castSucc
  let u := i.succ.succ
  change area (p (f s)) (p (f t)) (p (f u)) < 0
  have hs : s.val=i.val := rfl
  have ht : t.val=i.val+1 := rfl
  have hu : u.val=i.val+2 := rfl
  rw [pre s (by omega),pre t (by omega)]
  by_cases h : u.val<k+2
  · rw [pre u h]
    exact cap _ _ _ (show s.val<t.val by omega) (show t.val<u.val by omega)
  · rw [post u h]
    have es : (⟨s.val,by omega⟩ : Fin (k+2))=(Fin.last k).castSucc := Fin.ext (by change s.val=k; omega)
    have et : (⟨t.val,by omega⟩ : Fin (k+2))=Fin.last (k+1) := Fin.ext (by change t.val=k+1; omega)
    simpa only [es,et] using (show area (p (e (Fin.last k).castSucc)) (p (e (Fin.last (k+1)))) (p z)<0 from turn)

/-- Separate the labels which start a three-cup. A cap ending on one of
those labels either extends by a vertex of its three-cup or finishes a four-cup. -/
theorem four_cap_step {m k} (bound : Bound m (k+2)) : Bound (m+(k+2)) (k+3) := by
  intro a p ang
  classical
  let starts := univ.filter (fun i => ∃ j l, i<j ∧ j<l ∧ 0≤area (p i) (p j) (p l))
  by_cases many : k+3 ≤ startsᶜ.card
  · let e := startsᶜ.orderEmbOfCardLe many
    refine Or.inr ⟨e,?_⟩
    intro i j l ij jl
    apply lt_of_not_ge
    intro h
    exact (mem_compl.mp (startsᶜ.orderEmbOfCardLe_mem many i))
      (mem_filter.mpr ⟨mem_univ _,e j,e l,e.strictMono ij,e.strictMono jl,h⟩)
  · have sm : m ≤ starts.card := by
      rw [card_compl,Fintype.card_fin] at many
      omega
    let v := starts.orderEmbOfCardLe sm
    obtain ⟨f,cup⟩ | ⟨f,cap⟩ := bound (p:=p ∘ v) (fun i j ij => ang _ _ (v.strictMono ij))
    · exact Or.inl ⟨f.trans v,cup⟩
    · let e : Fin (k+2) ↪o Fin (m+(k+2)) := f.trans v
      let s := e (Fin.last k).castSucc
      let t := e (Fin.last (k+1))
      have st : s<t := e.strictMono (show (Fin.last k).castSucc<Fin.last (k+1) from Fin.castSucc_lt_last _)
      have tm : t∈starts := starts.orderEmbOfCardLe_mem sm _
      obtain ⟨j,l,tj,jl,up⟩ := (mem_filter.mp tm).2
      by_cases join : 0≤area (p s) (p t) (p j)
      · let g := fourMap s t j l st tj jl
        exact Or.inl ⟨g,cup_four (p:=p ∘ g) join up⟩
      · exact Or.inr ⟨appendMap e j tj,increase_cap ang e cap j tj (lt_of_not_ge join)⟩

/-- Angular form of the classical bound for a four-cup or a long cap. -/
theorem four_or_cap (k : ℕ) : Bound ((k+4).choose 2 + 1) (k+4) := by
  induction k with
  | zero => exact four_four
  | succ k ih =>
    have size : (k+5).choose 2+1 = (k+4).choose 2+1+(k+4) := by
      have pascal : (k+5).choose 2 = (k+4).choose 1 + (k+4).choose 2 := Nat.choose_succ_succ _ _
      rw [pascal,Nat.choose_one_right]; omega
    change Bound ((k+5).choose 2+1) (k+5)
    rw [size]
    exact four_cap_step (k := k+2) ih

/-- In two angular blocks, a four-cup on the first block gives a supporting
hexagon. The alternative is an inner polygon of the specified size. -/
def BlockForces (m r size : ℕ) : Prop := ∀ {a c : Point} {p : Fin m → Point} {q : Fin r → Point},
    a≠c → (∀ i, 0<area a c (p i)) → (∀ i, 0<area a c (q i)) →
    Angular a p → Angular c p → Angular a q → Angular c q →
    (∀ i j, 0<area a (p i) (q j)) → (∀ i j, 0<area c (q j) (p i)) →
    (∃ f : Fin 4 ↪o Fin m, let H := insert a (insert c (points (p ∘ f)))
      H.card=6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) ∨
    ∃ H ⊆ points p ∪ points q, H.card=size ∧ E107AdjacentHull.Poly H

/-- A block of at most two points is always a cup, so its full size adds
to the cap supplied by the northwest block. -/
theorem short_southeast_block {k r : ℕ} (small : r≤2) :
    BlockForces ((k+4).choose 2+1) r (k+4+r) := by
  intro a c p q ac hp hq ap cp aq cq left right
  obtain ⟨f,cup⟩ | ⟨f,cap⟩ := four_or_cap k ap
  · exact Or.inl ⟨f,supported ac (fun i => hp (f i)) (fun i j h => ap _ _ (f.strictMono h))
      (fun i j h => cp _ _ (f.strictMono h)) cup⟩
  · let u := p ∘ f
    have au : Angular a u := fun i j h => ap _ _ (f.strictMono h)
    have cu : Angular c u := fun i j h => cp _ _ (f.strictMono h)
    have hu i : 0<area a c (u i) := hp (f i)
    obtain ⟨ppq,pqq⟩ := skew_mixed_signs (hu 0) hu hq au cu aq cq
      (fun i j => left (f i) j) (fun i j => right (f i) j)
    have dis : Disjoint (points u) (points q) := by
      apply disjoint_left.mpr
      intro z hiz hjz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hiz
      obtain ⟨j,_,eq⟩ := mem_image.mp hjz
      have pos := left (f i) j
      change q j=p (f i) at eq
      simp [eq,area,mul_comm] at pos
    refine Or.inr ⟨points u ∪ points q,union_subset_union (subpoints p f) Subset.rfl,?_,
      cap_cup_union cap (fun i j l ij jl => by omega) ppq pqq⟩
    rw [card_union_of_disjoint dis,points_card (angular_inj au),points_card (angular_inj aq)]

/-- Eleven aligned points and a southeast pair force the wall alternative. -/
theorem eleven_by_two : BlockForces 11 2 7 := @short_southeast_block 1 2 (by decide)

/-- Sixteen aligned points and one southeast point force the wall alternative. -/
theorem sixteen_by_one : BlockForces 16 1 7 := @short_southeast_block 2 1 (by decide)

#print axioms four_cap_step
#print axioms four_or_cap
#print axioms short_southeast_block
#print axioms eleven_by_two
#print axioms sixteen_by_one
end E107SkewWallFan
