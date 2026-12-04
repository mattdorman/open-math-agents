import SkewWallFan
import MissedWallFlank

/-! # A decreasing angular sequence between two flanks

The two endpoint orders disagree on every pair of twenty-one replacement-side
vertices. A flank extending each endpoint order turns the five-cup or five-cap
given by the classical cups-caps bound into a stationary heptagon.
-/
namespace E107FlankedWallChain
open Finset E107AdjacentHull E107EdgeChainChart E107SkewWallBlocks E107SkewWallFan
open E107ChainForcing (Angular StrictCap)
open scoped Classical

private theorem reverse_area (u v w : Point) : area w v u = -area u v w := by unfold area; ring

private theorem reversed_cap {n} {p : Fin n → Point} (cap : StrictCap p) :
    Turns (fun i : Fin n => p i.rev) := by
  intro i j k ij jk
  rw [reverse_area (p k.rev) (p j.rev) (p i.rev)]
  exact neg_nonneg.mpr ((cap _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)).le)

private theorem five_cup {h : Point} {p : Fin 5 → Point} (ang : Angular h p)
    (t1 : 0≤area (p 0) (p 1) (p 2)) (t2 : 0≤area (p 1) (p 2) (p 3))
    (t3 : 0≤area (p 2) (p 3) (p 4)) : Turns p := by
  apply (turns_iff_consecutive ang).mpr
  intro i j k ij jk
  have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) ∨ (i=2 ∧ j=3 ∧ k=4) := by omega
  rcases this with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> assumption

/-- A five-cup in either of two opposite angular orders. Split the labels
into starts of four-cups and the rest. One part has eleven points. -/
theorem five_in_either_order {u v : Point} {p : Fin 21 → Point}
    (forward : Angular u p) (back : ∀ i j, j < i → 0<area v (p i) (p j)) :
    (∃ f : Fin 5 → Fin 21, StrictMono f ∧ Turns (p ∘ f)) ∨
      ∃ f : Fin 5 → Fin 21, StrictAnti f ∧ Turns (p ∘ f) := by
  classical
  let starts : Finset (Fin 21) := univ.filter (fun i => ∃ j k l, i<j ∧ j<k ∧ k<l ∧
    0≤area (p i) (p j) (p k) ∧ 0≤area (p j) (p k) (p l))
  by_cases big : 11 ≤ startsᶜ.card
  · obtain ⟨t,ht⟩ : ∃ t : Fin 11 ↪o Fin 21, ∀ i, t i∈startsᶜ :=
      ⟨startsᶜ.orderEmbOfCardLe big,startsᶜ.orderEmbOfCardLe_mem big⟩
    obtain ⟨f,cup⟩ | ⟨f,cap⟩ := four_or_cap 1 (p:=p ∘ t) (fun i j ij => forward _ _ (t.strictMono ij))
    · let e : Fin 4 ↪o Fin 21 := f.trans t
      have out : e 0 ∉ starts := mem_compl.mp (ht (f 0))
      exact (out (mem_filter.mpr ⟨mem_univ _,e 1,e 2,e 3,e.strictMono (by decide : (0:Fin 4)<1),e.strictMono (by decide : (1:Fin 4)<2),
        e.strictMono (by decide : (2:Fin 4)<3),cup 0 1 2 rfl rfl,cup 1 2 3 rfl rfl⟩)).elim
    · exact Or.inr ⟨fun i => t (f i.rev),fun _ _ ij => t.strictMono (f.strictMono (Fin.rev_lt_rev.mpr ij)),
        reversed_cap (p:=(p ∘ t) ∘ f) cap⟩
  · have size : 11 ≤ starts.card := by rw [card_compl,Fintype.card_fin] at big; omega
    obtain ⟨t,ht⟩ : ∃ t : Fin 11 ↪o Fin 21, ∀ i, t i∈starts :=
      ⟨starts.orderEmbOfCardLe size,starts.orderEmbOfCardLe_mem size⟩
    let s (i : Fin 11) := t i.rev
    have anti : StrictAnti s := fun _ _ ij => t.strictMono (Fin.rev_lt_rev.mpr ij)
    obtain ⟨f,cup⟩ | ⟨f,cap⟩ := four_or_cap 1 (p:=p ∘ s) (fun i j ij => back _ _ (anti ij))
    · let e : Fin 4 → Fin 21 := fun i => s (f i)
      have decreasing : StrictAnti e := fun _ _ ij => anti (f.strictMono ij)
      let z := e 0
      let y := e 1
      have atStart : z∈starts := ht (f 0).rev
      obtain ⟨j,k,l,zj,jk,kl,h1,h2⟩ := (mem_filter.mp atStart).2
      have yz : y<z := decreasing (by decide : (0:Fin 4)<1)
      by_cases join : 0≤area (p y) (p z) (p j)
      · let m : Fin 5 → Fin 21 := ![y,z,j,k,l]
        have inc : StrictMono m := Fin.strictMono_iff_lt_succ.mpr (by
          intro i; fin_cases i <;> first | exact yz | exact zj | exact jk | exact kl)
        exact Or.inl ⟨m,inc,five_cup (fun i j h => forward _ _ (inc h)) join h1 h2⟩
      · let m : Fin 5 → Fin 21 := ![j,z,y,e 2,e 3]
        have dec : StrictAnti m := Fin.strictAnti_iff_succ_lt.mpr (by
          intro i; fin_cases i <;> first | exact zj | exact yz | exact decreasing (by decide : (1:Fin 4)<2)
                                                               | exact decreasing (by decide : (2:Fin 4)<3))
        have flipped : 0≤area (p j) (p z) (p y) := by
          rw [reverse_area (p y) (p z) (p j)]; exact neg_nonneg.mpr (lt_of_not_ge join).le
        exact Or.inr ⟨m,dec,five_cup (fun i j h => back _ _ (dec h)) flipped
          (cup 0 1 2 rfl rfl) (cup 1 2 3 rfl rfl)⟩
    · exact Or.inl ⟨fun i => s (f i.rev),fun _ _ ij => anti (f.strictMono (Fin.rev_lt_rev.mpr ij)),
        reversed_cap (p:=(p ∘ s) ∘ f) cap⟩

/-- A heptagon of the stationary points. The two possible supporting edges
are lu and vr; the moving label is unnecessary for this conclusion. -/
theorem flanked_twenty_one {l u v r : Point} {p : Fin 21 → Point}
    (lh : ∀ i, 0<area l u (p i)) (rh : ∀ i, 0<area v r (p i))
    (atL : Angular l p) (atU : Angular u p)
    (atV : ∀ i j, j < i → 0<area v (p i) (p j))
    (atR : ∀ i j, j < i → 0<area r (p i) (p j)) :
    ∃ H ⊆ insert l (insert u (insert v (insert r (points p)))),
      H.card=7 ∧ E107AdjacentHull.Poly H := by
  obtain ⟨f,inc,cup⟩ | ⟨f,dec,cup⟩ := five_in_either_order atU atV
  · have lu : l≠u := by rintro rfl; have := lh 0; simp [area] at this
    have small := subpoints p f
    refine ⟨insert l (insert u (points (p ∘ f))),insert_subset_insert l (insert_subset_insert u ?_),?_,?_⟩
    · exact small.trans ((subset_insert ..).trans (subset_insert ..))
    · exact card_with_edge lu (fun i => lh (f i)) (fun i j h => atL _ _ (inc h))
    · exact (polygon_iff_turns (fun i => lh (f i)) (fun i j h => atL _ _ (inc h))
        (fun i j h => atU _ _ (inc h))).mpr cup
  · have vr : v≠r := by rintro rfl; have := rh 0; simp [area] at this
    have sub := insert_subset_insert v (insert_subset_insert r (subpoints p f))
    refine ⟨insert v (insert r (points (p ∘ f))),sub.trans ((subset_insert ..).trans (subset_insert ..)),?_,?_⟩
    · exact card_with_edge vr (fun i => rh (f i)) (fun i j h => atV _ _ (dec h))
    · exact (polygon_iff_turns (fun i => rh (f i)) (fun i j h => atV _ _ (dec h))
        (fun i j h => atR _ _ (dec h))).mpr cup

/-- Coordinate version for two old-side points on opposite flanks of the
reversed replacement-side family. -/
theorem chart_flanked_twenty_one {u v o l r : Point} {p : Fin 21 → Point}
    (ho : 0<area u v o) (hp : ∀ i, 0<area u v (p i)) (hl : area u v l<0) (hr : area u v r<0)
    (xx : StrictMono (fun i => (chart u v o (p i)).1)) (yy : StrictAnti (fun i => (chart u v o (p i)).2))
    (sw : ∀ i, (chart u v o l).1<(chart u v o (p i)).1 ∧ (chart u v o l).2<(chart u v o (p i)).2)
    (ne : ∀ i, (chart u v o (p i)).1<(chart u v o r).1 ∧ (chart u v o (p i)).2<(chart u v o r).2) :
    ∃ H ⊆ insert l (insert u (insert v (insert r (points p)))),
      H.card=7 ∧ E107AdjacentHull.Poly H := by
  obtain ⟨lh,al,au⟩ := E107MissedWallFlank.southwest_flank ho hp hl xx yy sw
  obtain ⟨rh,av,ar⟩ := E107MissedWallFlank.northeast_flank ho hp hr xx yy ne
  exact flanked_twenty_one lh rh al au (fun _ _ h => av _ _ h) (fun _ _ h => ar _ _ h)

#print axioms five_in_either_order
#print axioms flanked_twenty_one
#print axioms chart_flanked_twenty_one
end E107FlankedWallChain
