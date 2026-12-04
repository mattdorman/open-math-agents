import ObliqueWall
import CriticalWallBlocks

/-! # The oblique-view criterion at a real critical wall

An intermediate observer must preserve the prescribed angular order through
the passage to a rational model. Strict angular comparisons hold on a common
open neighborhood, including when the observer is one of the endpoints.
-/

namespace E107ObliqueReplacement
open Finset Filter Topology SignType E107AdjacentHull E107MutationWall E107OppositeWallEdge
open E107RationalWall E107RealWallEdge E107EdgeChainChart E107ObliqueWall E107CriticalWallBlocks

/-- The all-rational geometric implication used in the reduction to real walls. -/
def GuardedBound : Prop := ∀ {a c : Point} {t : ℚ} {p : Fin 17 → Point},
  a ≠ c → 0 ≤ t → t ≤ 1 → GP (points p) → (∀ i, 0 < area a c (p i)) →
  (∀ i j, i < j → 0 < area (eye a c t) (p i) (p j)) →
  (∀ i j : Fin 17, i < j → j.val < 15 → 0 < area c (p i) (p j)) →
  (∀ i j : Fin 17, i < j → 2 ≤ i.val → 0 < area a (p i) (p j)) →
  (∃ f : Fin 4 ↪o Fin 17, let H := insert a (insert c (points (p ∘ f)))
     H.card = 6 ∧ E107AdjacentHull.Poly H ∧ Edge H a c) ∨
    ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (p ∘ f))

theorem guarded_bound_of_baek
    (baek : ∀ z : Fin 17 → Point, StrictMono (fun i => (z i).1) → GP (points z) →
      (∃ f : Fin 4 ↪o Fin 17, Turns (z ∘ f)) ∨ ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (z ∘ f))) :
    GuardedBound := @guarded_seventeen baek

private theorem open_order {Z : Type*} [TopologicalSpace Z] {n} {z : Z}
    (f : Fin n → Fin n → Z → ℝ) (cont : ∀ i j, Continuous (f i j))
    (positive : ∀ i j, i<j → 0 < f i j z) :
    ∀ᶠ w in 𝓝 z, ∀ i j, i<j → 0 < f i j w := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  by_cases ij : i<j
  · exact (continuousAt_const.eventually_lt (cont i j).continuousAt (positive i j ij)).mono
      (fun _ good _ => good)
  · exact Eventually.of_forall (fun _ h => (ij h).elim)

private theorem rational_eye {n} (u v : ℝ × ℝ) (p : Fin n → ℝ × ℝ) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (order : ∀ i j, i<j → 0 < det (eye u v t) (p i) (p j)) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ i j, i<j → 0 < det (eye u v (r : ℝ)) (p i) (p j) := by
  rcases lo.eq_or_lt with h | ht
  · exact ⟨0,by decide,by decide,by simpa [←h] using order⟩
  rcases hi.eq_or_lt with h | ht'
  · exact ⟨1,by decide,by decide,by simpa [h] using order⟩
  have cont (i j : Fin n) : Continuous (fun s : ℝ => det (eye u v s) (p i) (p j)) := by
    unfold det eye; fun_prop
  have near := open_order _ cont order
  have range : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhds ht ht'
  obtain ⟨r,inRange,agrees⟩ := Rat.denseRange_cast.mem_nhds (range.and near)
  exact ⟨r, Rat.cast_nonneg.mp inRange.1.le, by exact_mod_cast inRange.2.le,agrees⟩

def position {n} (x y : Fin n → ℝ) (i : Fin n) : ℝ × ℝ := (x i,y i)

/-- The conclusion is a new seven-set in the actual changed real drawing.
All seventeen witnesses are distinct from the moving label. -/
theorem real_of_guarded_bound (force : GuardedBound) {m} {a b c : Fin m}
    {x y : Fin m → ℝ} {v t : ℝ} (xorder : StrictMono x) (ab : a<b) (bc : b<c)
    (rise : y b<v) (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (pb : ∀ i, P i ≠ b) (lo : 0 ≤ t) (hi : t ≤ 1)
    (side : ∀ i, 0 < turn b false (x,y,v) c a (P i))
    (atD : ∀ i j, i<j → 0 < det (eye (position x y c) (position x y a) t)
      (position x y (P i)) (position x y (P j)))
    (first : ∀ i j : Fin 17, i<j → j.val<15 → 0 < turn b false (x,y,v) a (P i) (P j))
    (last : ∀ i j : Fin 17, i<j → 2 ≤ i.val → 0 < turn b false (x,y,v) c (P i) (P j))
    (critical : ∀ S : Finset (Fin m), S.card=7 → Polygon b (x,y,v) S → b ∈ S) :
    ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m)) ⊆ S ∧
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S := by
  obtain ⟨r,r0,r1,realOrder⟩ := rational_eye (position x y c) (position x y a) (position x y ∘ P) lo hi atD
  let G (z : Fin m → ℝ × ℝ) := ∀ i j, i<j → 0 < det (eye (z c) (z a) (r : ℝ)) (z (P i)) (z (P j))
  have near : ∀ᶠ z : Parameters m ℝ in 𝓝 (x,y,v), G (fun i => (z.1 i,z.2.1 i)) := by
    apply open_order (fun i j (z : Parameters m ℝ) =>
      det (eye (position z.1 z.2.1 c) (position z.1 z.2.1 a) (r : ℝ))
        (position z.1 z.2.1 (P i)) (position z.1 z.2.1 (P j))) _ realOrder
    intro i j
    unfold position det eye; fun_prop
  obtain ⟨p,q,angles,wall,signs,old,new⟩ := rational_model_near xorder ab bc rise positive single G near
  have rationalOrder (i j) (ij : i<j) : 0 < area (eye (p c) (p a) r) (p (P i)) (p (P j)) := by
    have h := angles i j ij
    dsimp [det,eye] at h
    dsimp [area,eye]
    exact_mod_cast h
  have pos {i j k} (h : 0 < turn b false (x,y,v) i j k) : 0 < area (p i) (p j) (p k) :=
    sign_eq_one_iff.mp ((signs i j k).symm.trans (sign_pos h))
  let X := points (p ∘ P)
  have sub : X ⊆ univ.map p := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_map_of_mem p (mem_univ (P i))
  have outside : p b ∉ X := by
    intro z
    obtain ⟨i,_,e⟩ := mem_image.mp z
    exact pb i (p.injective e)
  have gp : GP X := fun _ hu _ hv _ hw => wall.before _ (sub hu) _ (sub hv) _ (sub hw)
  have outcome := force (a:=p c) (c:=p a) (p:=p ∘ P) (p.injective.ne (ab.trans bc).ne') r0 r1 gp
    (fun i => pos (side i)) rationalOrder (fun i j ij h => pos (first i j ij h)) (fun i j ij h => pos (last i j ij h))
  have crit (S : Finset (Fin m)) (_ : S ⊆ univ) (hs : S.card=7) (hp : ConvexSet p S) :=
    critical S hs ((old S).mpr hp)
  suffices found : ∃ S ⊆ univ, S.card=7 ∧ ({a,b,c} : Finset (Fin m)) ⊆ S ∧ ConvexSet q S ∧ ¬ConvexSet p S by
    obtain ⟨S,_,size,inc,hq,hp⟩ := found
    exact ⟨S,size,inc,(new S).mpr hq,fun h => hp ((old S).mp h)⟩
  apply gained_at_wall wall (by decide : 4≤7) crit
  rcases outcome with ⟨f,size,poly,edge⟩ | ⟨f,poly⟩
  · apply Or.inl
    have inside := E107SkewWallBlocks.subpoints (p ∘ P) f
    refine ⟨_,insert_subset (mem_map_of_mem p (mem_univ c)) (insert_subset (mem_map_of_mem p (mem_univ a))
      (inside.trans sub)), ?_,size,poly,edge⟩
    simp [p.injective.ne bc.ne,p.injective.ne ab.ne',show p b ∉ points ((p ∘ P) ∘ f) from fun h => outside (inside h)]
  · have inside := E107SkewWallBlocks.subpoints (p ∘ P) f
    have angular := fun i j (ij : i<j) => rationalOrder (f i) (f j) (f.strictMono ij)
    exact Or.inr ⟨_,inside.trans sub,fun h => outside (inside h),E107ChainForcing.size_of_angular angular,poly⟩

#print axioms real_of_guarded_bound
#print axioms guarded_bound_of_baek
end E107ObliqueReplacement
