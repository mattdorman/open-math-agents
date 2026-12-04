import ObliqueReplacement
import AngularSeventeen

/-! # From the ordered 17-label alternative to the geometric wall

Two consecutive positive turns give a four-cup. A negative chain on seven
points is already convex. A negative six-chain and a positive turn between
the same two endpoints give a heptagon by the opposite-chord theorem.
-/

namespace E107SeventeenWallBridge
open Finset Filter E107AdjacentHull E107EdgeChainChart E107ObliqueWall E107ObliqueReplacement
open E107ChainForcing (Angular)

private theorem gp_with_observer {n} {d : Point} {p : Fin n → Point}
    (ang : Angular d p) (gp : GP (points p)) : GP (insert d (points p)) := by
  have pairs {u v : Point} (hu : u ∈ points p) (hv : v ∈ points p) (uv : u≠v) : area d u v ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rcases lt_or_gt_of_ne (show i≠j from fun eq => uv (congrArg p eq)) with h | h
    · exact (ang i j h).ne'
    · rw [show area d (p i) (p j) = -area d (p j) (p i) by unfold area; ring]
      exact neg_ne_zero.mpr (ang j i h).ne'
  intro u hu v hv w hw uv uw vw
  rcases mem_insert.mp hu with eq | hu
  · subst u
    exact pairs (mem_of_mem_insert_of_ne hv uv.symm) (mem_of_mem_insert_of_ne hw uw.symm) vw
  rcases mem_insert.mp hv with eq | hv
  · subst v
    rw [show area u d w = -area d u w by unfold area; ring]
    exact neg_ne_zero.mpr (pairs hu (mem_of_mem_insert_of_ne hw vw.symm) uw)
  rcases mem_insert.mp hw with eq | hw
  · subst w
    rw [show area u v d = area d u v by unfold area; ring]
    exact pairs hu hv uv
  exact gp _ hu _ hv _ hw uv uw vw

theorem angular_alternative {d : Point} {p : Fin 17 → Point}
    (ang : Angular d p) (gp : GP (points p)) :
    (∃ f : Fin 4 ↪o Fin 17, Turns (p ∘ f)) ∨ ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (p ∘ f)) := by
  let w (i j k : Fin 17) := 0 ≤ area (p i) (p j) (p k)
  have on_chain {n} (f : Fin n ↪o Fin 17) : Angular d (p ∘ f) := fun i j h => ang _ _ (f.strictMono h)
  have cap {n} (f : Fin (n+2) ↪o Fin 17) (steps : E107AngularSeventeen.Consecutive (fun i j k => ¬w i j k) f) :
      E107ChainForcing.StrictCap (p ∘ f) :=
    E107ChainForcing.cap_of_consecutive (on_chain f) (fun i => lt_of_not_ge (steps i))
  rcases E107AngularSeventeen.alternatives w with ⟨f,cup⟩ | ⟨f,down⟩ | ⟨f,m,down,lo,hi,up⟩
  · apply Or.inl
    refine ⟨f,(turns_iff_consecutive (on_chain f)).mpr ?_⟩
    intro i j k ij jk
    have : (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=3) := by omega
    rcases this with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact cup 0
    · exact cup 1
  · exact Or.inr ⟨f,E107ChainForcing.cap_poly (cap f down)⟩
  · have member (i : Fin 17) : p i ∈ points p := mem_image_of_mem p (mem_univ i)
    have inject := E107ChainForcing.inj_of_angular ang
    have ne := gp _ (member (f 0)) _ (member m) _ (member (f 5))
      (inject.ne lo.ne) (inject.ne (lo.trans hi).ne) (inject.ne hi.ne)
    obtain ⟨size,poly⟩ := E107ChainForcing.cap_with_three_cup (k:=4) ang (gp_with_observer ang gp)
      f f.strictMono m lo hi (lt_of_le_of_ne up ne.symm) (cap f down)
    let T := insert m (univ.image f)
    have imageT : T.image p = insert (p m) (points (p ∘ f)) := by
      simp [T,points,image_image,Function.comp_def]
    have count : T.card=7 := by
      rw [←card_image_of_injective T inject,imageT]
      exact size
    let e := T.orderEmbOfFin count
    have same : points (p ∘ e) = T.image p := by
      change univ.image (p ∘ T.orderEmbOfFin count) = _
      rw [← Finset.image_image,T.image_orderEmbOfFin_univ count]
    exact Or.inr ⟨e,same.symm ▸ imageT.symm ▸ poly⟩

/-- Put the observer above all of the finitely many secants to recover the
usual increasing-abscissa instance of the reflected four-cap theorem. -/
theorem ordinary_alternative (p : Fin 17 → Point)
    (order : StrictMono (fun i => (p i).1)) (gp : GP (points p)) :
    (∃ f : Fin 4 ↪o Fin 17, Turns (p ∘ f)) ∨ ∃ f : Fin 7 ↪o Fin 17, E107AdjacentHull.Poly (points (p ∘ f)) := by
  have together : ∀ᶠ h : ℚ in atTop, Angular (0,h) p := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases h : i<j
    · have dx := sub_pos.mpr (order h)
      filter_upwards [eventually_gt_atTop (((p i).2*(p j).1-(p i).1*(p j).2)/((p j).1-(p i).1))] with H high _
      have bound := (div_lt_iff₀ dx).mp high
      unfold area
      dsimp
      linarith only [bound]
    · exact Eventually.of_forall (fun _ ij => (h ij).elim)
  obtain ⟨h,ang⟩ := together.exists
  exact angular_alternative ang gp

theorem guarded : GuardedBound := guarded_bound_of_baek ordinary_alternative

open E107RationalWall E107RealWallEdge

/-- No external counting assumption is required for the real critical wall. -/
theorem real_oblique_replacement {m} {a b c : Fin m}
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
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S :=
  real_of_guarded_bound guarded xorder ab bc rise positive single P pb lo hi side atD first last critical

#print axioms real_oblique_replacement
#print axioms angular_alternative
#print axioms ordinary_alternative
#print axioms guarded
end E107SeventeenWallBridge
