import RealIntervalCoverage
import OldWallHexagon
import EdgeRepairFamily

/-! # Counting crossings with all thirteen opposite vertices

A disappearing heptagon supplies four specific vertices on the old side,
in a common angular order at the ends of the critical chord. The other
nine vertices may occur in arbitrary orders. A ray meeting at least
eleven of the thirteen reaches at least two of the compulsory four.
-/

namespace E107ArbitraryOldCoverage

open Finset SignType E107AdjacentHull E107EdgeChainChart E107RationalWall E107RealWallEdge
open E107OppositeWallEdge E107MutationWall E107RealIntervalCoverage

noncomputable section

/-- The stationary labels strictly opposite the seventeen replacement-side vertices. -/
def oldSide {m : ℕ} (a b c : Fin m) (D : Fin m → Fin m → Fin m → ℝ) : Finset (Fin m) := by
  classical exact (univ.erase b).filter fun j => D c a j < 0

/-- The opposite-side neighbors of one ray across the open anchor segment. -/
def neighbors {m : ℕ} (a b c : Fin m) (D : Fin m → Fin m → Fin m → ℝ)
    (i : Fin m) : Finset (Fin m) := by
  classical exact (oldSide a b c D).filter fun j => Reaches D c a i j

/-- Eleven of thirteen labels meet a fixed four in at least two places. -/
theorem two_from_eleven {α : Type*} [DecidableEq α] {A X : Finset α} (size : A.card=13)
    (Z : Fin 4 ↪ α) (ground : ∀ j, Z j∈A) (xs : X⊆A) (large : 11≤X.card) :
    ∃ j k : Fin 4, j<k ∧ Z j∈X ∧ Z k∈X := by
  let K := univ.map Z
  have ks : K ⊆ A := by intro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact ground j
  have four : K.card=4 := by simp [K]
  have small := card_le_card (union_subset ks xs)
  have total := card_inter_add_card_union K X
  have two : 1<(K∩X).card := by omega
  obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp two
  obtain ⟨j,_,rfl⟩ := mem_map.mp (mem_inter.mp hp).1
  obtain ⟨k,_,rfl⟩ := mem_map.mp (mem_inter.mp hq).1
  rcases lt_or_gt_of_ne (show j≠k from fun e => diff (congrArg Z e)) with h|h
  · exact ⟨j,k,h,(mem_inter.mp hp).2,(mem_inter.mp hq).2⟩
  · exact ⟨k,j,h,(mem_inter.mp hq).2,(mem_inter.mp hp).2⟩

/-- A heptagon containing the changing triple supplies an ordered old four.
The six vertices form a convex hexagon in the old drawing. -/
theorem compulsory_old_four {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    {S : Finset (Fin m)} (size : S.card=7) (inside : ({a,b,c}:Finset (Fin m))⊆S)
    (hept : Polygon b (x,y,v) S) :
    ∃ Z : Fin 4 ↪ Fin m,
      (∀ j, Z j∈oldSide a b c (turn b false (x,y,v))) ∧
      (∀ i j, i<j → 0<turn b false (x,y,v) c (Z i) (Z j)) ∧
      (∀ i j, i<j → 0<turn b false (x,y,v) a (Z i) (Z j)) ∧
      Polygon b (x,y,v) (insert a (insert c (univ.map Z))) := by
  classical
  obtain ⟨p,q,wall,signs,old,_⟩ := rational_model order ab bc rise positive single
  obtain ⟨K,ks,k4,below,poly⟩ :=
    E107OldWallHexagon.old_supported_hexagon wall (subset_univ S) size inside ((old _).mp hept)
  let M := insert (p a) (insert (p c) K)
  have pa : p a∉K := by
    intro h
    have bad := below _ h
    simp [area,mul_comm] at bad
  have pc : p c∉K := by
    intro h
    have bad := below _ h
    simp [area] at bad
  have kp : K⊆univ.map p := ks.trans (map_subset_map.mpr (erase_subset _ _))
  have ms : M⊆univ.map p := insert_subset (mem_map_of_mem p (mem_univ _))
    (insert_subset (mem_map_of_mem p (mem_univ _)) kp)
  have gp : GP M := fun _ h _ g _ l => wall.before _ (ms h) _ (ms g) _ (ms l)
  have base : Edge M (p a) (p c) := by
    refine ⟨by simp [M],by simp [M],p.injective.ne (ab.trans bc).ne,?_⟩
    intro z hz za zc
    have zz : z∈K := by simpa only [M,mem_insert,za,zc,false_or] using hz
    have flip : area (p a) (p c) z = -area (p c) (p a) z := by unfold area; ring
    rw [flip]
    exact neg_pos.mpr (below z zz)
  have kk : K⊆M := fun _ hk => mem_insert_of_mem (mem_insert_of_mem hk)
  obtain ⟨f,equal,frame⟩ := E107EdgeChainSplice.enumerate_polygon gp base kk pa pc k4
    (by simpa only [insert_comm (p c) (p a)] using poly)
  have fk i : f i∈K := equal ▸ mem_image_of_mem f (mem_univ i)
  have pre i : ∃ j : Fin m, j≠b ∧ p j=f i := by
    obtain ⟨j,hj,eq⟩ := mem_map.mp (ks (fk i))
    exact ⟨j,(mem_erase.mp hj).1,eq⟩
  choose z off eq using pre
  have inj : Function.Injective f := E107ChainForcing.inj_of_angular frame.atA
  let Z : Fin 4 ↪ Fin m := ⟨z,fun i j h => inj ((eq i).symm.trans ((congrArg p h).trans (eq j)))⟩
  have image : (univ.map Z).map p=K := by
    rw [map_map,Finset.map_eq_image,←equal]
    exact congrArg (fun g : Fin 4 → Point => univ.image g) (funext eq)
  have pos {i j k} (h : 0<area (p i) (p j) (p k)) :
      0<turn b false (x,y,v) i j k := sign_eq_one_iff.mp ((signs i j k).trans (sign_pos h))
  refine ⟨Z,fun j => mem_filter.mpr ⟨mem_erase.mpr ⟨off j,mem_univ _⟩,?_⟩,?_,?_,?_⟩
  · apply sign_eq_neg_one_iff.mp
    apply (signs c a (Z j)).trans
    exact sign_neg (eq j ▸ below _ (fk j))
  · intro i j ij
    apply pos
    change 0<area (p c) (p (z i)) (p (z j))
    rw [eq i,eq j]
    exact frame.atC _ _ ij
  · intro i j ij
    apply pos
    change 0<area (p a) (p (z i)) (p (z j))
    rw [eq i,eq j]
    exact frame.atA _ _ ij
  · apply (old _).mpr
    simpa only [ConvexSet,map_insert,image,insert_comm (p a) (p c)] using poly

/-- An existing seven survives or a seven appears at the moved endpoint. -/
def SurvivesOrGains {m : ℕ} (a b c : Fin m) (x y : Fin m → ℝ) (v : ℝ) : Prop :=
    (∃ S : Finset (Fin m), S.card=7 ∧ Polygon b (x,y,v) S ∧ Polygon b (x,height b true (x,y,v),v) S) ∨
    ∃ S : Finset (Fin m), S.card=7 ∧ ({a,b,c} : Finset (Fin m))⊆S ∧
      Polygon b (x,height b true (x,y,v),v) S ∧ ¬Polygon b (x,y,v) S

/-- Fifteen rays reaching eleven old labels suffice, with fourteen enough
when they avoid the discarded member of the angular swap. -/
theorem arbitrary_thirteen {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (P : Fin 17 → Fin m) (discard : Fin 17) (G : Finset (Fin 17))
    (size : 15≤G.card ∨ (14≤G.card ∧ discard∉G))
    (pb : ∀ i, P i≠b) (above : ∀ i, 0<turn b false (x,y,v) c a (P i))
    (pa : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (pc : ∀ i j, i≠discard → j≠discard → i<j → 0<turn b false (x,y,v) a (P i) (P j))
    (oldSize : (oldSide a b c (turn b false (x,y,v))).card=13)
    (cover : ∀ i∈G, 11≤(neighbors a b c (turn b false (x,y,v)) (P i)).card)
    (prior : ∃ S, S.card=7 ∧ Polygon b (x,y,v) S) :
    SurvivesOrGains a b c x y v := by
  classical
  obtain ⟨S,seven,old⟩ := prior
  by_cases contains : ({a,b,c} : Finset (Fin m))⊆S
  · obtain ⟨Z,ground,za,zc,_⟩ := compulsory_old_four order ab bc rise positive single seven contains old
    have atOld j := (mem_filter.mp (ground j))
    have hits (i) (hi : i∈G) := two_from_eleven oldSize Z ground (filter_subset _ _) (cover i hi)
    have result := real_four_coverage order ab bc rise positive single P Z discard G size pb
      (fun j => (mem_erase.mp (atOld j).1).1) above (fun j => (atOld j).2) pa pc za zc
      (fun i hi => by
        obtain ⟨j,k,jk,hj,hk⟩ := hits i hi
        exact ⟨j,k,jk,(mem_filter.mp hj).2,(mem_filter.mp hk).2⟩)
    rcases result with ⟨T,_,sz,was,still⟩|gained
    · exact Or.inl ⟨T,sz,was,still⟩
    · exact Or.inr gained
  · obtain ⟨p,q,wall,_,orig,next⟩ := rational_model order ab bc rise positive single
    exact Or.inl ⟨S,seven,old,(next S).mpr ((convex_unchanged wall.single (subset_univ S) contains).mp ((orig S).mp old))⟩

#print axioms two_from_eleven
#print axioms compulsory_old_four
#print axioms arbitrary_thirteen
end
end E107ArbitraryOldCoverage
