import EarDiagonal
import OneSideRepair
import AcrossEdge

/-! # A common polygon at two hull vertices

If a chord between two supported vertices separates the ambient points and
both endpoints individually extend the same polygon, one obtains a polygon
larger by two, containing both endpoints. At most one old point is replaced.
Consequently a pair of individual hull extenders of a pentagon must itself be
a supporting edge in any heptagon-free configuration.
-/

namespace E107HullExtensions
open Finset E107AdjacentHull E107HullChord
open scoped Classical

private theorem swap (a c z : Point) : area c a z = -area a c z := by unfold area; ring

/-- The full union is convex, or a point on the other side of the chord
replaces a single old vertex to make the larger polygon. -/
theorem chord_alternative {M P : Finset Point} {a c l r : Point}
    (gp : GP M) (ps : P⊆M) (old : P.Nonempty) (ac : a≠c)
    (sa : Supported M a) (sc : Supported M c) (ap : a∉P) (cp : c∉P)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (lm : l∈M) (low : area a c l<0) (rm : r∈M) (high : 0<area a c r) :
    E107AdjacentHull.Poly (insert a (insert c P)) ∨
      ∃p∈P, ∃w∈({l,r}:Finset Point), w∉insert a (insert c P) ∧
        E107AdjacentHull.Poly (insert w (insert a (insert c (P.erase p)))) := by
  classical
  have am:=supported_mem sa
  have cm:=supported_mem sc
  have fresh {z : Point} (hz : z∈P) : a≠z ∧ c≠z := ⟨fun e=>ap (e ▸ hz),fun e=>cp (e ▸ hz)⟩
  have nz {z : Point} (hz : z∈P) := gp _ am _ cm _ (ps hz) ac (fresh hz).1 (fresh hz).2
  have inside : insert a (insert c P)⊆M := insert_subset am (insert_subset cm ps)
  have localGP : GP (insert a (insert c P)) :=
    fun _ hi _ hj _ hk=>gp _ (inside hi) _ (inside hj) _ (inside hk)
  have finish (w p : Point) (hp : p∈P) (wm : w∈M) (chosen : w∈({l,r}:Finset Point))
      (height : area a c w≠0) (side : ∀x∈P,area a c w*area a c x<0)
      (rest : E107AdjacentHull.Poly (insert a (insert c (P.erase p)))) :
      ∃p∈P,∃w∈({l,r}:Finset Point), w∉insert a (insert c P) ∧
        E107AdjacentHull.Poly (insert w (insert a (insert c (P.erase p)))) := by
    have wa : w≠a := by rintro rfl; exact height (by unfold area; ring)
    have wc : w≠c := by rintro rfl; exact height (by unfold area; ring)
    have wp : w∉P := fun hw=>(mul_self_nonneg _).not_gt (side w hw)
    have sub := erase_subset p P
    refine ⟨p,hp,w,chosen,by simp [wa,wc,wp],?_⟩
    exact E107AcrossEdge.extend_across_edge gp am cm wm (sub.trans ps) ac wa wc
      (fun h=>ap (sub h)) (fun h=>cp (sub h)) (fun h=>wp (sub h)) rest
      (fun x hx=>side x (sub hx))
      (fun x hx=>(E107HullChord.opposite_quad ac sa sc wm (ps (sub hx)) (side x (sub hx))).le)
  by_cases lo : ∃x∈P,area a c x<0
  · by_cases hi : ∃x∈P,0<area a c x
    · exact Or.inl (E107EarDiagonal.straddling_chord gp ps ac sa sc ap cp oneA oneC lo hi)
    have negative (x : Point) (hx : x∈P) : area a c x<0 :=
      lt_of_le_of_ne (le_of_not_gt (fun h=>hi ⟨x,hx,h⟩)) (nz hx)
    have positive (x : Point) (hx : x∈P) : 0<area c a x := by
      rw [swap]; exact neg_pos.mpr (negative x hx)
    obtain ⟨p,hp,minimum⟩:=P.exists_min_image (area c a) old
    have gprev : GP (insert c (insert a P)) := insert_comm a c P ▸ localGP
    have rest := E107OneSideRepair.erase_minimizer gprev ac.symm cp ap positive oneC oneA hp minimum
    rw [insert_comm c a] at rest
    exact Or.inr (finish r p hp rm (by simp) high.ne'
      (fun x hx=>mul_neg_of_pos_of_neg high (negative x hx)) rest)
  · have positive (x : Point) (hx : x∈P) : 0<area a c x :=
      lt_of_le_of_ne (le_of_not_gt (fun h=>lo ⟨x,hx,h⟩)) (nz hx).symm
    obtain ⟨p,hp,minimum⟩:=P.exists_min_image (area a c) old
    exact Or.inr (finish l p hp lm (by simp) low.ne
      (fun x hx=>mul_neg_of_neg_of_pos low (positive x hx))
      (E107OneSideRepair.erase_minimizer localGP ac ap cp positive oneA oneC hp minimum))

/-- A separating hull chord produces a polygon of the full target size.
The result contains both hull endpoints and keeps all but at most one old point. -/
theorem chord_extension {M P : Finset Point} {a c l r : Point}
    (gp : GP M) (ps : P⊆M) (old : P.Nonempty) (ac : a≠c)
    (sa : Supported M a) (sc : Supported M c) (ap : a∉P) (cp : c∉P)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (lm : l∈M) (low : area a c l<0) (rm : r∈M) (high : 0<area a c r) :
    ∃H⊆M, a∈H ∧ c∈H ∧ H.card=P.card+2 ∧ (P\H).card≤1 ∧ E107AdjacentHull.Poly H := by
  classical
  have am:=supported_mem sa
  have cm:=supported_mem sc
  rcases chord_alternative gp ps old ac sa sc ap cp oneA oneC lm low rm high with full|changeOne
  · refine ⟨insert a (insert c P),insert_subset am (insert_subset cm ps),mem_insert_self ..,
      mem_insert_of_mem (mem_insert_self ..),?_,?_,full⟩
    · simp [ac,ap,cp]
    · have sub : P⊆insert a (insert c P) := fun _ h=>mem_insert_of_mem (mem_insert_of_mem h)
      simp [sdiff_eq_empty_iff_subset.mpr sub]
  · obtain ⟨p,hp,w,hchoice,away,poly⟩:=changeOne
    have wm : w∈M := by
      rcases (show w=l ∨ w=r by simpa using hchoice) with h|h
      exacts [h ▸ lm,h ▸ rm]
    let H := insert w (insert a (insert c (P.erase p)))
    have sub := erase_subset p P
    have pop := card_erase_of_mem hp
    refine ⟨H,insert_subset wm (insert_subset am (insert_subset cm (sub.trans ps))),
      mem_insert_of_mem (mem_insert_self ..),mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..)),?_,?_,poly⟩
    · have small : insert a (insert c (P.erase p)) ⊆ insert a (insert c P) :=
        insert_subset_insert _ (insert_subset_insert _ sub)
      rw [show H=insert w (insert a (insert c (P.erase p))) by rfl,
        card_insert_of_notMem (fun h=>away (small h)),
        card_insert_of_notMem (by simp [ac,show a∉P.erase p from fun h=>ap (sub h)]),
        card_insert_of_notMem (fun h=>cp (sub h)),pop]
      have := card_pos.mpr old
      omega
    · have lost : P\H ⊆ {p} := by
        intro x hx
        obtain ⟨oldX,missing⟩:=mem_sdiff.mp hx
        apply mem_singleton.mpr
        by_contra xp
        exact missing (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨xp,oldX⟩))))
      simpa using card_le_card lost

/-- In an avoiding configuration, two distinct supported vertices that
individually extend the same polygon have to be joined by a supporting edge. -/
theorem extenders_share_edge {M P : Finset Point} {a c : Point}
    (gp : GP M) (ps : P⊆M) (old : P.Nonempty) (ac : a≠c)
    (sa : Supported M a) (sc : Supported M c) (ap : a∉P) (cp : c∉P)
    (oneA : E107AdjacentHull.Poly (insert a P)) (oneC : E107AdjacentHull.Poly (insert c P))
    (avoid : ¬∃H⊆M,H.card=P.card+2 ∧ E107AdjacentHull.Poly H) :
    Edge M a c ∨ Edge M c a := by
  have am:=supported_mem sa
  have cm:=supported_mem sc
  by_cases lo : ∃l∈M,area a c l<0
  · obtain ⟨l,lm,low⟩:=lo
    right
    refine ⟨cm,am,ac.symm,?_⟩
    intro r rm rc ra
    have nz := gp _ am _ cm _ rm ac ra.symm rc.symm
    rw [swap]
    apply neg_pos.mpr
    refine lt_of_le_of_ne (le_of_not_gt ?_) nz
    intro high
    obtain ⟨H,hm,_,_,sz,_,poly⟩:=chord_extension gp ps old ac sa sc ap cp oneA oneC lm low rm high
    exact avoid ⟨H,hm,sz,poly⟩
  · left
    refine ⟨am,cm,ac,?_⟩
    intro x xm xa xc
    exact lt_of_le_of_ne (le_of_not_gt (fun h=>lo ⟨x,xm,h⟩))
      (gp _ am _ cm _ xm ac xa.symm xc.symm).symm

/-- At the outer corners of the registered nontriangular heptagon case, a
single shared pentagon forces a convex heptagon through both outer corners. -/
theorem outer_corners_heptagon {M P : Finset Point} {a b c z : Point}
    (gp : GP M) (ps : P⊆M) (five : P.card=5) (ac : a≠c) (ab : Edge M a b) (bc : Edge M b c)
    (ap : a∉P) (cp : c∉P) (oneA : E107AdjacentHull.Poly (insert a P))
    (oneC : E107AdjacentHull.Poly (insert c P)) (zm : z∈M) (outside : area c a z<0) :
    ∃H⊆M,a∈H ∧ c∈H ∧ H.card=7 ∧ (P\H).card≤1 ∧ E107AdjacentHull.Poly H := by
  have abc:=ab.2.2.2 c bc.2.1 ac.symm bc.2.2.1.symm
  have low : area a c b<0 := by rw [show area a c b= -area a b c by unfold area;ring]; linarith
  have high : 0<area a c z := by rw [swap] at outside; linarith
  simpa only [five] using chord_extension gp ps (card_pos.mp (by omega)) ac
    ⟨b,Or.inl ab⟩ ⟨b,Or.inr bc⟩ ap cp oneA oneC ab.2.1 low zm high

#print axioms chord_alternative
#print axioms chord_extension
#print axioms extenders_share_edge
#print axioms outer_corners_heptagon
end E107HullExtensions
