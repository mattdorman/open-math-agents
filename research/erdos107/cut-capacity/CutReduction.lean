import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1

/-!
Reduce the general upper-bound step to the mixed Erdős–Tuza–Valtr bound
on ordered sets which admit no homogeneous cut. At such a cut all points
of L precede all points of R. The sign of a mixed triple may depend on
which block supplies two of its points. All four sign combinations are
allowed, and different cuts may use different combinations.

With h the largest allowed polygon size, let a and c bound the cap and cup
lengths. The weight is the number of binary words of length
min (h-1) (a+c-2) with at most a-1 zeroes and c-1 ones. The first three
steps concern binomial arithmetic, joins of chains and the classical
cup–cap range. The fourth is a deletion problem on an irreducible set
of exactly one point above the proposed mixed bound.

The weight comes from Erdős, Tuza and Valtr, Ramsey-remainder (1996),
https://doi.org/10.1006/eujc.1996.0045. For split polygons and decomposable
configurations see Baek and Balko, SoCG 2025, https://doi.org/10.4230/LIPIcs.SoCG.2025.13.
-/

open Finset

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1

/-- The truncated binomial weight absorbs the sum of the two child bounds. -/
def H1 : Prop := ∀ h : ℕ, 6 ≤ h →
  let w (a c : ℕ) := let d := min (h-1) (a+c-2)
                      ∑ j ∈ Ico (d+1-a) c, d.choose j
  w h h = 2^(h-1) ∧
  ∀ (cap : Bool → ℕ) (s t : Bool) (u v : ℕ),
    (∀ z, 2 ≤ cap z ∧ cap z ≤ h) →
    0 < u → 0 < v → u < cap s → v < cap t → u+v ≤ h → (s=t → u+v ≤ cap s) →
    let left z := if z=s then u else cap z
    let right z := if z=t then v else cap z
    w (left false) (left true) + w (right false) (right true) ≤ w (cap false) (cap true)

/-- A chain of the appropriate color on each side of a cut gives a polygon.
With matching colors their union is a chain. Each chain can also be extended
by a single point of the opposite block. -/
def H2 : Prop := ∀ (m : ℕ) (col : Fin m → Fin m → Fin m → Bool),
  let poly (T : Finset (Fin m)) := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
    a<b → b<c → c<d → col a b c=col a b d ∧ col a c d=col b c d
  let chain (s : Bool) (T : Finset (Fin m)) := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    a<b → b<c → col a b c=s
  ∀ (h : ℕ) (L R : Finset (Fin m)) (s t : Bool) (cap : Bool → ℕ),
    L.Nonempty → R.Nonempty →
    (∀ a ∈ L, ∀ b ∈ R, a<b) →
    (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ R, a<b → col a b c=s) →
    (∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R, b<c → col a b c=t) →
    (∀ T ⊆ L ∪ R, poly T → T.card ≤ h) →
    (∀ z, ∀ T ⊆ L ∪ R, chain z T → T.card ≤ cap z) →
    (∀ z, 2 ≤ cap z) ∧ ∃ u v : ℕ,
      0<u ∧ 0<v ∧ u<cap s ∧ v<cap t ∧ u+v≤h ∧ (s=t → u+v≤cap s) ∧
      (∀ T ⊆ L, chain s T → T.card ≤ u) ∧ (∀ T ⊆ R, chain t T → T.card ≤ v)

/-- In the first two diagonals of the truncated sum, and below them, the
ordinary cup–cap theorem already gives the weight. -/
def H3 : Prop := ∀ (h m : ℕ), 6 ≤ h → ∀ (col : Fin m → Fin m → Fin m → Bool),
  (∃ x y : Fin m → ℤ, StrictMono x ∧ ∀ i j k, i<j → j<k →
    let d := (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
    d≠0 ∧ col i j k=decide (0<d)) →
  let chain (s : Bool) (T : Finset (Fin m)) := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    a<b → b<c → col a b c=s
  ∀ (S : Finset (Fin m)) (cap : Bool → ℕ), (∀ z, 0 < cap z ∧ cap z ≤ h) →
    cap false + cap true ≤ h+2 →
    (∀ z, ∀ T ⊆ S, chain z T → T.card ≤ cap z) →
    let d := min (h-1) (cap false+cap true-2)
    S.card ≤ ∑ j ∈ Ico (d+1-cap false) (cap true), d.choose j

/-- At one point above the mixed bound, hit every longest chain of one
color at a cost no greater than the decrease in the weight. The retained
subset then violates the smaller bound. -/
def H4 : Prop := ∀ (h m : ℕ), 6 ≤ h → ∀ (col : Fin m → Fin m → Fin m → Bool),
  (∃ x y : Fin m → ℤ, StrictMono x ∧ ∀ i j k, i<j → j<k →
    let d := (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
    d≠0 ∧ col i j k=decide (0<d)) →
  let poly (T : Finset (Fin m)) := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
    a<b → b<c → c<d → col a b c=col a b d ∧ col a c d=col b c d
  let chain (s : Bool) (T : Finset (Fin m)) := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    a<b → b<c → col a b c=s
  let w (a c : ℕ) := let d := min (h-1) (a+c-2)
                      ∑ j ∈ Ico (d+1-a) c, d.choose j
  ∀ (S : Finset (Fin m)) (cap : Bool → ℕ),
    (∀ z, 0 < cap z ∧ cap z ≤ h) →
    h+3 ≤ cap false + cap true → S.card = w (cap false) (cap true)+1 →
    (∀ U ⊆ S, U.card=2^(h-2)+1 → ∃ T ⊆ U, T.card=h ∧ poly T) →
    (∀ T ⊆ S, poly T → T.card ≤ h) →
    (∀ z, ∀ T ⊆ S, chain z T → T.card ≤ cap z) →
    (¬∃ (L R : Finset (Fin m)) (s t : Bool), L.Nonempty ∧ R.Nonempty ∧ S=L∪R ∧
      (∀ a ∈ L, ∀ b ∈ R, a<b) ∧
      (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ R, a<b → col a b c=s) ∧
      (∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R, b<c → col a b c=t)) →
    ∃ z : Bool, ∃ T ⊂ S, (∀ U ⊆ T, chain z U → U.card < cap z) ∧
      (if z then w (cap false) (cap true-1) else w (cap false-1) (cap true)) < T.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  intro arithmetic geometry classicalBound deletion n hn N col polygon _ coords previous
  classical
  let h := n-1
  have h6 : 6 ≤ h := by dsimp [h]; omega
  let w (a c : ℕ) := let d := min (h-1) (a+c-2)
                      ∑ j ∈ Ico (d+1-a) c, d.choose j
  let chain (s : Bool) (T : Finset (Fin N)) := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    a<b → b<c → col a b c=s
  let cut (S L R : Finset (Fin N)) (s t : Bool) := L.Nonempty ∧ R.Nonempty ∧ S=L∪R ∧
    (∀ a ∈ L, ∀ b ∈ R, a<b) ∧
    (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ R, a<b → col a b c=s) ∧
    (∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R, b<c → col a b c=t)
  obtain ⟨square, add⟩ := arithmetic h h6
  by_contra noPolygon
  have bound (T : Finset (Fin N)) (ht : polygon T) : T.card ≤ h := by
    by_contra! large
    have enough : n ≤ T.card := by dsimp [h] at large; omega
    obtain ⟨U, sub, size⟩ := T.exists_subset_card_eq enough
    apply noPolygon
    exact ⟨U, size, fun a ha b hb c hc d hd =>
      ht a (sub ha) b (sub hb) c (sub hc) d (sub hd)⟩
  have bound_all (S : Finset (Fin N)) : ∀ cap : Bool → ℕ,
      (∀ z, 0 < cap z ∧ cap z ≤ h) →
      (∀ z, ∀ T ⊆ S, chain z T → T.card ≤ cap z) →
      S.card ≤ w (cap false) (cap true) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro cap valid caps
      by_cases split : ∃ L R s t, cut S L R s t
      · obtain ⟨L,R,s,t,hL,hR,union,before,twoL,twoR⟩ := split
        have disj : Disjoint L R := by
          apply disjoint_left.mpr
          intro x hx hy
          exact (lt_irrefl _) (before x hx x hy)
        have count : S.card = L.card + R.card := by
          rw [union, card_union_of_disjoint disj]
        have ls : L ⊆ S := union ▸ subset_union_left
        have rs : R ⊆ S := union ▸ subset_union_right
        have ltL : L ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨ls, fun eq => by
          have := congrArg Finset.card eq
          have := card_pos.mpr hR
          omega⟩
        have ltR : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨rs, fun eq => by
          have := congrArg Finset.card eq
          have := card_pos.mpr hL
          omega⟩
        obtain ⟨two,u,v,hu,hv,us,vt,uv,same,cu,cv⟩ :=
          geometry N col h L R s t cap hL hR before twoL twoR
            (fun T _ => bound T) (union ▸ caps)
        let child (side : Bool) (value : ℕ) (z : Bool) := if z=side then value else cap z
        have child_valid (side : Bool) (v : ℕ) (hv : 0<v) (hvc : v<cap side) :
            ∀ z, 0 < child side v z ∧ child side v z ≤ h := by
          intro z
          by_cases hz : z=side
          · simpa [child,hz] using And.intro hv (hvc.le.trans (valid side).2)
          · simpa [child,hz] using valid z
        have child_bound (B : Finset (Fin N)) (sub : B ⊆ S) (side : Bool) (v : ℕ)
            (setCap : ∀ T ⊆ B, chain side T → T.card ≤ v) :
            ∀ z, ∀ T ⊆ B, chain z T → T.card ≤ child side v z := by
          intro z T inside hc
          by_cases hz : z=side
          · subst z
            simpa [child] using setCap T inside hc
          · simpa [child,hz] using caps z T (inside.trans sub) hc
        have left := ih L ltL (child s u) (child_valid s u hu us) (child_bound L ls s u cu)
        have right := ih R ltR (child t v) (child_valid t v hv vt) (child_bound R rs t v cv)
        rw [count]
        exact (Nat.add_le_add left right).trans
          (add cap s t u v (fun z => ⟨two z,(valid z).2⟩) hu hv us vt uv same)
      · by_cases low : cap false + cap true ≤ h+2
        · exact classicalBound h N h6 col coords S cap valid low caps
        by_contra! bad
        have nonempty : S.Nonempty := card_pos.mp (by omega)
        obtain ⟨p,hp⟩ := nonempty
        have small := ih (S.erase p) (erase_ssubset hp) cap valid
          (fun z T ht => caps z T (ht.trans (erase_subset p S)))
        rw [card_erase_of_mem hp] at small
        have size : S.card = w (cap false) (cap true)+1 := by omega
        have prev (U : Finset (Fin N)) (_ : U ⊆ S) (sz : U.card=2^(h-2)+1) :
            ∃ T ⊆ U, T.card=h ∧ polygon T := by
          apply previous U
          simpa only [h, show n-1-2 = n-3 by omega] using sz
        obtain ⟨z,T,proper,less,big⟩ := deletion h N h6 col coords S cap valid
          (by omega) size prev (fun U _ => bound U) caps split
        let nextCap (b : Bool) := if b=z then cap b-1 else cap b
        have largeCap (b : Bool) : 2 ≤ cap b := by
          have := (valid true).2
          have := (valid false).2
          cases b <;> omega
        have nextValid (b : Bool) : 0 < nextCap b ∧ nextCap b ≤ h := by
          dsimp [nextCap]
          split
          · have := largeCap b
            have := (valid b).2
            omega
          · exact valid b
        have nextBounds (b : Bool) (U : Finset (Fin N)) (sub : U ⊆ T) (ch : chain b U) :
            U.card ≤ nextCap b := by
          by_cases eq : b=z
          · subst b
            have := less U sub ch
            simpa [nextCap] using (show U.card ≤ cap z-1 by omega)
          · simpa [nextCap,eq] using caps b U (sub.trans (le_of_lt proper)) ch
        have upper := ih T proper nextCap nextValid nextBounds
        change (if z then w (cap false) (cap true-1) else w (cap false-1) (cap true)) < T.card at big
        cases z <;> simp [nextCap] at upper big <;> omega
  have top := bound_all univ (fun _ => h) (fun _ => ⟨by omega,le_rfl⟩)
    (fun s T _ hc => bound T (fun a ha b hb c hc' d hd ab bc cd =>
      ⟨(hc a ha b hb c hc' ab bc).trans (hc a ha b hb d hd ab (bc.trans cd)).symm,
       (hc a ha c hc' d hd (ab.trans bc) cd).trans (hc b hb c hc' d hd bc cd).symm⟩))
  change (univ : Finset (Fin N)).card ≤ w h h at top
  change w h h = 2^(h-1) at square
  rw [square, card_univ, Fintype.card_fin] at top
  dsimp only [N,h] at top
  rw [show n-1-1 = n-2 by omega] at top
  omega

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1
