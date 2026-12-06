import FiveWedgeExample
import WedgeSevenSearch

/-! # Four points in the concentrated wedge may still fail

Keep all nineteen seed points and old indices 0, 1, 5, 10. Each mask
bit used by the finite prefix search is checked against the four exact
integer determinants. Every seven-set contains a nonconvex quartet.
-/
namespace E107FiveWedgeExample
open Finset Lean Elab Term E107MutationSaturation E107OldChainCriterion
open scoped Classical
abbrev Short := Fin 23
private def kept : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24,29]
def keep (i : Short) : Label := ⟨kept[i.val]! % 32,Nat.mod_lt _ (by decide)⟩
noncomputable def restricted (i : Short) := point (keep i)

private def makeMasks (ps : Array ZPoint) : Array Nat := Id.run do
  let mut rows := #[]
  for j in [:23] do
    let mut layer := 0
    for i in [:j] do
      let a:=ps[i]!
      let b:=ps[j]!
      for k in [j+1:23] do
        let c:=ps[k]!
        let first:=det a b c
        let mut mask := 0
        for l in [k+1:23] do
          let d:=ps[l]!
          if first * det a b d * det a c d * det b c d < 0 then
            mask := mask ||| (1 <<< l)
        layer := layer ||| (mask <<< (23*(23*i+k)))
    rows:=rows.push layer
  return rows

elab "fiveWedgeMasks%" : term => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok j := Json.parse (←IO.FS.readFile (dir / "five_wedge_frame_points.json")) | throwError "invalid drawing"
  let .ok raw := j.getObjValAs? (Array (List Int)) "stationary" | throwError "missing points"
  let coords := raw.map fun p=>(p[0]!,p[1]!)
  return toExpr (makeMasks (kept.map fun i=>coords[i]!))

private def masks : Array Nat := fiveWedgeMasks%
private def row (i j k : Short) := (masks[j.val]! >>> (23*(23*i.val+k.val))) % 2^23
private def tri (i j k : Short) := signAt (keep i) (keep j) (keep k)
private def quad (i j k l : Short) := tri i j k*tri i j l*tri i k l*tri j k l

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem marks : ∀ i j : Short, i<j → ∀k, j<k → ∀l, k<l →
    (row i j k).testBit l.val=true → quad i j k l<0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem exhausted : E107WedgeSevenSearch.search row 7 [] (List.finRange 23)=false := by decide +kernel

private theorem inj : Function.Injective restricted := by
  have xs : ∀ i j : Short, (coordinate (keep i)).1=(coordinate (keep j)).1 → i=j := by decide +kernel
  intro i j h
  apply xs i j
  have eq:=congrArg Prod.fst h
  change ((coordinate (keep i)).1:ℝ)=((coordinate (keep j)).1:ℝ) at eq
  exact_mod_cast eq

/-- All 19 stationary seed vertices, together with the selected four
same-wedge observers, have no convex-independent set of size seven. -/
theorem four_can_fail : ¬HasSeven (univ.image restricted) := by
  classical
  rintro ⟨H,sub,seven,ind⟩
  let S : Finset Short := univ.filter fun i => restricted i∈H
  have eq : S.image restricted=H := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,_,rfl⟩:=mem_image.mp (sub hp)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  have size : S.card=7 := by rw [←card_image_of_injective S inj,eq,seven]
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,jk,kl,bad⟩ := E107WedgeSevenSearch.marked_quartet row exhausted S size
  have no := marks _ _ ij _ jk _ kl bad
  have test := E107QuartetNecessity.nonnegative ind (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2 (mem_filter.mp hl).2
  have real_value : E107QuartetNecessity.four (restricted i) (restricted j) (restricted k) (restricted l) =
      (quad i j k l : ℝ) := by simp only [E107QuartetNecessity.four,quad,restricted,tri,lift,Int.cast_mul]
  exact no.not_ge (by rw [real_value] at test;exact_mod_cast test)

#print axioms four_can_fail
end E107FiveWedgeExample
