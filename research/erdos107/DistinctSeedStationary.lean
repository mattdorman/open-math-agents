import DistinctSeedExchange
import FiniteQuartetExclusion

/-! # The different-seed wall has no stationary heptagon

For the 32 original vertices, each mask discards precisely the fourth
labels for which a sorted triple produces a nonconvex quartet. The
coordinate check verifies their orientation bits before they are used
in the finite exclusion.
-/
namespace E107DistinctSeedExchange
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open scoped Classical

private def tri (i j k : I) := det (stationary i) (stationary j) (stationary k)

private def tables (ps : Array ZPoint) : Array Nat × Array Nat := Id.run do
  let mut rows := Array.replicate (32*32) 0
  let mut signs := #[]
  for j in [:32] do
    let mut bundle := 0
    for i in [:j] do
      let mut mask:=0
      for k in [j+1:32] do
        if 0 < det ps[i]! ps[j]! ps[k]! then mask:=mask ||| (1 <<< k)
      rows:=rows.set! (32*j+i) mask
      bundle:=bundle ||| (mask <<< (32*i))
    signs:=signs.push bundle
  let mut bad := #[]
  for k in [:32] do
    let mut bundle:=0
    for j in [:k] do
      for i in [:j] do
        let a:=rows[32*j+i]!
        let x:=a ^^^ rows[32*k+i]! ^^^ rows[32*k+j]!
        let v:=if a.testBit k then (2^32-1) ^^^ x else x
        bundle:=bundle ||| (v <<< (32*(j*(j-1)/2+i)))
    bad:=bad.push bundle
  return (signs,bad)

elab "stationaryExchangeMasks%" : term => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / "distinct_seed_replacement.json")) | throwError "invalid wall"
  let .ok raw := data.getObjValAs? (Array (List Int)) "stationary" | throwError "missing stationary points"
  return toExpr (tables (raw.map fun q=>(q[0]!,q[1]!)))

private def packed : Array Nat × Array Nat := stationaryExchangeMasks%
private def flags (i j : I) := (packed.1[j.val]! >>> (32*i.val)) % 2^32
private def bad (i j k : I) := (packed.2[k.val]! >>> (32*(j.val*(j.val-1)/2+i.val))) % 2^32

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem raw_signs : ∀i j : I,i < j → ∀k,j < k →
    (flags i j).testBit k.val=decide (0 < tri i j k) ∧ tri i j k≠0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem raw_masks : ∀i j : I,i < j → ∀k,j < k →
    bad i j k=(if (flags i j).testBit k.val then (2^32-1) ^^^ (flags i j ^^^ flags i k ^^^ flags j k)
      else flags i j ^^^ flags i k ^^^ flags j k) := by decide +kernel

private theorem bit_bad {i j k l : I} (ij : i < j) (jk : j < k) (kl : k < l) (hit : (bad i j k).testBit l.val=true) :
    tri i j k * tri i j l * tri i k l * tri j k l < 0 := by
  have full : (2^32-1:Nat).testBit l.val=true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true l.isLt
  have eq : (bad i j k).testBit l.val = ((flags i j).testBit k.val ^^ (flags i j).testBit l.val ^^
      (flags i k).testBit l.val ^^ (flags j k).testBit l.val) := by
    rw [raw_masks _ _ ij _ jk]
    cases x : (flags i j).testBit k.val <;> cases y : (flags i j).testBit l.val <;>
      cases z : (flags i k).testBit l.val <;> cases t : (flags j k).testBit l.val <;>
      simp only [if_true,if_false,Bool.false_eq_true,Nat.testBit_xor,full,y,z,t] <;> rfl
  obtain ⟨a,A⟩:=raw_signs i j ij k jk
  obtain ⟨b,B⟩:=raw_signs i j ij l (jk.trans kl)
  obtain ⟨c,C⟩:=raw_signs i k (ij.trans jk) l kl
  obtain ⟨d,D⟩:=raw_signs j k jk l kl
  rw [eq,a,b,c,d] at hit
  have parity {u v w z : ℤ} (U:u≠0) (V:v≠0) (W:w≠0) (Z:z≠0) :
      (decide (0 < u) ^^ decide (0 < v) ^^ decide (0 < w) ^^ decide (0 < z))=true → u*v*w*z < 0 := by
    have sg (x : ℤ) (nz:x≠0) : SignType.sign x=if 0 < x then 1 else -1 := by
      rcases lt_or_gt_of_ne nz with h|h <;> first | simp [sign_neg h,h.not_gt] | simp [sign_pos h,h]
    rw [←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ U,sg _ V,sg _ W,sg _ Z]
    by_cases a : 0 < u <;> by_cases b : 0 < v <;> by_cases c : 0 < w <;> by_cases d : 0 < z <;> simp [a,b,c,d]
  exact parity A B C D hit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhausted : E107FiniteQuartetExclusion.search bad 7 [] (List.finRange 32)=false := by decide +kernel

private theorem cast_fixed (i j k : I) : orient (fixed i) (fixed j) (fixed k)=(tri i j k:ℝ) := by
  simp [fixed,orient,tri,det]

theorem no_stationary : ¬E107OldChainCriterion.HasSeven (univ.image fixed) := by
  have distinct : ∀i j : I,(stationary i).1=(stationary j).1 → i=j := by decide +kernel
  have inj : Function.Injective fixed := by
    intro i j eq
    have x:=congrArg Prod.fst eq
    change ((stationary i).1:ℝ)=((stationary j).1:ℝ) at x
    exact distinct i j (by exact_mod_cast x)
  apply E107FiniteQuartetExclusion.no_seven inj _ exhausted
  intro i j k l ij jk kl hit
  simp only [E107QuartetNecessity.four,cast_fixed,←Int.cast_mul]
  exact_mod_cast bit_bad ij jk kl hit

/-- Every seven-set in convex position in either 33-point drawing must use
the moving vertex. A heptagon made entirely of original vertices is impossible. -/
theorem mover_required (post : Bool) {H : Finset Point} (sub : H⊆univ.image (realPoint post)) (card : H.card=7)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point)) : realPoint post 32∈H := by
  classical
  by_contra absent
  apply no_stationary ⟨H,?_,card,ind⟩
  intro q hq
  obtain ⟨j,_,rfl⟩:=mem_image.mp (sub hq)
  have ne : j≠32 := fun eq=>absent (eq ▸ hq)
  let i : I := ⟨j.val,by have bound:=j.isLt; have : j.val≠32 := fun h=>ne (Fin.ext h); omega⟩
  have val : fixed i = realPoint post j := by simp [fixed,realPoint,stationary,i,position,ne]
  exact mem_image.mpr ⟨i,mem_univ _,val⟩

#print axioms no_stationary
#print axioms mover_required
end E107DistinctSeedExchange
