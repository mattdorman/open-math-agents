import HingeNormalForm

/-! # The ordered cut condition with integer ordinates

The capacity of a prefix or suffix is the maximum cup cardinality in it.
All gap alternatives refer to label indices and can be read directly by
a finite order-type checker. -/

namespace E107MonotoneLift
open Finset
open scoped Classical
noncomputable section

/-- Rounding scaled ordinates preserves every nonzero orientation at the
original abscissae, even when the abscissae themselves are arbitrary reals. -/
theorem integral_ordinates {n} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q,det x y q≠0) :
    ∃Y : Fin n→ℤ, Realizes x (fun i=>(Y i:ℝ)) (word x y) := by
  classical
  let width := fun q : Triple n=>x (lab q 2)-x (lab q 0)
  let ratio := fun q : Triple n=>width q/|det x y q|
  obtain ⟨L,large⟩:=exists_nat_gt (∑q : Triple n, |ratio q|)
  let Y:=fun i : Fin n=>⌊(L:ℝ)*y i⌋
  let v:=fun i=>((Y i):ℝ)
  let e:=fun i=>(L:ℝ)*y i-v i
  have residual (i : Fin n) : 0≤e i ∧ e i≤1 := by
    have a := Int.floor_le ((L:ℝ)*y i)
    have b := Int.lt_floor_add_one ((L:ℝ)*y i)
    dsimp only [e,v,Y]
    constructor <;> linarith
  have bound (q : Triple n) : |det x e q|≤width q := by
    let i:=lab q 0;let j:=lab q 1;let k:=lab q 2
    have ij : 0≤x j-x i := sub_nonneg.mpr (hx (ordered q).1).le
    have jk : 0≤x k-x j := sub_nonneg.mpr (hx (ordered q).2).le
    have ik : 0≤x k-x i := sub_nonneg.mpr (hx ((ordered q).1.trans (ordered q).2)).le
    have lo₀:=mul_nonneg jk (residual i).1
    have lo₁:=mul_nonneg ik (residual j).1
    have lo₂:=mul_nonneg ij (residual k).1
    have hi₀:=mul_le_mul_of_nonneg_left (residual i).2 jk
    have hi₁:=mul_le_mul_of_nonneg_left (residual j).2 ik
    have hi₂:=mul_le_mul_of_nonneg_left (residual k).2 ij
    rw [abs_le]
    change -width q≤(x j-x i)*(e k-e i)-(e j-e i)*(x k-x i) ∧
      (x j-x i)*(e k-e i)-(e j-e i)*(x k-x i)≤width q
    change -(x k-x i)≤_ ∧ _≤x k-x i
    constructor <;> linarith only [lo₀,lo₁,lo₂,hi₀,hi₁,hi₂]
  have agrees (q : Triple n) : det x v q≠0 ∧ (0<det x v q ↔ 0<det x y q) := by
    have sq := single_le_sum (f:=fun t : Triple n=>|ratio t|) (fun t _=>abs_nonneg (ratio t)) (mem_univ q)
    have margin : width q<(L:ℝ)*|det x y q| :=
      (div_lt_iff₀ (abs_pos.mpr (gp q))).mp (((le_abs_self (ratio q)).trans sq).trans_lt large)
    have formula : det x v q=(L:ℝ)*det x y q - det x e q := by
      unfold det e
      ring
    obtain ⟨lower,upper⟩:=abs_le.mp (bound q)
    rcases lt_or_gt_of_ne (gp q) with neg|pos
    · rw [abs_of_neg neg] at margin
      have now : det x v q<0 := by linarith only [formula,lower,margin]
      exact ⟨now.ne,iff_of_false now.not_gt neg.not_gt⟩
    · rw [abs_of_pos pos] at margin
      have now : 0<det x v q := by linarith only [formula,upper,margin]
      exact ⟨now.ne',iff_of_true now pos⟩
  exact ⟨Y,fun q=>(agrees q).1,funext fun q=>propext (agrees q).2⟩

def cupMax {n} (w : Word n) (S : Finset (Fin n)) : ℕ :=
  (S.powerset.filter (Cup w)).sup Finset.card

private theorem cup_le {n} {w : Word n} {U S : Finset (Fin n)} (sub : U⊆S) (cup : Cup w U) :
    U.card≤cupMax w S := Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub,cup⟩)

def firstPart (n r : ℕ) := (univ : Finset (Fin n)).filter (fun i=>i.val<r)
def lastPart (n r : ℕ) := (univ : Finset (Fin n)).filter (fun i=>r≤ i.val)
def CutBound {n} (w : Word n) (k : ℕ) := ∀r : ℕ, 0<r → r<n →
  (∀q : Triple n, (lab q 0).val<r → r≤(lab q 2).val → w q) ∨
    k≤cupMax w (firstPart n r)+cupMax w (lastPart n r)

theorem indexed_cuts {n k} {x : Fin n→ℝ} (hx : StrictMono x) {w : Word n}
    (cuts : ∀c : ℝ, (∀i,x i≠c) → (∀q, Across x c q→w q) ∨ CutCups x c w k) : CutBound w k := by
  intro r pos bound
  let a : Fin n := ⟨r-1,by omega⟩
  let b : Fin n := ⟨r,bound⟩
  have ab : a<b := by change r-1<r;omega
  obtain ⟨c,ac,bc⟩:=exists_between (hx ab)
  have left (i : Fin n) (il : i.val<r) : x i<c :=
    (hx.monotone (show i≤a by change i.val≤r-1; omega)).trans_lt ac
  have right (i : Fin n) (ri : r≤ i.val) : c<x i := bc.trans_le (hx.monotone (show b≤ i from ri))
  have gap (i : Fin n) : x i≠c := by
    rcases lt_or_ge i.val r with il|ri
    · exact (left i il).ne
    · exact (right i ri).ne'
  rcases cuts c gap with all|⟨A,B,_,_,lo,hi,ca,cb,size⟩
  · exact Or.inl (fun q il ri=>all q ⟨left _ il,right _ ri⟩)
  right
  have aSub : A⊆firstPart n r := by
    intro i im
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun ge=>(lo i im).not_gt (right i ge))⟩
  have bSub : B⊆lastPart n r := by
    intro i im
    exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt (fun lt=>(hi i im).not_gt (left i lt))⟩
  rw [←size]
  exact Nat.add_le_add (cup_le aSub ca) (cup_le bSub cb)

/-- Every realizable exclusion at the mixed threshold k≤h has a representative
at the same x values with integer ordinates and the counting inequality at
every one of its n−1 interior label gaps. -/
theorem integer_indexed_mixed {n h k} (x y : Fin n→ℝ) (hx : StrictMono x)
    (gp : ∀q,det x y q≠0) (kh : k≤h) (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ Independent x y U)
    (short : ¬HasCup (word x y) k) :
    ∃Y : Fin n→ℤ, (∀q,det x (fun i=>(Y i:ℝ)) q≠0) ∧ ¬HasPolygon (word x (fun i=>(Y i:ℝ))) h ∧
      ¬HasCup (word x (fun i=>(Y i:ℝ))) k ∧ CutBound (word x (fun i=>(Y i:ℝ))) k := by
  obtain ⟨Y,reg,_,np,nc,cuts⟩ := mixed_cut_with_guard x y hx gp kh (fun _=>True)
    (fun _ _ _ _=>True.intro) True.intro avoid short
  obtain ⟨Z,good,same⟩:=integral_ordinates x Y hx reg
  exact ⟨Z,good,same.symm ▸ np,same.symm ▸ nc,same.symm ▸ indexed_cuts hx cuts⟩

/-- The thirty-one cuts of the 32-point normalized no-heptagon/no-six-cup
source may all use the lower bound six. Integral starting abscissae are kept. -/
theorem normalized_32 {x y : Fin 32→ℤ} (hx : StrictMono x)
    (gp : ∀q,det (fun i=>(x i:ℝ)) (fun i=>(y i:ℝ)) q≠0)
    (avoid : ¬∃U : Finset (Fin 32), U.card=7 ∧ Independent (fun i=>(x i:ℝ)) (fun i=>(y i:ℝ)) U)
    (short : ¬HasCup (word (fun i=>(x i:ℝ)) (fun i=>(y i:ℝ))) 6) :
    ∃Y : Fin 32→ℤ, (∀q,det (fun i=>(x i:ℝ)) (fun i=>(Y i:ℝ)) q≠0) ∧
      ¬HasPolygon (word (fun i=>(x i:ℝ)) (fun i=>(Y i:ℝ))) 7 ∧
      ¬HasCup (word (fun i=>(x i:ℝ)) (fun i=>(Y i:ℝ))) 6 ∧
      CutBound (word (fun i=>(x i:ℝ)) (fun i=>(Y i:ℝ))) 6 :=
  integer_indexed_mixed _ _ (fun _ _ lt=>by exact_mod_cast hx lt) gp (by decide) avoid short

#print axioms integral_ordinates
#print axioms integer_indexed_mixed
#print axioms normalized_32
end
end E107MonotoneLift
