import OffRaySeedBound

/-! Necessary shape of an arbitrary finite additive subdivision at a sharp class-70 target. -/

namespace FriedlandSharpGluing

open FriedlandTwoFifths (price third)

private theorem source_rows {b i n r : ℕ} (critical : 193 ≤ b) (class70 : b%120=70)
    (proper : i<b) (slices : n≤third b) (feasible : Feasible i n r) (neg : blockMu i r<0)
    (cross : CrossVolume i n r (third b) (price b)) :
    n=third i ∧ r=price i ∧ blockMu i r= -1 ∧
      ((i%120=23 ∧ 43*b≤63*i+1) ∨ (i%120=71 ∧ 43*b≤88*i+2)) := by
  obtain ⟨parentMass,parentPhi⟩ := (classification b critical).2.2.1 class70
  obtain ⟨mass,_,hi⟩ := class70_negative_source b critical class70 proper slices feasible neg cross
  obtain ⟨s,p⟩ := off_ray_children_are_sharp proper slices feasible neg (by omega) cross
  subst n
  subst r
  refine ⟨rfl,rfl,mass,?_⟩
  have priceLe : price i ≤ price b := by
    change 24 * (price i : ℤ) -215*(i:ℤ) = -1 at mass
    change 24 * (price b : ℤ) -215*(b:ℤ) = -2 at parentMass
    omega
  have guard := (budget_iff slices priceLe).mp cross
  change mu i = -1 at mass
  change phi i < 18 at hi
  rw [parentPhi,mass] at guard
  have bound_b : 5*third b+4=43*(b+8) := by unfold third;omega
  rcases negative_values i (by omega) with ⟨row,_,ph⟩ | ⟨_,im,_⟩ | ⟨row,_,ph⟩ | ⟨_,_,ph⟩
  · rw [ph] at guard
    have bound_i : 5*third i+3=43*(i+8) := by unfold third;omega
    left
    refine ⟨row,?_⟩
    omega
  · omega
  · rw [ph] at guard
    have bound_i : 5*third i+2=43*(i+8) := by unfold third;omega
    right
    refine ⟨row,?_⟩
    omega
  · omega

/-- Every proper feasible additive split of the sharp class-70 parent has precisely
two negative children. Both are sharp class-71 sources, and every other child is
neutral. Their complementary width is 48 modulo 120 and fits a strip of width
at most (b+2)/44. -/
theorem seventy_necessary {I : Type*} [Fintype I] (b : ℕ) (critical : 193 ≤ b)
    (class70 : b%120=70) (width slices marks : I → ℕ)
    (proper : ∀ k, width k < b) (slice_le : ∀ k, slices k ≤ third b)
    (feasible : ∀ k, Feasible (width k) (slices k) (marks k))
    (sides : (∑ k, width k)=b) (budget : (∑ k, marks k) ≤ price b)
    (cross : ∀ k, CrossVolume (width k) (slices k) (marks k) (third b) (price b)) :
    ∃ i j, i ≠ j ∧
      (width i % 120=71 ∧ slices i=third (width i) ∧ marks i=price (width i) ∧ blockMu (width i) (marks i)= -1) ∧
      (width j % 120=71 ∧ slices j=third (width j) ∧ marks j=price (width j) ∧ blockMu (width j) (marks j)= -1) ∧
      (∀ k, k ≠ i → k ≠ j → blockMu (width k) (marks k)=0) ∧
      (b-width i-width j)%120=48 ∧ 44*(b-width i-width j) ≤ b+2 ∧ 2110 ≤ b := by
  classical
  let μ (i : I) := blockMu (width i) (marks i)
  have rows (i : I) (neg : μ i<0) := source_rows critical class70 (proper i) (slice_le i) (feasible i) neg (cross i)
  have broad (i : I) (neg : μ i<0) : 43*b ≤ 88*width i+2 := by
    rcases (rows i neg).2.2.2 with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  have parentMass := ((classification b critical).2.2.1 class70).1
  change 24*(price b : ℤ)-215*(b:ℤ)= -2 at parentMass
  have sZ : (∑ k, (width k : ℤ))=(b:ℤ) := by exact_mod_cast sides
  have bZ : (∑ k, (marks k : ℤ))≤(price b:ℤ) := by exact_mod_cast budget
  have total : (∑ i, μ i) ≤ -2 := by
    have eq : (∑ k, μ k)=24*(∑ k, (marks k : ℤ))-215*(b:ℤ) := by
      simp only [μ,blockMu,Finset.sum_sub_distrib,←Finset.mul_sum,sZ]
    omega
  obtain ⟨i,ni⟩ : ∃ i, μ i<0 := by
    by_contra! h
    have hsum:=Finset.sum_nonneg (s:=Finset.univ) (fun k _ => h k)
    omega
  let s := Finset.univ.erase i
  have si : (∑ k∈s, μ k)+μ i=∑ k, μ k := Finset.sum_erase_add Finset.univ μ (Finset.mem_univ i)
  obtain ⟨isci,imark,imass,irow⟩ := rows i ni
  change μ i = -1 at imass
  obtain ⟨j,memj,nj⟩ : ∃ j∈s, μ j<0 := by
    by_contra! h
    have hsum := Finset.sum_nonneg h
    omega
  have ji : j ≠ i := (Finset.mem_erase.mp memj).1
  obtain ⟨jsci,jmark,jmass,jrow⟩ := rows j nj
  change μ j = -1 at jmass
  let t := s.erase j
  have sj : (∑ k∈t, μ k)+μ j=∑ k∈s, μ k := Finset.sum_erase_add s μ memj
  have wi : (∑ k∈s, width k)+width i=b := (Finset.sum_erase_add Finset.univ width (Finset.mem_univ i)).trans sides
  have wj : (∑ k∈t, width k)+width j=∑ k∈s, width k := Finset.sum_erase_add s width memj
  have bi := broad i ni
  have bj := broad j nj
  have ci : width i %120=71 := by rcases irow with ⟨_,h⟩|⟨h,_⟩ <;> omega
  have cj : width j %120=71 := by rcases jrow with ⟨_,h⟩|⟨h,_⟩ <;> omega
  let D:=b-width i-width j
  have sumD : (∑ k∈t, width k)=D := by dsimp only [D];omega
  have small : 44*D ≤ b+2 := by omega
  have modD : D%120=48 := by dsimp only [D];omega
  have nonnegative (k : I) (mem : k∈t) : 0 ≤ μ k := by
    by_contra! negative
    have bk := broad k negative
    have bound := (Finset.single_le_sum (f:=width) (fun k _ => Nat.zero_le (width k)) mem).trans_eq sumD
    omega
  have neutral (k : I) (ki : k ≠ i) (kj : k ≠ j) : μ k=0 := by
    have mem : k∈t := Finset.mem_erase.mpr ⟨kj,Finset.mem_erase.mpr ⟨ki,Finset.mem_univ _⟩⟩
    have lo := nonnegative k mem
    have hi := Finset.single_le_sum nonnegative mem
    omega
  exact ⟨i,j,ji.symm,⟨ci,isci,imark,imass⟩,⟨cj,jsci,jmark,jmass⟩,neutral,modD,small,by omega⟩

/-- In particular, the class-70 widths up to 2109 cannot be closed by a
proper-width, dimension-feasible additive split, however the child slices are chosen. -/
theorem seventy_no_small_split {I : Type*} [Fintype I] (b : ℕ) (critical : 193 ≤ b)
    (class70 : b%120=70) (small : b<2110) (width slices marks : I → ℕ)
    (proper : ∀ k, width k < b) (slice_le : ∀ k, slices k ≤ third b)
    (feasible : ∀ k, Feasible (width k) (slices k) (marks k))
    (sides : (∑ k, width k)=b) (budget : (∑ k, marks k) ≤ price b) :
    ¬∀ k, CrossVolume (width k) (slices k) (marks k) (third b) (price b) := by
  intro cross
  obtain ⟨_,_,_,_,_,_,_,_,large⟩ := seventy_necessary b critical class70 width slices marks proper slice_le feasible sides budget cross
  omega

end FriedlandSharpGluing

#print axioms FriedlandSharpGluing.seventy_necessary
#print axioms FriedlandSharpGluing.seventy_no_small_split
