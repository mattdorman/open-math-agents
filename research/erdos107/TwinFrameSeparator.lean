import TwinObserverFrames
import SevenFrameSecant

/-! # Two named segments test the opposite points of the twelve seeds

If thirteen general-position observers fail to supply a stationary
heptagon, two of them lie on the same side of the swapped pair's
secant and their own secant separates the endpoints of the associated
four-point chain. The endpoint labels are 1 and 17 on the positive side,
or 2 and 0 on the negative side.
-/
namespace E107TwinFrameSeparator
open Finset E107MandatoryCapEdges E107TwinObserverFrames
open E107MutationSaturation (Point orient)
open E107OldChainCriterion (HasSeven)
open E107OpposedTriples (sees)
open scoped Classical

def SameBranch (s : Source) (b : Bool) (z : Point) : Prop :=
  if b then 0<twist s z else twist s z<0

noncomputable def Cuts (s : Source) (b : Bool) (u v : Point) : Prop :=
  orient (point s (chain b 0)) u v * orient (point s (chain b 3)) u v < 0

private theorem append_seven {S : Finset Point} (p : Fin 6 → Point) (z : Point)
    (inside : ∀i,p i∈S) (hz : z∈S)
    (conv : ConvexIndependent ℝ (Fin.snoc p z : Fin 7 → Point)) : HasSeven S := by
  classical
  let q : Fin 7 → Point := Fin.snoc p z
  refine ⟨univ.image q,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [q,Fin.snoc_last] using hz
    · simpa only [q,Fin.snoc_castSucc] using inside j
  · rw [card_image_of_injective _ conv.injective];rfl
  · have h : Set.range q=(univ.image q : Finset Point) := by simp
    exact h ▸ conv.range

/-- A surviving obstruction must cut one of the two named segments with
a secant joining two observers from its own twin branch. -/
theorem unavoidable {S : Finset Point} (s : Source) (y : Fin 13 → Point)
    (seed : ∀i,point s i∈S) (old : ∀i,y i∈S)
    (below : ∀i,orient (point s 0) (point s 1) (y i)<0)
    (regular : ∀i,Regular (point s) (y i)) (offTwin : ∀i,twist s (y i)≠0)
    (ends : ∀ b i j, i≠j → orient (point s (chain b 0)) (y i) (y j)≠0 ∧
      orient (point s (chain b 3)) (y i) (y j)≠0)
    (ordinary : ∀ i j k, i≠j → j≠k → i≠k → orient (y i) (y j) (y k)≠0)
    (none : ¬HasSeven S) :
    (∀i,sees (y i) (point s ∘ core)) ∧
      ∃ b i j, i≠j ∧ SameBranch s b (y i) ∧ SameBranch s b (y j) ∧ Cuts s b (y i) (y j) := by
  rcases thirteen_with_side s y below regular offTwin with ⟨i,done⟩|⟨coreView,b,f,side,rays⟩
  · rcases done with win|win
    · exact (none (append_seven _ _ (fun i=>seed (capCycle i)) (old _) win)).elim
    · exact (none (append_seven _ _ (fun i=>seed (flankCycle s i)) (old _) win)).elim
  obtain ⟨i,j,ne,separates⟩ := E107SevenFrameSecant.separating_pair (point s ∘ chain b) (y ∘ f)
    (fun i=>seed _) (fun i=>old _) (frame_positive s b) rays
    (fun i j h=>ends b _ _ (f.injective.ne h))
    (fun i j k a b c=>ordinary _ _ _ (f.injective.ne a) (f.injective.ne b) (f.injective.ne c)) none
  exact ⟨coreView,b,f i,f j,f.injective.ne ne,side i,side j,separates⟩

/-- The two branchwise endpoint tests force a stationary heptagon with
all thirteen opposite-side positions free. -/
theorem stationary_of_clear_segments {S : Finset Point} (s : Source) (y : Fin 13 → Point)
    (seed : ∀i,point s i∈S) (old : ∀i,y i∈S)
    (below : ∀i,orient (point s 0) (point s 1) (y i)<0)
    (regular : ∀i,Regular (point s) (y i)) (offTwin : ∀i,twist s (y i)≠0)
    (ends : ∀ b i j, i≠j → orient (point s (chain b 0)) (y i) (y j)≠0 ∧
      orient (point s (chain b 3)) (y i) (y j)≠0)
    (ordinary : ∀ i j k, i≠j → j≠k → i≠k → orient (y i) (y j) (y k)≠0)
    (clear : ∀ b i j, i≠j → SameBranch s b (y i) → SameBranch s b (y j) → ¬Cuts s b (y i) (y j)) :
    HasSeven S := by
  by_contra no
  obtain ⟨b,i,j,ne,l,r,cross⟩ := (unavoidable s y seed old below regular offTwin ends ordinary no).2
  exact clear b i j ne l r cross

#print axioms unavoidable
#print axioms stationary_of_clear_segments
end E107TwinFrameSeparator
