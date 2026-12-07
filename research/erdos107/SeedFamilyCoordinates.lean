import SeedFamilyTransfer

/-! # Integer representatives and order-type equivalence for the stationary seeds -/
namespace E107SeedFamily
open Finset
open E107MutationSaturation (Point orient)

abbrev IntegerSeed := I → ℤ × ℤ

/-- The original nineteen coordinates after removing a common positive integer factor. -/
def basePoints : Array (ℤ × ℤ) := #[
  (0,0),
  (-5938568241070088,0),
  (-8907852361605132,-2969284120535044),
  (-8907852358667276,-2969284119556100),
  (-8907852355726348,-2969284118576132),
  (-8907852355726350,-2969284118576133),
  (-8907852352820748,-2969284117607940),
  (-8907852349885964,-2969284116630020),
  (-8907852346954252,-2969284115653124),
  (-8907852344183820,-2969284114729988),
  (-8907852341249036,-2969284113752068),
  (-8907852338317324,-2969284112775172),
  (-8907852335388684,-2969284111799300),
  (-8907852335387660,-2969284111799300),
  (-8907852332452876,-2969284110821380),
  (-8907852329521164,-2969284109844484),
  (-8907852326592524,-2969284108868612),
  (-8907852323666956,-2969284107893764),
  (-8907852320744460,-2969284106919940)]

def baseSeed (i : I) := basePoints[i.val]!
def xFour (i : I) : ℤ := if i=4 then 1 else 0
def xSeven (i : I) : ℤ := if i=7 then 1 else 0
def yNine (i : I) : ℤ := if i=9 then 22 else 0
def unitBit (b : Bool) : ℤ := if b then 1 else 0

abbrev Corner := Bool × Bool × Bool

/-- The corner bits move respectively the abscissae of flanks 4 and 7 and the ordinate of flank 9. -/
def integerCorner (s : Corner) (i : I) : ℤ × ℤ :=
  ((baseSeed i).1 - unitBit s.1 * xFour i - unitBit s.2.1 * xSeven i,
   (baseSeed i).2 - unitBit s.2.2 * yNine i)

def area (z : IntegerSeed) (i j k : I) : ℤ :=
  ((z j).1-(z i).1)*((z k).2-(z i).2)-((z j).2-(z i).2)*((z k).1-(z i).1)

/-- A real drawing realizing the full order type of an integer seed. -/
def Realizes (z : IntegerSeed) (p : I → Point) : Prop := ∀ i j k,
  area z i j k≠0 → 0 < (area z i j k : ℝ)*orient (p i) (p j) (p k)

def Supported (z : IntegerSeed) : Prop := ∀ i j k, omitted (large i,large j,large k)=false →
  ref i j k ≠ 0 → 0 < ref i j k * area z i j k

theorem agrees_of_realizes {z : IntegerSeed} {p : I → Point} (support : Supported z)
    (h : Realizes z p) : Agrees p := by
  intro i j k used nz
  have integer := support i j k used nz
  have nonzero := (mul_ne_zero_iff.mp integer.ne').2
  have old := h i j k nonzero
  have same : (0:ℝ) < (ref i j k : ℝ)*(area z i j k : ℝ) := by exact_mod_cast integer
  rcases mul_pos_iff.mp same with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact mul_pos hp ((mul_pos_iff_of_pos_left hq).mp old)
  · exact mul_pos_of_neg_of_neg hp (((mul_pos_iff.mp old).resolve_left (fun hs => hq.not_gt hs.1)).2)

/-- All orientations agree under a bijection, allowing a simultaneous reflection. -/
def SameUnlabeledOrder (p q : IntegerSeed) : Prop := ∃ e : Equiv.Perm I,
    (∀ i j k, 0<area p i j k ↔ 0<area q (e i) (e j) (e k)) ∨
    (∀ i j k, 0<area p i j k ↔ 0<area q (e j) (e i) (e k))

def onLeft (s : IntegerSeed) (i j : I) : ℕ := (univ.filter fun k => 0 < area s i j k).card
def edgeLevel (s : IntegerSeed) (i j : I) : ℕ := min (onLeft s i j) (onLeft s j i)
def edgeDegree (s : IntegerSeed) (n : ℕ) (i : I) : ℕ :=
  (univ.filter fun j => i≠j ∧ edgeLevel s i j=n).card
def edgeMoment (s : IntegerSeed) (n : ℕ) : ℕ := ∑ i, edgeDegree s n i ^ 2

/-- The vertex-degree moment of the k-edge graph is unchanged by relabeling or reflection. -/
theorem edge_moment_invariant {p q : IntegerSeed} (eq : SameUnlabeledOrder p q) (n : ℕ) :
    edgeMoment p n=edgeMoment q n := by
  obtain ⟨e,signs⟩:=eq
  have left {i j a b : I} (h : ∀k, 0<area p i j k ↔ 0<area q a b (e k)) : onLeft p i j=onLeft q a b := by
    apply card_equiv e
    intro k
    simpa only [mem_filter,mem_univ,true_and] using h k
  have level (i j : I) : edgeLevel p i j=edgeLevel q (e i) (e j) := by
    unfold edgeLevel
    rcases signs with h|h
    · rw [left (h i j),left (h j i)]
    · rw [left (h i j),left (h j i),min_comm]
  have degree (i : I) : edgeDegree p n i=edgeDegree q n (e i) := by
    apply card_equiv e
    intro j
    simp only [mem_filter,mem_univ,true_and,level,e.injective.ne_iff]
  calc
    edgeMoment p n = ∑ i, edgeDegree q n (e i)^2 := Finset.sum_congr rfl (fun i _ => congrArg (·^2) (degree i))
    _ = edgeMoment q n := Equiv.sum_comp e (fun j => edgeDegree q n j^2)

#print axioms agrees_of_realizes
#print axioms edge_moment_invariant
end E107SeedFamily
