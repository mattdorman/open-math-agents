import SeedFamilyCube

/-! # The three secant walls in the continuous stationary family -/
namespace E107SeedFamily
open E107MutationSaturation (orient)

/-- Each permitted triangle crosses its own coordinate plane in the parameter cube. -/
theorem moving_turns (u v w : ℝ) :
    orient (box u v w 4) (box u v w 6) (box u v w 12) = 512*(11345*u-1024) ∧
    orient (box u v w 2) (box u v w 7) (box u v w 8) = 2560*(1024-1907*v) ∧
    orient (box u v w 8) (box u v w 9) (box u v w 18) = 7168*(80443*w-71168) := by
  constructor
  · norm_num [box,baseSeed,basePoints,xFour,xSeven,yNine,orient]
    simp (config := {decide := true})
    ring
  · constructor <;>
      norm_num [box,baseSeed,basePoints,xFour,xSeven,yNine,orient] <;>
      simp (config := {decide := true}) <;> ring

theorem wall_parameters (u v w : ℝ) :
    (orient (box u v w 4) (box u v w 6) (box u v w 12)=0 ↔ u=1024/11345) ∧
    (orient (box u v w 2) (box u v w 7) (box u v w 8)=0 ↔ v=1024/1907) ∧
    (orient (box u v w 8) (box u v w 9) (box u v w 18)=0 ↔ w=71168/80443) := by
  obtain ⟨a,b,c⟩:=moving_turns u v w
  rw [a,b,c]
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

#print axioms moving_turns
#print axioms wall_parameters
end E107SeedFamily
