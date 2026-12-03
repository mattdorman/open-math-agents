import Gap430Blocks

/-! The mixed normal equations for ordinary points, second-axis fibres, and third-axis fibres. -/

namespace FriedlandMixedCap

def Kernel {K A B P O E W : Type*} [Field K] [Fintype A] [Fintype B] [Fintype O] [Fintype E]
    (label : O → P) (weight : Matrix W (O ⊕ E) K) (x : P → A → K) (y : P → B → K)
    (extraX : E → A → K) : Prop :=
  ∀ F : (O ⊕ E) → A × B → K,
    (∀ t s, (∑ ij, (x s ij.1 * y s ij.2) * F t ij) = 0) →
    (∀ o i, (∑ j, y (label o) j * F (.inl o) (i,j)) = 0) →
    (∀ o j, (∑ i, x (label o) i * F (.inl o) (i,j)) = 0) →
    (∀ e j, (∑ i, extraX e i * F (.inr e) (i,j)) = 0) →
    (∀ w, (∑ t, weight w t • F t) = 0) → F = 0

end FriedlandMixedCap
