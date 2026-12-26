module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! Coordinate calculations in the local model and the elementary transformation.
The chart maps are inputs to the ideal identities. These results apply to the
displayed charts of (local-ideal) and the graph equation of (three-resolution). -/

@[expose] public section

namespace DKInequality

section
variable {R : Type*} [CommRing R]

/-- The two rows of the local incidence matrix have vanishing two-by-two minors. -/
theorem incidence_minor (s t u v : R) :
    (s * u) * (t * v) - (s * v) * (t * u) = 0 := by
  ring

/-- On the `s = 1` chart, the center has one free fiber coordinate. -/
theorem local_center_s_chart (t u₁ u₂ u₃ : R) :
    (u₃ = 0 ∧ u₁ + t * u₂ = 0) ↔ (u₁ = -(t * u₂) ∧ u₃ = 0) := by
  rw [eq_neg_iff_add_eq_zero, and_comm]

/-- On the `t = 1` chart, the other fiber coordinate is free. -/
theorem local_center_t_chart (s u₁ u₂ u₃ : R) :
    (u₃ = 0 ∧ s * u₁ + u₂ = 0) ↔ (u₂ = -(s * u₁) ∧ u₃ = 0) := by
  rw [eq_neg_iff_add_eq_zero, add_comm u₂, and_comm]

/-- On the first chart the two pulled-back generators have a common exceptional factor. -/
theorem flag_chart_factor (r a b : R) :
    Ideal.span ({r * a, r * b} : Set R) =
      Ideal.span ({r} : Set R) * Ideal.span ({a, b} : Set R) := by
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  simp

/-- On either of the other charts one generator already generates the exceptional ideal. -/
theorem flag_other_chart (r a : R) :
    Ideal.span ({r, r * a} : Set R) = Ideal.span ({r} : Set R) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · rw [mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · exact Ideal.span_mono (by simp)

/-- On the graph chart `y = v₀ = 1` the ideal of the center becomes `(t)`. -/
theorem elementary_graph_v_chart (t x u : R) (h : u * t = x) :
    Ideal.span ({t, x} : Set R) = Ideal.span ({t} : Set R) := by
  rw [← h, mul_comm u t, flag_other_chart]

/-- On the graph chart `y = u₀ = 1` the ideal of the center becomes `(x)`. -/
theorem elementary_graph_u_chart (t x v : R) (h : t = v * x) :
    Ideal.span ({x, t} : Set R) = Ideal.span ({x} : Set R) := by
  rw [h, mul_comm v x, flag_other_chart]

end
end DKInequality
