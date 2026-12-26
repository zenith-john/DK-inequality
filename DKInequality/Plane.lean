module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import Mathlib.Tactic.NormNum

/-! The projective-plane cohomology used on the E₂ page of (lem:plane-exceptional). -/

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra

@[expose] public section

namespace DKInequality

universe u

variable {k M : Type u} [Field k] [AddCommMonoid M] [Module k M]
  (basis : Module.Basis (Fin 3) k M)

include basis

/-- Every cohomology group of `𝒪(-1)` or `𝒪(-2)` on the projective plane is zero. -/
theorem plane_negative_twist_acyclic {j : ℤ} (hj : j = -1 ∨ j = -2) (q : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule k M) j) q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact subsingleton_cohomology_zero_twistingSheaf_of_neg
      (by rcases hj with rfl | rfl <;> norm_num) basis
  · exact basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by rcases hj with rfl | rfl <;> norm_num) hq

/-- The structure sheaf of the projective plane has no higher cohomology. -/
theorem plane_structure_higher_vanish {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule k M) 0) q) :=
  basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by norm_num) hq

/-- The space of global sections of the structure sheaf has dimension one. -/
theorem plane_structure_h0 :
    Module.finrank k (Cohomology (Proj.twistingSheaf (homogeneousSubmodule k M) 0) 0) = 1 := by
  simpa using finrank_cohomology_zero_twistingSheaf 0 basis

end DKInequality
