module

public import DKInequality.AbelianTopRestriction
public import DKInequality.FourfoldAbelianTopGeometry

/-! A finite type quasi-coherent sheaf with nonzero sixth cohomology on the
abelian sixfold of the fourfold construction. -/

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section
namespace DKInequality.AbelianTop

/-- Starting with the structure sheaf of the rational point, at each step
take the kernel of restriction to sufficiently many disjoint sections. -/
theorem sixfold_nonvanishing : Nonvanishing fourfoldAbelianBase.toScheme 6 :=
  sixfold_nonvanishing_of_succ
    (fun {_ _} _ _ hy p hp {_} hn ↦ Nonvanishing.succ (k := ℂ) hy p hp hn)
    Nonvanishing.zero

/-- A cohomological witness for connectedness of the actual fourfold center. -/
theorem exists_sixfold_nonzero :
    ∃ M : fourfoldAbelianBase.toScheme.Modules,
      M.IsQuasicoherent ∧ M.IsFiniteType ∧ Nontrivial (Cohomology M 6) :=
  sixfold_nonvanishing

/-- The nonvanishing on the sixfold is detected in finite-dimensional
cohomology over the given ground field. -/
theorem exists_sixfold_positive_finrank :
    letI : fourfoldAbelianBase.toScheme.Over (Spec (.of ℂ)) := abelianVarietyOver fourfoldAbelianBase
    ∃ M : fourfoldAbelianBase.toScheme.Modules,
      M.IsQuasicoherent ∧ M.IsFiniteType ∧ 0 < Module.finrank ℂ (Cohomology M 6) := by
  let _ : fourfoldAbelianBase.toScheme.Over (Spec (.of ℂ)) := abelianVarietyOver fourfoldAbelianBase
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  obtain ⟨M, hM, hf, hn⟩ := exists_sixfold_nonzero
  have hd : 0 < topologicalKrullDim fourfoldAbelianBase.toScheme :=
    show 0 < fourfoldAbelianBase.dim by rw [fourfoldAbelianBase_dim]; norm_num
  have := finite_projective_of_positive_dimension ℂ hd M 6
  exact ⟨M, hM, hf, Module.finrank_pos⟩

end DKInequality.AbelianTop