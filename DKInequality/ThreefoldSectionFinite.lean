module

public import DKInequality.ThreefoldSectionExt
public import DKInequality.ThreefoldProjectiveFiniteness

/-! Finite Ext groups against the section of the threefold source. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "s" => threefoldSurfaceToComplex σ
local notation "S" => threefoldSurface σ
local notation "B" => threefoldExampleSource σ
local notation "x" => threefoldExampleSourceToComplex σ

omit [IsIntegral (threefoldSurface σ)] in
/-- For any coherent coefficient on the surface, projectivity implies
finite positive cohomology without a choice of rational point. -/
theorem surface_cohomology_finite_pos (M : (S).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) (hn : 0 < n) :
    letI : (S).Over (Spec (.of ℂ)) := ⟨s⟩
    Module.Finite ℂ (Cohomology M n) := by
  let _ : (S).Over (Spec (.of ℂ)) := ⟨s⟩
  have : (S).IsProjectiveOver ℂ := threefoldSurface_projective σ
  exact ProjectiveFiniteness.finite_projective_pos ℂ M n hn

include b in
/-- The section is proper and integral with a rational point. Its global
functions give degree zero, and projectivity gives finiteness in higher degrees. -/
theorem section_ext_finite (n : ℕ) :
    letI := schemeGroundFieldLinear x
    Module.Finite ℂ (Ext.{1} (CoherentDerived.unitModule B) (sectionModule σ) n) := by
  let _ := schemeGroundFieldLinear x
  cases n with
  | zero =>
    have := Module.finite_of_finrank_eq_succ (structure_section_finrank σ b)
    exact Module.Finite.equiv (Ext.linearEquiv₀ (R := ℂ)).symm
  | succ n =>
    let _ : (S).Over (Spec (.of ℂ)) := ⟨s⟩
    let O : (S).Modules := SheafOfModules.unit (S).ringCatSheaf
    have : O.IsFinitePresentation := inferInstanceAs
      (SheafOfModules.unit (S).ringCatSheaf).IsFinitePresentation
    have := surface_cohomology_finite_pos σ O (n+1) (Nat.succ_pos _)
    exact Module.Finite.equiv (section_ext_equiv σ (n+1)).some.symm

end DKInequality.ThreefoldDerived