module

public import DKInequality.BundleEuler

/-! The numerical self-intersection expression for the ruled vertex fiber over ℂ. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (B : AbelianFourfoldModel) (m : ℕ)

abbrev surfaceToComplex := B.vertexSurfaceι ≫ B.Y.toBase
abbrev surfaceProductToComplex := B.surfaceProjection m ≫ B.surfaceToComplex

theorem surfaceToComplex_eq :
    B.surfaceToComplex = B.ruling ≫ projectiveSpaceMap ℂ 1 := by
  have h : B.targetToBase ≫ fourfoldAbelianBase.toOver.hom = B.Y.toBase := by
    rw [targetToBase, imageToBase, Category.assoc, Category.assoc]
    rfl
  rw [surfaceToComplex, ← h, ← Category.assoc, B.vertexSurface_fiber.w,
    Category.assoc, B.vertexPoint_over, Category.comp_id]

theorem surfaceToComplex_dimension : SmoothOfRelativeDimension 2 B.surfaceToComplex := by
  rw [surfaceToComplex_eq]
  exact B.vertexSurface_dimension

theorem surfaceToComplex_projective :
    @Scheme.IsProjectiveOver ℂ _ B.vertexSurface ⟨B.surfaceToComplex⟩ := by
  let _ : B.vertexSurface.Over (Spec (.of ℂ)) := ⟨B.surfaceToComplex⟩
  have : B.vertexSurfaceι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : B.Y.scheme.IsProjectiveOver ℂ := B.Y.projective
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ B.vertexSurfaceι

theorem surfaceProduct_dimension :
    SmoothOfRelativeDimension (2 + m) (B.surfaceProductToComplex m) := by
  have := B.surfaceToComplex_dimension
  have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  exact projectiveSpaceProduct_smoothDimension B.surfaceToComplex m

theorem surfaceProduct_krullDim :
    topologicalKrullDim (B.vertexSurfaceProduct m) = ↑(2 + m : ℕ) := by
  have := B.surfaceProduct_dimension m
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (B.surfaceProductToComplex m)

local instance surfaceProductOver : (B.vertexSurfaceProduct m).Over (Spec (.of ℂ)) :=
  ⟨B.surfaceProductToComplex m⟩

local instance surfaceProductProjective : (B.vertexSurfaceProduct m).IsProjectiveOver ℂ :=
  projectiveSpaceProduct_projective B.surfaceToComplex m B.surfaceToComplex_projective

/-- Alternating sum of cohomology dimensions through degree 2 + m. -/
def surfaceProductEuler : BundleK₀ (B.vertexSurfaceProduct m) →+ ℤ :=
  bundleEuler ℂ (2 + m + 1)
    (by rw [B.surfaceProduct_krullDim m]; exact_mod_cast (by omega : 0 < 2 + m))
    (by rw [B.surfaceProduct_krullDim m]; exact_mod_cast Nat.lt_succ_self (2 + m))

theorem surfaceProductEuler_class (E : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m)) :
    B.surfaceProductEuler m (bundleClass E) =
      eulerCharBelow ℂ (B.vertexSurfaceProduct m) E.obj (2 + m + 1) :=
  bundleEuler_class ℂ _ _ _ E

/-- The Euler expression in the paper is even for every virtual coefficient. -/
theorem vertexProduct_chi_even (w : BundleK₀ (B.vertexSurfaceProduct m)) :
    (2 : ℤ) ∣ B.surfaceProductEuler m
      (bundleProduct _ w (bundlePullback (B.surfaceProjection m) B.flagEulerClass)) :=
  B.vertexProduct_euler_divisible m w (B.surfaceProductEuler m)

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
