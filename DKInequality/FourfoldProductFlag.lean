module

public import DKInequality.FourfoldPrimeDiscrepancy

/-!
# The vertex flag after taking products with projective space

The intermediate variety is the product of the whole exceptional divisor
with projective space. The inclusion of the product surface is the base
change of the original surface inclusion along the flat projection.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "πm" => projectiveSpaceMap ℂ m
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)

/-- The full exceptional divisor of the blowup of the image model. -/
def divisorVariety : SmoothProjectiveComplex 3 where
  scheme := B.D.subscheme
  toBase := B.D.subschemeι ≫ B.Y.toBase
  integral := B.D_integral
  smoothDimension := B.D_smoothDimension
  projective := by
    let _ : B.D.subscheme.Over (Spec (.of ℂ)) := ⟨B.D.subschemeι ≫ B.Y.toBase⟩
    have : B.D.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    have : B.Y.scheme.IsProjectiveOver ℂ := B.Y.projective
    exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ B.D.subschemeι

abbrev divisorProjection : B.divisorProduct m ⟶ B.D.subscheme :=
  pullback.fst (B.D.subschemeι ≫ B.Y.toBase) πm

instance divisorProjection_flat : Flat (B.divisorProjection m) := by
  have : SmoothOfRelativeDimension m πm := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth m πm
  unfold divisorProjection
  infer_instance

/-- The smooth projective intermediate member of the product flag. -/
def divisorProductVariety : SmoothProjectiveComplex (3 + m) :=
  projectiveProductVariety B.divisorVariety m (projectiveProductGeometry B.divisorVariety m)

/-- The smooth projective product of the ruled vertex surface. -/
def surfaceProductVariety : SmoothProjectiveComplex (2 + m) where
  scheme := B.vertexSurfaceProduct m
  toBase := B.surfaceProductToComplex m
  integral := B.vertexSurfaceProduct_integral m
  smoothDimension := B.surfaceProduct_dimension m
  projective := projectiveSpaceProduct_projective B.surfaceToComplex m B.surfaceToComplex_projective

abbrev divisorProductMap := B.divisorProductι m

theorem divisorProductMap_cartesian :
    IsPullback (B.divisorProductMap m) (B.divisorProjection m)
      (pullback.fst B.Y.toBase πm) B.D.subschemeι :=
  projectiveSpaceProductMap_cartesian B.Y.toBase B.D.subschemeι m

theorem divisorProductMap_over :
    B.divisorProductMap m ≫ (Ym).toBase = (B.divisorProductVariety m).toBase :=
  (B.divisorProductMap_cartesian m).w_assoc B.Y.toBase

/-- The unique map of products compatible with both the given ambient
embedding and the map to the original divisor. -/
def surfaceInDivisorProduct : B.vertexSurfaceProduct m ⟶ B.divisorProduct m :=
  (B.divisorProductMap_cartesian m).lift
    (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m)
    (B.surfaceProjection m ≫ B.surfaceInDivisor)
    (by
      rw [Category.assoc]
      exact (projectiveSpaceProductMap_cartesian B.Y.toBase B.vertexSurfaceι m).w)

@[reassoc]
theorem surfaceInDivisorProduct_comp :
    B.surfaceInDivisorProduct m ≫ B.divisorProductMap m =
      projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m :=
  (B.divisorProductMap_cartesian m).lift_fst _ _ _

theorem surfaceInDivisorProduct_cartesian :
    IsPullback (B.surfaceInDivisorProduct m) (B.surfaceProjection m)
      (B.divisorProjection m) B.surfaceInDivisor := by
  have h := B.divisorProductMap_cartesian m
  refine IsPullback.of_right ?_ (h.lift_snd _ _ _) h
  rw [B.surfaceInDivisorProduct_comp m]
  exact projectiveSpaceProductMap_cartesian B.Y.toBase B.vertexSurfaceι m

instance surfaceInDivisorProduct_closed : IsClosedImmersion (B.surfaceInDivisorProduct m) :=
  MorphismProperty.of_isPullback (B.surfaceInDivisorProduct_cartesian m).flip inferInstance

instance vertexSurfaceProduct_closed :
    IsClosedImmersion (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m) := by
  rw [← B.surfaceInDivisorProduct_comp m]
  infer_instance

theorem surfaceInDivisorProduct_over :
    B.surfaceInDivisorProduct m ≫ (B.divisorProductVariety m).toBase =
      (B.surfaceProductVariety m).toBase := by
  rw [← B.divisorProductMap_over m, B.surfaceInDivisorProduct_comp_assoc]
  exact (projectiveSpaceProductMap_cartesian B.Y.toBase B.vertexSurfaceι m).w_assoc B.Y.toBase

theorem vertexSurfaceProduct_over :
    projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m ≫ (Ym).toBase =
      (B.surfaceProductVariety m).toBase :=
  (projectiveSpaceProductMap_cartesian B.Y.toBase B.vertexSurfaceι m).w_assoc B.Y.toBase

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel