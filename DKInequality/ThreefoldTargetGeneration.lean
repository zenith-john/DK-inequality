module

public import DKInequality.ProjectiveGenerators
public import DKInequality.ThreefoldProjChart
import TauCeti.AlgebraicGeometry.Noetherian

/-! Generation of the elementary-transform threefold by the two families
of pullbacks of vector bundles on the blown-up surface. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory DerivedCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveGeneration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false

theorem section_sequence : SectionSequence :=
  fun R _ A _ ↦ ThreefoldProjChart.extension R A

local instance generatorDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance generatorLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "A" => (threefoldTargetAlgebra o m a b hV).obj
local notation "Y" => threefoldTargetVariety σ o m a b hV hab
local notation "π" => threefoldTargetProjection o m a b hV
local notation "B" => threefoldBlownUpBase o

local notation "V₀" => (⟨_, hV⟩ : FiniteLocallyFreeSheaf (B))

local notation "K" => threefoldTargetTwist σ o m a b hV 1
local notation "L" => (InvertibleSheaf.toFiniteLocallyFree (Y).scheme).obj (K)
local notation "P" => FiniteLocallyFreeSheaf.pullback (π)

theorem target_generators (Q : ObjectProperty (DerivedCategory (Y).scheme.Modules))
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulated]
    (hg : ∀ t, Q ((singleFunctor _ 0).obj (generator (π) (L) t).obj))
    (M : (Y).scheme.Modules) (hM : M.IsFinitePresentation) :
    Q ((singleFunctor _ 0).obj M) := by
  let g := threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ
  let _ : (B).Over (Spec (.of ℂ)) := ⟨g⟩
  have : (B).IsProjectiveOver ℂ :=
    blowup_projective _ (threefoldSurface_projective σ) (threefoldPointIdeal o)
  have : IsProper g := Scheme.IsProjectiveOver.isProper ℂ
  have : AlgebraicGeometry.IsNoetherian (B) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType g
  have : SmoothOfRelativeDimension 2 ((B) ↘ Spec (.of ℂ)) := threefoldBaseBlowup_smooth o
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  have : (Y).scheme.IsProjectiveOver ℂ := (Y).projective
  have : IsProper (Y).toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : AlgebraicGeometry.IsNoetherian (threefoldTarget o m a b hV) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y).toBase
  let V : FiniteLocallyFreeSheaf (B) := V₀
  have hV₂ : ∀ x, V.rank x = 2 :=
    threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab
  have hr : ∀ x, V.dual.rank x = 2 := fun x ↦ (finiteLocallyFree_rank_dual V x).trans (hV₂ x)
  have : SmoothOfRelativeDimension 1 (π) :=
    threefoldTargetProjection_smoothOfRelativeDimension o m a b hV hV₂
  have : Smooth (π) := SmoothOfRelativeDimension.smooth 1 _
  exact of_blocks (π) (L) Q (fun r _ _ ↦ charts V.dual section_sequence hr r)
    (blocks_of_generators (π) (L) Q hg) M

theorem target_expressions (Q : CoherentDerived (Y).scheme) :
    BundleExpression.represents (Y) (generator (π) (L)) Q.obj :=
  BundleExpression.represents_of_generators (Y) _
    (target_generators σ o m a b hV hab) (by decide) Q

end DKInequality.ProjectiveGeneration
