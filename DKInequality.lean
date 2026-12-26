module

public import DKInequality.Discrepancy
public import DKInequality.LocalAlgebra
public import DKInequality.AffineSupport
public import DKInequality.DerivedAffineSupport
public import DKInequality.ProjectiveProducts
public import DKInequality.ProjectiveBundles
public import DKInequality.ProjectiveSpaceSmooth
public import DKInequality.ProjectiveScaling
public import DKInequality.AbelianPolarizations
public import DKInequality.FourfoldIncidence
public import DKInequality.FourfoldCenter
public import DKInequality.FourfoldChartBlowup
public import DKInequality.FourfoldNormal
public import DKInequality.FourfoldAbelianIncidence
public import DKInequality.FourfoldVertexFiber
public import DKInequality.FourfoldPivot
public import DKInequality.FourfoldPivotGlobal
public import DKInequality.FourfoldImageProductChart
public import DKInequality.FourfoldImageDualFrame
public import DKInequality.FourfoldRowProductChart
public import DKInequality.FourfoldImagePivotAt
public import DKInequality.FourfoldRankOne
public import DKInequality.FourfoldVertexRowChart
public import DKInequality.FourfoldVertexBlowup
public import DKInequality.FourfoldClassifyingEtale
public import DKInequality.FourfoldIsolatedVertex
public import DKInequality.FourfoldVertexConstruction
public import DKInequality.FourfoldGeneralVertexNonempty
public import DKInequality.AbelianExampleGeometry
public import DKInequality.FourfoldProductVertexNonempty
public import DKInequality.ProjectiveLineScaledChart
public import DKInequality.SectionZeroLocusTrivialization
public import DKInequality.SectionTensorCoefficients
public import DKInequality.Blowup
public import DKInequality.BlowupNormalCone
public import DKInequality.Plane
public import DKInequality.Fourfold
public import DKInequality.HigherDimensional
public import DKInequality.Threefold
public import DKInequality.ThreefoldIntersection
public import DKInequality.ThreefoldGraph
public import DKInequality.ThreefoldGraphClosure
public import DKInequality.ThreefoldGraphEmbedding
public import DKInequality.ThreefoldKernel
public import DKInequality.ThreefoldKernelGluing
public import DKInequality.ThreefoldDualCoordinates
public import DKInequality.ThreefoldExceptionalFiber
public import DKInequality.ThreefoldExceptionalSections
public import DKInequality.ThreefoldPointBlowupSmooth
public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.ThreefoldResolution
public import DKInequality.ThreefoldFirstResolutionGeometry
public import DKInequality.ThreefoldCenterRegular
public import DKInequality.ThreefoldCenterSmoothChart
public import DKInequality.ThreefoldFirstResolutionSmooth
public import DKInequality.ThreefoldBlowupDifferentials
public import DKInequality.ThreefoldCanonicalChart
public import DKInequality.ThreefoldCanonicalFrame
public import DKInequality.ThreefoldCanonicalLocalImage
public import DKInequality.ThreefoldAffineCanonicalComparison
public import DKInequality.ThreefoldCanonicalRestriction
public import DKInequality.ThreefoldLocalizedCanonicalChart
public import DKInequality.ThreefoldLocalizedCanonicalImage
public import DKInequality.ThreefoldCanonicalCover
public import DKInequality.ThreefoldFirstCanonicalImage
public import DKInequality.ThreefoldCanonicalImageGluing
public import DKInequality.ProductCanonicalFormula
public import DKInequality.ThreefoldDerivedEuler
public import DKInequality.FourfoldStrictExamples
public import DKInequality.FourfoldProductExceptional
public import DKInequality.FourfoldAllVertices
public import DKInequality.ThreefoldStrictTransform
public import DKInequality.ThreefoldStrictTransformChart
public import DKInequality.ThreefoldStrictTransformCartier
public import DKInequality.ThreefoldTargetCenter
public import DKInequality.ThreefoldTargetCoordinates
public import DKInequality.ThreefoldTargetAmbientChart
public import DKInequality.ThreefoldOpenTargetChart
public import DKInequality.ThreefoldAmbientGraphBlowup
public import DKInequality.ThreefoldCommonResolution
public import DKInequality.ThreefoldOpenGraph
public import DKInequality.ThreefoldSource
public import DKInequality.ThreefoldProjective
public import DKInequality.ThreefoldBundleProjective
public import DKInequality.ThreefoldAmpleGeneration
public import DKInequality.RelativeProjAffineBaseChange
public import DKInequality.RelativeProjOpenRestriction
public import DKInequality.ExampleProjectivity
public import DKInequality.ProductResolution
public import DKInequality.Threshold
public import DKInequality.ProjectiveDivisors
public import DKInequality.CoherentDerived
public import DKInequality.ManuscriptStatements
public import DKInequality.FourfoldNonvertexConormal
public import DKInequality.SupportedDevissage
public import DKInequality.FourfoldTargetObstruction
public import DKInequality.ThreefoldExceptionalDegree
public import DKInequality.PointEuler
public import DKInequality.ThreefoldElementaryChern
public import DKInequality.FourfoldCenterCohomology
public import DKInequality.FourfoldBundleObstruction
public import DKInequality.FourfoldFiberEuler
public import DKInequality.FourfoldCounterexample
public import DKInequality.CurveDeformation
public import DKInequality.ThreefoldBundlePairing
public import DKInequality.ThreefoldBasePairing
public import DKInequality.ThreefoldSurfaceEulerRestriction
public import DKInequality.ThreefoldBlowupEuler
public import DKInequality.ThreefoldBlowupGeneration
public import DKInequality.ThreefoldCrossEuler
public import DKInequality.ThreefoldPicardObstruction
public import DKInequality.ThreefoldPicardCubes
public import DKInequality.VeryGeneralSurface
public import DKInequality.ThreefoldNoetherLefschetz
public import DKInequality.ThreefoldNegativePowersRestriction
public import DKInequality.PicardLiftingDerivative
public import DKInequality.PicardLiftingRefinement
public import DKInequality.PicardAlgebraizationMatrix
public import DKInequality.ThreefoldCounterexample

open CategoryTheory

@[expose] public section
namespace DKInequality

/-- The negative direction of the dimension threshold, with the
multiplicity of the prime discrepancy in each construction. -/
theorem dk_counterexamples (n : ℕ) (hn : 3 ≤ n) :
    ∃ (X Y W : SmoothProjectiveComplex n) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q (if n = 3 then 2 else 1) ∧
      ¬ HasComplexDerivedEmbedding X Y := by
  by_cases h : n = 3
  · subst n
    exact paperThreefold
  · rw [ite_eq_right h]
    obtain ⟨X,Y,W,p,q,hK,_,_,hD⟩ := paperHigherDimensional n (by omega)
    exact ⟨X,Y,W,p,q,hK,hD⟩

end DKInequality
