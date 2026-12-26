module

public import DKInequality.AbelianDivisorConnected
public import DKInequality.ThreefoldGraphDivisors
public import DKInequality.FourfoldIncidenceDense
public import DKInequality.FourfoldAbelianIncidence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Simultaneous geometric properties of the examples on the specified abelian varieties. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false in
/-- A single smooth integral surface in |3H| and one point on it give the
paper's smooth projective roofs for every positive twist. -/
theorem exists_threefoldExample_resolutions :
    ∃ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
      σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧ SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      ∀ m : ℕ, 0 < m →
      ∃ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
        (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
          (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
        (hV : Scheme.Modules.isFiniteLocallyFree _
          (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
        let X := threefoldExampleSource σ
        let x := threefoldExampleSourceToComplex σ
        let W := threefoldFirstResolution o a b hab
        let u := threefoldFirstResolutionToIntermediate o a b hab
        let w := u ≫ threefoldIntermediateToField o
        let Y := threefoldExampleTarget σ o m a b hV
        let y := threefoldExampleTargetToComplex σ o m a b hV
        let J := threefoldTargetCenterIdeal o m a b hV
        let K := threefoldCenterIdeal o a b hab
        IsIntegral X ∧ SmoothOfRelativeDimension 3 x ∧ @Scheme.IsProjectiveOver ℂ _ X ⟨x⟩ ∧
        IsIntegral Y ∧ SmoothOfRelativeDimension 3 y ∧ @Scheme.IsProjectiveOver ℂ _ Y ⟨y⟩ ∧
        IsIntegral W ∧ SmoothOfRelativeDimension 3 w ∧ @Scheme.IsProjectiveOver ℂ _ W ⟨w⟩ ∧
        IsModification (threefoldFirstResolutionToSource o a b hab) ∧
        threefoldFirstResolutionToSource o a b hab ≫ x = w ∧
        ∃ (q : W ⟶ Y) (d : W ≅ J.blowup), IsModification q ∧ q ≫ y = w ∧ d.hom ≫ J.blowupToBase = q ∧
          J.comap q = (threefoldStrictTransformι o a b hab).ker ∧
          K.comap u = (J.blowupMap (threefoldTargetExceptionalι o m a b hV)).ker.comap d.hom ∧
          (threefoldExceptionalIdeal o).comap (q ≫ threefoldTargetProjection o m a b hV) =
            J.comap q * K.comap u := by
  obtain ⟨σ, hn, hInt, hs, hp, ⟨o⟩, _⟩ := exists_integral_smooth_threefoldSurface
  refine ⟨σ, o, hn, hInt, hs, fun m hm ↦ ?_⟩
  obtain ⟨a, b, hV, hab, hY, hy, hpY⟩ := threefoldExampleTarget_exists_smooth_projective σ o hm
  obtain ⟨q, e, d, _, hu, hq, hd, hmod, hP, hF, _, _, _, _, _, _, _, htot⟩ :=
    threefoldFirstResolution_targetBlowup_divisors o m a b hV hab
  have : IsLocallyNoetherian (threefoldSurface σ) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  refine ⟨a, b, hab, hV, threefoldSource_integral (threefoldSurfaceToComplex σ),
    threefoldExampleSource_smooth σ, threefoldExampleSource_projective σ,
    hY, hy, hpY, threefoldFirstResolution_integral o a b hab hp,
    threefoldFirstResolution_smoothOfRelativeDimension o a b hab hp,
    threefoldFirstResolution_projective o a b hab hp,
    threefoldFirstResolutionToSource_modification o a b hab hp,
    ?_, q, d, hmod, ?_, hd, hP, hF, htot⟩
  · rw [threefoldFirstResolutionToSource, threefoldExampleSourceToComplex, Category.assoc,
      ← Category.assoc (threefoldIntermediateToSource o), (threefoldIntermediateToSource_isPullback o).w,
      Category.assoc]
  · rw [threefoldExampleTargetToComplex, ← hq, Category.assoc,
      ← Category.assoc (threefoldAmbientTransformGraphToTarget o m a b hV),
      threefoldAmbientTransformGraph_over, ← Category.assoc e.hom, reassoc_of% hu, Category.assoc]

namespace ProjectiveFourfold

/-- One general matrix on the abelian sixfold has nonempty transverse
vertices and smooth projective incidence schemes of the expected dimension. -/
theorem exists_smooth_abelian_incidences :
    let a := fourfoldAbelianBase.toOver.hom
    ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f ∧
      TransverseVertices f ∧ Nonempty (vertexIdeal f).subscheme ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme ∧
      SmoothOfRelativeDimension 4 ((rankOneLocus f).ι ≫ (determinantalIdeal f).subschemeι ≫ a) ∧
      SmoothOfRelativeDimension 4 (imageIncidenceToBase a f ≫ a) ∧
      SmoothOfRelativeDimension 4 (rowIncidenceToBase a f ≫ a) ∧
      @Scheme.IsProjectiveOver ℂ _ (abelianImageIncidence f) ⟨imageIncidenceToBase a f ≫ a⟩ ∧
      @Scheme.IsProjectiveOver ℂ _ (abelianRowIncidence f) ⟨rowIncidenceToBase a f ≫ a⟩ := by
  intro a
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨f, hd, hv, hn, hfin, hr, hs, _⟩ := exists_abelian_matrix_both_strata_nonempty
  obtain ⟨hX, hY⟩ := hd.smooth_incidence a
  exact ⟨f, hd, hv, hn, hfin, hr, hs, hX, hY, abelianIncidences_projective f⟩

end ProjectiveFourfold
end DKInequality