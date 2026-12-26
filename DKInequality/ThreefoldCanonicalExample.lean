module

public import DKInequality.ThreefoldCanonicalDiscrepancy
public import DKInequality.ThreefoldProductCanonicalImage
public import DKInequality.AbelianExampleGeometry

/-! The prime discrepancy of the family of elementary transformations. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The prime discrepancy is twice the divisor cut out on the resolution
by the center ideal in the original product. -/
theorem threefoldExample_canonicalDifference
    (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (q : threefoldFirstResolution o a b hab ⟶ threefoldExampleTarget σ o m a b hV)
    (d : threefoldFirstResolution o a b hab ≅ (threefoldTargetCenterIdeal o m a b hV).blowup)
    [IsModification q]
    (hq : q ≫ threefoldExampleTargetToComplex σ o m a b hV =
      threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o)
    (hd : d.hom ≫ (threefoldTargetCenterIdeal o m a b hV).blowupToBase = q)
    (hP : (threefoldTargetCenterIdeal o m a b hV).comap q = (threefoldStrictTransformι o a b hab).ker) :
    let X := threefoldSourceVariety σ
    let Y := threefoldTargetVariety σ o m a b hV hab
    let W := threefoldResolutionVariety σ o m a b hab
    let p := threefoldFirstResolutionToSource o a b hab
    let u := threefoldFirstResolutionToIntermediate o a b hab
    let K := threefoldCenterIdeal o a b hab
    ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = K.comap u ∧ CanonicalDifferenceAlong X Y W p q 2 F hF := by
  exact threefoldCanonicalDifference_of_sourceImage σ o m a b hV hab q d hq hd hP
    (threefoldProductCenterIdeal o) (threefoldProductCenterIso o)
    (threefoldProductCenterIso_hom_comp o) (threefoldProductCenterIdeal_comap o)
    (threefoldProductBlowupCanonicalMap_image_eq_exceptional o)

/-- The geometric half holds for every basepoint-free pair, with no choice
of a resolution or local freeness proof required from the caller. -/
theorem threefold_primeDifference_for_sections
    (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (t : ℕ)
    (a b : Γ((threefoldExceptionalTwist o t).obj, ⊤))
    (hab : (threefoldExceptionalTwist o t).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o t).obj.nonvanishingLocus b = ⊤) :
    let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
    let X := threefoldSourceVariety σ
    let Y := threefoldTargetVariety σ o t a b hV hab
    let W := threefoldResolutionVariety σ o t a b hab
    let p := threefoldFirstResolutionToSource o a b hab
    let u := threefoldFirstResolutionToIntermediate o a b hab
    let K := threefoldCenterIdeal o a b hab
    let J := threefoldTargetCenterIdeal o t a b hV
    ∃ (q : W.scheme ⟶ Y.scheme) (d : W.scheme ≅ J.blowup)
      (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      d.hom ≫ J.blowupToBase = q ∧ hF.sectionsIdealSheaf = K.comap u ∧
      CanonicalDifferenceAlong X Y W p q 2 F hF := by
  intro hV
  obtain ⟨q, e, d, _, hu, hq, hdq, hmod, hP, _⟩ :=
    threefoldFirstResolution_targetBlowup_divisors o t a b hV hab
  obtain ⟨F, hF, hI, hcan⟩ := threefoldExample_canonicalDifference σ o t a b hV hab q d
    (by rw [threefoldExampleTargetToComplex, ← hq, Category.assoc,
        ← Category.assoc (threefoldAmbientTransformGraphToTarget o t a b hV),
        threefoldAmbientTransformGraph_over, ← Category.assoc e.hom, reassoc_of% hu, Category.assoc])
    hdq hP
  exact ⟨q, d, F, hF, hdq, hI, hcan⟩

/-- A single smooth integral member of the surface linear system and one
point on it give the specified prime discrepancy for every positive twist. -/
theorem exists_threefoldExample_canonicalDifferences :
    ∃ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
      σ ≠ 0 ∧ ∃ (_ : IsIntegral (threefoldSurface σ))
        (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      ∀ m : ℕ, 0 < m →
        ∃ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
          (hV : Scheme.Modules.isFiniteLocallyFree _
            (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          let p := threefoldFirstResolutionToSource o a b hab
          let u := threefoldFirstResolutionToIntermediate o a b hab
          let K := threefoldCenterIdeal o a b hab
          let J := threefoldTargetCenterIdeal o m a b hV
          ∃ (q : W.scheme ⟶ Y.scheme) (d : W.scheme ≅ J.blowup)
            (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
            d.hom ≫ J.blowupToBase = q ∧ hF.sectionsIdealSheaf = K.comap u ∧
            CanonicalDifferenceAlong X Y W p q 2 F hF := by
  obtain ⟨σ, o, hσ, hInt, hs, h⟩ := exists_threefoldExample_resolutions
  refine ⟨σ, o, hσ, hInt, hs, fun m hm ↦ ?_⟩
  obtain ⟨a, b, hab, hV, _, _, _, _, _, _, _, _, _, _, _, q, d, hmod, hq, hd, hP, _⟩ := h m hm
  obtain ⟨F, hF, hFI, hcan⟩ := threefoldExample_canonicalDifference σ o m a b hV hab q d hq hd hP
  exact ⟨a, b, hab, hV, q, d, F, hF, hd, hFI, hcan⟩

/-- The geometric assertion in the threefold example, including strictness. -/
theorem exists_threefold_primeCanonicalDifference :
    ∃ (X Y W : SmoothProjectiveComplex 3) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q 2 := by
  obtain ⟨σ, o, _, hInt, hs, h⟩ := exists_threefoldExample_canonicalDifferences
  obtain ⟨a, b, hab, hV, q, _, F, hF, _, _, hcan⟩ := h 1 (by decide)
  exact ⟨threefoldSourceVariety σ, threefoldTargetVariety σ o 1 a b hV hab,
    threefoldResolutionVariety σ o 1 a b hab, threefoldFirstResolutionToSource o a b hab,
    q, F, hF, hcan⟩

end DKInequality
