module

public import DKInequality.ThreefoldCanonicalPicard
public import DKInequality.ThreefoldGraphDivisors
public import DKInequality.ThreefoldTargetCanonicalImage
public import DKInequality.ManuscriptStatements
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-! The Picard comparison on the actual smooth projective threefolds. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- On a smooth projective roof the computed Picard equality gives the
strict discrepancy along the prime divisor with the specified ideal. -/
theorem canonicalDifferenceAlong_of_picard {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    [IsModification p] [IsModification q]
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    {I : W.scheme.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    {r : ℕ} (hr : r ≠ 0)
    (h : LineBundleClass.pullback q (LineBundleClass.mk Y.canonicalLineBundle) =
      LineBundleClass.pullback p (LineBundleClass.mk X.canonicalLineBundle) *
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ r) :
    ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = I ∧ CanonicalDifferenceAlong X Y W p q r F hF := by
  let F := Scheme.CartierDivisor.ofEffectiveCartier hI
  have hF : F.IsEffective := Scheme.CartierDivisor.isEffective_ofEffectiveCartier hI
  have hFI : hF.sectionsIdealSheaf = I :=
    (DKInequality.Scheme.CartierDivisor.IsEffective.sectionsIdealSheaf_eq_idealSheaf hF).trans
      (Scheme.CartierDivisor.idealSheaf_isEffective_ofEffectiveCartier hI)
  have : IsIntegral hF.sectionsIdealSheaf.subscheme := by rw [hFI]; infer_instance
  refine ⟨F, hF, hFI, canonicalDifferenceAlong_of_iso X Y W p q hp hq hr F hF ?_⟩
  have h2 : LineBundleClass.mk (r • F).toInvertibleSheaf =
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ r := by
    refine Eq.trans (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
      ⟨eqToIso (r • F).toInvertibleSheaf_obj.symm⟩).symm ?_
    apply Additive.ofMul.injective
    rw [← Scheme.CartierDivisor.toLineBundleClassHom_apply, map_nsmul,
      Scheme.CartierDivisor.toLineBundleClassHom_apply, ofMul_pow,
      show F.toLineBundleClass = _ from Scheme.CartierDivisor.toLineBundleClass_ofEffectiveCartier hI]
  rw [← h2, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    ← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  let M := (InvertibleSheaf.pullback p).obj X.canonicalLineBundle
  let N := (InvertibleSheaf.pullback q).obj Y.canonicalLineBundle
  have hp' : M.obj = (Scheme.Modules.pullback p).obj X.canonicalSheaf := by simp [M]
  have hq' : N.obj = (Scheme.Modules.pullback q).obj Y.canonicalSheaf := by simp [N]
  rw [← hp', ← hq', ← (r • F).toInvertibleSheaf_obj]
  exact ⟨e ≪≫ M.tensorProductObjIso _⟩

theorem canonicalDifferenceAlong_two_of_picard {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    [IsModification p] [IsModification q]
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    {I : W.scheme.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    (h : LineBundleClass.pullback q (LineBundleClass.mk Y.canonicalLineBundle) =
      LineBundleClass.pullback p (LineBundleClass.mk X.canonicalLineBundle) *
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ 2) :
    ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = I ∧ CanonicalDifferenceAlong X Y W p q 2 F hF :=
  canonicalDifferenceAlong_of_picard X Y W p q hp hq hI (by decide) h

universe u

section Integral

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p) (m : ℕ)
  (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

include hab in
/-- The restriction of the transformed projective bundle to the exceptional
curve is integral. It is a projective line bundle over a projective line. -/
theorem threefoldTargetExceptional_integral [SmoothOfRelativeDimension 2 p] :
    IsIntegral (threefoldTargetExceptional o m a b hV) := by
  obtain ⟨e, _⟩ := threefoldExceptional_projectiveLine o
  have : IsIntegral (threefoldExceptional o) := IsIntegral.of_isIso e.hom
  let V : FiniteLocallyFreeSheaf (threefoldBlownUpBase o) :=
    ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩
  let i := threefoldExceptionalι o
  let Q := FiniteLocallyFreeSheaf.dual V
  let L := (FiniteLocallyFreeSheaf.pullback i).obj Q
  have hr : ∀ x, L.rank x = 2 := fun x ↦
    (FiniteLocallyFreeSheaf.rank_pullback_apply i Q x).trans
      ((finiteLocallyFree_rank_dual V _).trans
        (threefoldElementaryKernel_rank_of_noCommonZero o (threefoldExceptionalTwist o m) a b hV hab _))
  let E : FiniteLocallyFreeSheaf.FixedRank (threefoldExceptional o) 2 :=
    ⟨L, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr hr⟩
  let d := relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra (threefoldExceptional o)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackToQuasicoherentIso i).app Q))
  have h := symmetricProj_rankTwo_integral E
  exact IsIntegral.of_isIso (h := h) d.hom

include hV in
/-- The exceptional ideal of the blowup at the signed section defines
an integral closed subscheme. -/
theorem threefoldFirstExceptional_integral [SmoothOfRelativeDimension 2 p] :
    IsIntegral ((threefoldCenterIdeal o a b hab).comap
      (threefoldFirstResolutionToIntermediate o a b hab)).subscheme := by
  obtain ⟨_, _, _, s, _, _, _, _, _, _, _, _, hs, _⟩ :=
    threefoldFirstResolution_targetBlowup_divisors o m a b hV hab
  have := threefoldTargetExceptional_integral o m a b hV hab
  rw [← hs]
  exact inferInstanceAs (IsIntegral s.image)

/-- The intermediate product has pure relative dimension three. -/
theorem threefoldIntermediate_smoothOfRelativeDimension [SmoothOfRelativeDimension 2 p] :
    SmoothOfRelativeDimension 3 (threefoldIntermediateToField o) := by
  have := threefoldBaseBlowup_smooth o
  have : SmoothOfRelativeDimension 1 (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) :=
    projectiveLine.smoothOfRelativeDimension k
  change SmoothOfRelativeDimension (1 + 2) (pullback.fst (threefoldBaseBlowupMap o ≫ p)
    (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫ threefoldBaseBlowupMap o ≫ p)
  infer_instance

end Integral

variable (σ : LineSection threefoldSurfaceLine)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
  (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))

/-- The original product as a smooth projective complex variety. -/
@[expose] def threefoldSourceVariety : SmoothProjectiveComplex 3 := by
  have : IsLocallyNoetherian (threefoldSurface σ) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  exact ⟨threefoldExampleSource σ, threefoldExampleSourceToComplex σ,
    threefoldSource_integral (threefoldSurfaceToComplex σ), threefoldExampleSource_smooth σ,
    threefoldExampleSource_projective σ⟩

/-- The transformed projective bundle as a smooth projective complex variety. -/
@[expose] def threefoldTargetVariety
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (h : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) : SmoothProjectiveComplex 3 := by
  have := threefoldBaseBlowup_smooth o
  exact ⟨threefoldExampleTarget σ o m a b hV, threefoldExampleTargetToComplex σ o m a b hV,
    threefoldExampleTarget_integral σ o m a b hV h,
    threefoldTarget_smoothOfRelativeDimension o m a b hV
      (threefoldElementaryKernel_rank_of_noCommonZero o (threefoldExceptionalTwist o m) a b hV h),
    threefoldExampleTarget_projective σ o m a b hV⟩

/-- The common resolution as a smooth projective complex variety. -/
@[expose] def threefoldResolutionVariety
    (h : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) : SmoothProjectiveComplex 3 := by
  have hS := threefoldSurface_projective σ
  exact ⟨threefoldFirstResolution o a b h,
    threefoldFirstResolutionToIntermediate o a b h ≫ threefoldIntermediateToField o,
    threefoldFirstResolution_integral o a b h hS,
    threefoldFirstResolution_smoothOfRelativeDimension o a b h hS,
    threefoldFirstResolution_projective o a b h hS⟩

variable (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

/-- The canonical comparison on the common graph follows from the canonical
image computations on the source product and the transformed bundle.
The prime divisor is specified by the ideal of the signed section pulled
back to the first resolution. -/
theorem threefoldCanonicalDifference_of_sourceImage
    (q : threefoldFirstResolution o a b hab ⟶ threefoldExampleTarget σ o m a b hV)
    (d : threefoldFirstResolution o a b hab ≅ (threefoldTargetCenterIdeal o m a b hV).blowup)
    [IsModification q]
    (hq : q ≫ threefoldExampleTargetToComplex σ o m a b hV =
      threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o)
    (hd : d.hom ≫ (threefoldTargetCenterIdeal o m a b hV).blowupToBase = q)
    (hP : (threefoldTargetCenterIdeal o m a b hV).comap q = (threefoldStrictTransformι o a b hab).ker)
    (I : (threefoldExampleSource σ).IdealSheafData)
    (d₀ : threefoldIntermediate o ≅ I.blowup)
    (hd₀ : d₀.hom ≫ I.blowupToBase = threefoldIntermediateToSource o)
    (hI : I.comap (threefoldIntermediateToSource o) = (threefoldExceptionalProductι o).ker)
    (hβ : letI : (threefoldExampleSource σ).Over (Spec (.of ℂ)) :=
      ⟨threefoldExampleSourceToComplex σ⟩; CanonicalPicard.BlowupImage ℂ 3 I) :
    let X := threefoldSourceVariety σ
    let Y := threefoldTargetVariety σ o m a b hV hab
    let W := threefoldResolutionVariety σ o m a b hab
    let p := threefoldFirstResolutionToSource o a b hab
    let u := threefoldFirstResolutionToIntermediate o a b hab
    let K := threefoldCenterIdeal o a b hab
    ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = K.comap u ∧
      CanonicalDifferenceAlong X Y W p q 2 F hF := by
  intro X Y W p u K
  let J := threefoldTargetCenterIdeal o m a b hV
  let U := threefoldIntermediate o
  let β := threefoldIntermediateToSource o
  let D := (threefoldExceptionalProductι o).ker
  let _ : U.Over (Spec (.of ℂ)) := ⟨threefoldIntermediateToField o⟩
  have hU : IsIntegral U := threefoldIntermediate_integral o
  have hU' : SmoothOfRelativeDimension 3 (U ↘ Spec (.of ℂ)) :=
    threefoldIntermediate_smoothOfRelativeDimension o
  have hX : SmoothOfRelativeDimension 3 (X.scheme ↘ Spec (.of ℂ)) := X.smoothDimension
  have hY : SmoothOfRelativeDimension 3 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have hW : SmoothOfRelativeDimension 3 (W.scheme ↘ Spec (.of ℂ)) := W.smoothDimension
  have hPc : (J.comap q).IsEffectiveCartier := by
    rw [← hd, Scheme.IdealSheafData.comap_comp]
    exact J.isEffectiveCartier_comap_blowupToBase.comap _
  have hFc : (K.comap u).IsEffectiveCartier := K.isEffectiveCartier_comap_blowupToBase
  have hu : β ≫ X.toBase = threefoldIntermediateToField o := by
    change threefoldIntermediateToSource o ≫ threefoldExampleSourceToComplex σ = _
    rw [threefoldExampleSourceToComplex, ← Category.assoc,
      (threefoldIntermediateToSource_isPullback o).w, Category.assoc]
  have hp : p ≫ X.toBase = W.toBase := by
    change (u ≫ β) ≫ X.toBase = u ≫ threefoldIntermediateToField o
    rw [Category.assoc, hu]
  have hpmod : IsModification p :=
    threefoldFirstResolutionToSource_modification o a b hab (threefoldSurface_projective σ)
  have hprime : IsIntegral (K.comap u).subscheme :=
    threefoldFirstExceptional_integral o m a b hV hab
  have hD : D.IsEffectiveCartier := threefoldExceptionalProduct_isEffectiveCartier o
  have ht : D.comap u = J.comap q * K.comap u := by
    rw [show J.comap q = _ from hP, mul_comm]
    exact threefoldStrictTransform_totalTransform o a b hab
  have hβ' := CanonicalPicard.canonical_class_blowup ℂ 3 (X := U) (Y := X.scheme)
    β hu I d₀ hd₀ hD hI hβ
  have hu' := CanonicalPicard.canonical_class_blowup ℂ 3 (X := W.scheme) (Y := U)
    u rfl K (Iso.refl _) (Category.id_comp _) hFc rfl (threefoldCenterIdeal_blowupImage o a b hab)
  have hC : CanonicalPicard.BlowupImage ℂ 3 (Y := Y.scheme) J :=
    threefoldTargetBlowupCanonicalMap_image_eq_exceptional o m a b hV hab
  have hq' := CanonicalPicard.canonical_class_blowup ℂ 3 (X := W.scheme) (Y := Y.scheme)
    q hq J d hd hPc rfl hC
  have h := CanonicalPicard.discrepancy_two β u q _ _ _ _ hD hPc hFc ht hβ' hu' hq'
  exact canonicalDifferenceAlong_two_of_picard X Y W p q hp hq hFc h

end DKInequality
