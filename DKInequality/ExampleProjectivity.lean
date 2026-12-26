module

public import DKInequality.FourfoldAbelianIncidence
public import DKInequality.ProjectiveSchemeBundles
public import DKInequality.ThreefoldProjective
public import DKInequality.ThreefoldFirstResolutionGeometry
public import DKInequality.ThreefoldFirstResolutionSmooth
public import DKInequality.ThreefoldOpenGraph
public import DKInequality.ThreefoldAmbientGraphBlowup
public import DKInequality.ManuscriptStatements
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! Projectivity of the blowups and the elementary-transform target in the examples. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

variable (σ : LineSection threefoldSurfaceLine)
variable (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

theorem threefoldExampleBaseBlowup_projective :
    @Scheme.IsProjectiveOver ℂ _ (threefoldBlownUpBase o)
      ⟨threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ⟩ :=
  blowup_projective (threefoldSurfaceToComplex σ) (threefoldSurface_projective σ) (threefoldPointIdeal o)

theorem threefoldExampleTarget_projective
    (m : ℕ) (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)) :
    @Scheme.IsProjectiveOver ℂ _ (threefoldExampleTarget σ o m s₁ s₂ hV)
      ⟨threefoldExampleTargetToComplex σ o m s₁ s₂ hV⟩ := by
  let V : FiniteLocallyFreeSheaf (threefoldBlownUpBase o) :=
    ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂, hV⟩
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent _).obj (FiniteLocallyFreeSheaf.dual V)
  have : F.obj.IsFinitePresentation := (FiniteLocallyFreeSheaf.dual V).property.2
  have : F.obj.IsFiniteType := inferInstance
  unfold threefoldExampleTargetToComplex
  exact symmetricRelativeProj_projective (threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ)
    (threefoldExampleBaseBlowup_projective σ o) F

/-- Every integral smooth surface member and rational center give an integral smooth
projective threefold target for each positive elementary-transform parameter. -/
theorem threefoldExampleTarget_exists_smooth_projective [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] {m : ℕ} (hm : 0 < m) :
    ∃ (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)),
      (let L := threefoldExceptionalTwist o m; let _ := L.property
        L.obj.nonvanishingLocus s₁ ⊔ L.obj.nonvanishingLocus s₂ = ⊤) ∧
      IsIntegral (threefoldExampleTarget σ o m s₁ s₂ hV) ∧
      SmoothOfRelativeDimension 3 (threefoldExampleTargetToComplex σ o m s₁ s₂ hV) ∧
      @Scheme.IsProjectiveOver ℂ _ (threefoldExampleTarget σ o m s₁ s₂ hV)
        ⟨threefoldExampleTargetToComplex σ o m s₁ s₂ hV⟩ := by
  obtain ⟨s₁, s₂, hV, hcover, hsmooth, _⟩ := threefoldExampleTarget_smooth_proper σ o hm
  exact ⟨s₁, s₂, hV, hcover, threefoldExampleTarget_integral σ o m s₁ s₂ hV hcover,
    hsmooth, threefoldExampleTarget_projective σ o m s₁ s₂ hV⟩

omit o in
/-- An integral surface member contains a complex point, which can be used as the
center of its point blowup. -/
theorem threefoldSurface_has_rationalPoint [IsIntegral (threefoldSurface σ)] :
    Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (threefoldSurface σ))
  obtain ⟨p, hp, _⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
    (threefoldSurfaceToComplex σ) ⟨x, Set.mem_univ x⟩
  exact ⟨Over.homMk p hp⟩

/-- The first resolution of the concrete complex construction, with the
dimension and geometry required of a roof in the manuscript statement. -/
@[expose] def threefoldExampleFirstResolutionVariety [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    {L : InvertibleSheaf (threefoldExceptional o)} (a b : Γ(L.obj, ⊤))
    (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :
    SmoothProjectiveComplex 3 where
  scheme := threefoldFirstResolution o a b hab
  toBase := threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o
  integral := threefoldFirstResolution_integral o a b hab (threefoldSurface_projective σ)
  smoothDimension := threefoldFirstResolution_smoothOfRelativeDimension o a b hab
    (threefoldSurface_projective σ)
  projective := threefoldFirstResolution_projective o a b hab (threefoldSurface_projective σ)

omit o in
/-- Given an integral smooth surface member, the same pair of exceptional sections for
`m = 1` constructs the smooth projective target and the first presentation of the roof. -/
theorem threefoldExample_one [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] :
    ∃ o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ),
      let L := threefoldExceptionalTwist o 1
      ∃ (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
        (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L a b)),
        IsIntegral (threefoldExampleTarget σ o 1 a b hV) ∧
        SmoothOfRelativeDimension 3 (threefoldExampleTargetToComplex σ o 1 a b hV) ∧
        @Scheme.IsProjectiveOver ℂ _ (threefoldExampleTarget σ o 1 a b hV)
          ⟨threefoldExampleTargetToComplex σ o 1 a b hV⟩ ∧
        IsIntegral (threefoldFirstResolution o a b hab) ∧
        @Scheme.IsProjectiveOver ℂ _ (threefoldFirstResolution o a b hab)
          ⟨threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o⟩ ∧
        IsModification (threefoldFirstResolutionToSource o a b hab) := by
  obtain ⟨o⟩ := threefoldSurface_has_rationalPoint σ
  obtain ⟨a, b, hV, hab, hInt, hSmooth, hProj⟩ :=
    threefoldExampleTarget_exists_smooth_projective σ o (m := 1) Nat.one_pos
  have hS := threefoldSurface_projective σ
  exact ⟨o, a, b, hab, hV, hInt, hSmooth, hProj,
    threefoldFirstResolution_integral o a b hab hS, threefoldFirstResolution_projective o a b hab hS,
    threefoldFirstResolutionToSource_modification o a b hab hS⟩

/-- For the complex construction, the projective graph closure has modifications to
the actual product source and the actual elementary-transform target. -/
theorem threefoldExampleGraph_projective_modifications [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    @Scheme.IsProjectiveOver ℂ _ (threefoldTransformGraph o m a b hV)
      ⟨threefoldTransformGraphToIntermediate o m a b hV ≫ threefoldIntermediateToField o⟩ ∧
    IsModification (threefoldTransformGraphToSource o m a b hV) ∧
    IsModification (threefoldTransformGraphToTarget o m a b hV) := by
  refine ⟨threefoldTransformGraph_projective o m a b hV (threefoldSurface_projective σ) ?_,
    threefoldTransformGraphToSource_modification o m a b hV hab,
    (threefoldTransformGraph_modifications o m a b hV hab).1⟩
  exact threefoldExampleTarget_projective σ o m a b hV

set_option backward.isDefEq.respectTransparency false in
/-- The ambient graph for the complex abelian construction is a projective
roof and is the blowup of the target center, over the target. -/
theorem threefoldExampleAmbientGraph_projective_modifications [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    let G := threefoldAmbientTransformGraph o m a b hV
    let q := threefoldAmbientTransformGraphToTarget o m a b hV
    let y := threefoldExampleTargetToComplex σ o m a b hV
    let J := threefoldTargetCenterIdeal o m a b hV
    @Scheme.IsProjectiveOver ℂ _ G ⟨q ≫ y⟩ ∧
      IsModification (threefoldAmbientTransformGraphToIntermediate o m a b hV ≫
        threefoldIntermediateToSource o) ∧ IsModification q ∧
      ∃ e : G ≅ J.blowup, e.hom ≫ J.blowupToBase = q := by
  intro G q y J
  obtain ⟨e, he⟩ := threefoldAmbientTransformGraph_iso_targetCenterBlowup o m a b hV hab
  refine ⟨?_, threefoldAmbientTransformGraphToSource_modification o m a b hV hab,
    (threefoldAmbientTransformGraph_modifications o m a b hV hab).1, e, he⟩
  have : @Scheme.IsProjectiveOver ℂ _ J.blowup ⟨J.blowupToBase ≫ y⟩ :=
    blowup_projective y (threefoldExampleTarget_projective σ o m a b hV) J
  let _ : J.blowup.Over (Spec (.of ℂ)) := ⟨J.blowupToBase ≫ y⟩
  let _ : G.Over (Spec (.of ℂ)) := ⟨q ≫ y⟩
  have : e.hom.IsOver (Spec (.of ℂ)) := ⟨by
    change e.hom ≫ (J.blowupToBase ≫ y) = q ≫ y
    rw [← Category.assoc, he]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ e.hom

namespace ProjectiveFourfold

local notation "a" => fourfoldAbelianBase.toOver.hom

/-- The fourfold target obtained by blowing up the prescribed incidence center is
projective over ℂ. -/
theorem abelianBlownUpIncidence_projective (f : AbelianSectionMatrix) :
    @Scheme.IsProjectiveOver ℂ _ (abelianBlownUpIncidence f) ⟨blownUpIncidenceToBase a f ≫ a⟩ := by
  have h := blowup_projective (imageIncidenceToBase a f ≫ a)
    (abelianIncidences_projective f).1 (centerIdeal a f)
  change @Scheme.IsProjectiveOver ℂ _ (abelianBlownUpIncidence f)
    ⟨((centerIdeal a f).blowupToBase ≫ imageIncidenceToBase a f) ≫ a⟩
  rw [Category.assoc]
  exact h

/-- The candidate roof obtained by blowing up the strict transform in the
simultaneous incidence scheme is projective over ℂ. -/
theorem abelianCommonRoof_projective (f : AbelianSectionMatrix) :
    @Scheme.IsProjectiveOver ℂ _ (abelianCommonRoof f)
      ⟨(strictCenterIdeal a f).blowupToBase ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a⟩ :=
  blowup_projective (simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a)
    (abelianSimultaneousIncidence_projective f) (strictCenterIdeal a f)

end ProjectiveFourfold
end DKInequality
end
