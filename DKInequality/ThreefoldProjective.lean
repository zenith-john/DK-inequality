module

public import DKInequality.AbelianPolarizations
public import DKInequality.HigherDimensional
public import DKInequality.SectionZeroLocus
public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.ThreefoldExceptionalSections
public import DKInequality.ThreefoldKernelGluing
public import DKInequality.ThreefoldPointBlowupSmooth
public import DKInequality.ThreefoldResolution
public import DKInequality.ThreefoldTarget
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-! The threefold construction over the explicit abelian threefold, parametrized by a
section of the cube of the hyperplane line bundle and the elementary-transform sections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

public section

namespace DKInequality

noncomputable section

/-- The bundle of the linear system `|3H|` on the abelian threefold. -/
abbrev threefoldSurfaceLine : InvertibleSheaf threefoldAbelianBase.toScheme :=
  threefoldHyperplane.tensorPow 3

/-- In the Noether–Lefschetz application, the linear system `|3H|` has a nonzero section. -/
theorem threefoldSurfaceLine_exists_section : ∃ σ : Γ(threefoldSurfaceLine.obj, ⊤), σ ≠ 0 := by
  have h := threefoldHyperplane_globallyGenerated.tensorPow 3
  obtain ⟨s, hs⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp h) threefoldAbelianBase.zeroPoint
  refine ⟨s, fun hz ↦ ?_⟩
  rw [hz, Scheme.Modules.nonvanishingLocus_zero] at hs
  exact hs

variable (σ : LineSection threefoldSurfaceLine)

/-- The surface candidate is the zero scheme of the supplied section of `𝒪(3H)`. -/
abbrev threefoldSurface : Scheme := sectionZeroLocus threefoldSurfaceLine σ

/-- The inclusion of the surface into the abelian threefold. -/
abbrev threefoldSurfaceInclusion : threefoldSurface σ ⟶ threefoldAbelianBase.toScheme :=
  (sectionZeroIdeal threefoldSurfaceLine σ).subschemeι

/-- The structure map of the surface over ℂ. -/
@[expose] def threefoldSurfaceToComplex : threefoldSurface σ ⟶ Spec (.of ℂ) :=
  threefoldSurfaceInclusion σ ≫ threefoldAbelianBase.toOver.hom

/-- Every member of the chosen linear system is projective with its given map to ℂ. -/
theorem threefoldSurface_projective :
    @Scheme.IsProjectiveOver ℂ _ (threefoldSurface σ) ⟨threefoldSurfaceToComplex σ⟩ := by
  let _ : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
    abelianVarietyOver threefoldAbelianBase
  let _ : (threefoldSurface σ).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩
  have : threefoldAbelianBase.toScheme.IsProjectiveOver ℂ := threefoldAbelianBase_projective
  have : (threefoldSurfaceInclusion σ).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ (threefoldSurfaceInclusion σ)

instance : IsProper (threefoldSurfaceToComplex σ) := by
  unfold threefoldSurfaceToComplex
  infer_instance

/-- The restriction of `𝒪(3H)` to its zero scheme is ample. -/
theorem threefoldSurfaceLineRestriction_ample :
    (LineBundleClass.mk ((InvertibleSheaf.pullback (threefoldSurfaceInclusion σ)).obj
      threefoldSurfaceLine)).IsAmple := by
  have : threefoldAbelianBase.toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
  have := QuasiCompact.compactSpace_of_compactSpace (threefoldSurfaceToComplex σ)
  exact ((threefoldHyperplane_hasAffineNonvanishingCover.tensorPow_succ 2).pullback
    (threefoldSurfaceInclusion σ)).isAmple

/-- The specific zero scheme of a nonzero section is effective Cartier, with
ideal line bundle of class `𝒪(-3H)`. -/
theorem threefoldSurface_cartier (hσ : σ ≠ 0) :
    ∃ hI : (sectionZeroIdeal threefoldSurfaceLine σ).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk threefoldHyperplane ^ 3)⁻¹ := by
  let L := threefoldSurfaceLine
  let e : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ _) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let ψ := (Scheme.Modules.dualHomUnitEquiv L.obj).symm σ
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hσ
    rw [← (Scheme.Modules.dualHomUnitEquiv L.obj).apply_symm_apply σ]
    change Scheme.Modules.dualHomUnitEquiv L.obj ψ = 0
    rw [hz, Scheme.Modules.dualHomUnitEquiv_zero]
  have hφ : e.hom ≫ ψ ≠ 0 := fun h ↦ hψ ((Limits.comp_eq_zero_iff_of_epi e.hom).mp h)
  have := (InvertibleSheaf.dual L).mono_of_ne_zero_to_unit _ hφ
  let hI := (InvertibleSheaf.dual L).isEffectiveCartier_imageIdealSheaf (e.hom ≫ ψ)
  refine ⟨hI, ?_⟩
  have hClass := (InvertibleSheaf.dual L).mk_toInvertibleSheaf_imageIdealSheaf (e.hom ≫ ψ)
  exact hClass.trans ((LineBundleClass.inv_mk L).symm.trans
    (congrArg Inv.inv (LineBundleClass.mk_tensorPow threefoldHyperplane 3)))

/-- The source `X = Σ × ℙ¹` over the explicit abelian threefold. -/
abbrev threefoldExampleSource : Scheme := threefoldProduct (threefoldSurfaceToComplex σ)

/-- The structure map of the source over ℂ. -/
@[expose] def threefoldExampleSourceToComplex : threefoldExampleSource σ ⟶ Spec (.of ℂ) :=
  pullback.fst (threefoldSurfaceToComplex σ) (TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)) ≫
    threefoldSurfaceToComplex σ

/-- The actual source scheme in the threefold construction is projective over ℂ. -/
theorem threefoldExampleSource_projective :
    @Scheme.IsProjectiveOver ℂ _ (threefoldExampleSource σ)
      ⟨threefoldExampleSourceToComplex σ⟩ :=
  projectiveSpaceProduct_projective (threefoldSurfaceToComplex σ) 1
    (threefoldSurface_projective σ)

instance : IsProper (threefoldExampleSourceToComplex σ) := by
  unfold threefoldExampleSourceToComplex
  infer_instance

theorem threefoldExampleSource_smooth
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] :
    SmoothOfRelativeDimension 3 (threefoldExampleSourceToComplex σ) := by
  unfold threefoldExampleSourceToComplex
  have : SmoothOfRelativeDimension 1 (TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)) :=
    projectiveLine.smoothOfRelativeDimension ℂ
  change SmoothOfRelativeDimension (1 + 2) _
  infer_instance

variable (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

/-- The target `Y` of the same family, formed from the actual transform kernel. -/
abbrev threefoldExampleTarget (m : ℕ) (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)) : Scheme :=
  threefoldTarget o m s₁ s₂ hV

/-- The structure map of the target over ℂ. -/
@[expose]
def threefoldExampleTargetToComplex (m : ℕ) (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)) :
    threefoldExampleTarget σ o m s₁ s₂ hV ⟶ Spec (.of ℂ) :=
  threefoldTargetProjection o m s₁ s₂ hV ≫
    threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ

theorem threefoldExampleTarget_proper
    (m : ℕ) (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)) :
    IsProper (threefoldExampleTargetToComplex σ o m s₁ s₂ hV) := by
  have : IsLocallyNoetherian (threefoldSurface σ) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  exact threefoldTarget_isProper o m s₁ s₂ hV

/-- Each smooth surface member and rational center give a proper
elementary-transform target for every positive parameter. -/
theorem threefoldExampleTarget_exists
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] {m : ℕ} (hm : 0 < m) :
    ∃ (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)),
      (let L := threefoldExceptionalTwist o m; let _ := L.property;
        L.obj.nonvanishingLocus s₁ ⊔ L.obj.nonvanishingLocus s₂ = ⊤) ∧
      IsProper (threefoldExampleTargetToComplex σ o m s₁ s₂ hV) := by
  obtain ⟨s₁, s₂, h⟩ := threefoldExceptionalTwist_sections o hm
  have hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o
    (threefoldExceptionalTwist o m) s₁ s₂ h
  exact ⟨s₁, s₂, hV, h, threefoldExampleTarget_proper σ o m s₁ s₂ hV⟩

/-- Every smooth surface member with a rational center gives a smooth proper
threefold target for each positive elementary-transform parameter. -/
theorem threefoldExampleTarget_smooth_proper
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] {m : ℕ} (hm : 0 < m) :
    ∃ (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)),
      (let L := threefoldExceptionalTwist o m; let _ := L.property;
        L.obj.nonvanishingLocus s₁ ⊔ L.obj.nonvanishingLocus s₂ = ⊤) ∧
      SmoothOfRelativeDimension 3 (threefoldExampleTargetToComplex σ o m s₁ s₂ hV) ∧
      IsProper (threefoldExampleTargetToComplex σ o m s₁ s₂ hV) := by
  obtain ⟨s₁, s₂, h⟩ := threefoldExceptionalTwist_sections o hm
  have hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o
    (threefoldExceptionalTwist o m) s₁ s₂ h
  have hRank := threefoldElementaryKernel_rank_of_noCommonZero o
    (threefoldExceptionalTwist o m) s₁ s₂ hV h
  have := threefoldBaseBlowup_smooth o
  refine ⟨s₁, s₂, hV, h, ?_, threefoldExampleTarget_proper σ o m s₁ s₂ hV⟩
  exact threefoldTarget_smoothOfRelativeDimension o m s₁ s₂ hV hRank

/-- Every target coming from generating sections over an integral smooth
surface member is an integral scheme. -/
theorem threefoldExampleTarget_integral [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (m : ℕ) (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂))
    (h : let L := threefoldExceptionalTwist o m; let _ := L.property;
      L.obj.nonvanishingLocus s₁ ⊔ L.obj.nonvanishingLocus s₂ = ⊤) :
    IsIntegral (threefoldExampleTarget σ o m s₁ s₂ hV) := by
  have := threefoldBlownUpBase_integral o
  exact threefoldTarget_integral o m s₁ s₂ hV
    (threefoldElementaryKernel_rank_of_noCommonZero o
      (threefoldExceptionalTwist o m) s₁ s₂ hV h)

end
end DKInequality
