module

public import DKInequality.ThreefoldAmbientDoubleBlowup
public import DKInequality.ThreefoldAmbientSourceCenterNaturality
public import DKInequality.ExampleProjectivity

/-! The common resolution in the product coordinates of the threefold construction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u

section General

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p) (m : ℕ)
  (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

/-- The graph is the blowup of the original product along the signed section. -/
theorem threefoldAmbientTransformGraph_iso_firstResolution :
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ threefoldFirstResolution o a b hab,
      e.hom ≫ threefoldFirstResolutionToIntermediate o a b hab =
        threefoldAmbientTransformGraphToIntermediate o m a b hV :=
  threefoldAmbientTransformGraph_iso_firstResolution_of_section o m a b hV hab
    (threefoldAmbientSourceCenterι_comp_iso o a b hab)

set_option backward.isDefEq.respectTransparency false in
/-- Both projections to the blown-up surface agree on the graph. -/
theorem threefoldAmbientTransformGraph_over :
    threefoldAmbientTransformGraphToTarget o m a b hV ≫ threefoldTargetProjection o m a b hV =
      threefoldAmbientTransformGraphToIntermediate o m a b hV ≫
        pullback.fst (threefoldBaseBlowupMap o ≫ p)
          (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) := by
  rw [threefoldAmbientTransformGraphToIntermediate, Category.assoc,
    (threefoldAmbientProjectiveIsoIntermediate o).property]
  exact graphClosureFst_comp _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- On the first resolution itself, the other projection is a modification
and exhibits this same scheme as the blowup of the target center. -/
theorem threefoldFirstResolution_targetBlowup [SmoothOfRelativeDimension 2 p] :
    let W := threefoldFirstResolution o a b hab
    let J := threefoldTargetCenterIdeal o m a b hV
    ∃ (q : W ⟶ threefoldTarget o m a b hV) (e : W ≅ threefoldAmbientTransformGraph o m a b hV)
      (d : W ≅ J.blowup),
      e.hom ≫ threefoldAmbientTransformGraphToIntermediate o m a b hV =
        threefoldFirstResolutionToIntermediate o a b hab ∧
      e.hom ≫ threefoldAmbientTransformGraphToTarget o m a b hV = q ∧
      d.hom ≫ J.blowupToBase = q ∧ IsModification q ∧
      q ≫ threefoldTargetProjection o m a b hV =
        threefoldFirstResolutionToIntermediate o a b hab ≫
        pullback.fst (threefoldBaseBlowupMap o ≫ p) (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) := by
  intro W J
  obtain ⟨e, he⟩ := threefoldAmbientTransformGraph_iso_firstResolution o m a b hV hab
  obtain ⟨d, hd⟩ := threefoldAmbientTransformGraph_iso_targetCenterBlowup o m a b hV hab
  have : IsModification (threefoldAmbientTransformGraphToTarget o m a b hV) :=
    (threefoldAmbientTransformGraph_modifications o m a b hV hab).1
  refine ⟨e.inv ≫ threefoldAmbientTransformGraphToTarget o m a b hV, e.symm, e.symm ≪≫ d,
    ?_, rfl, ?_, inferInstance, ?_⟩
  · rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]
  · rw [Iso.trans_hom, Category.assoc, hd, Iso.symm_hom]
  · rw [Category.assoc, threefoldAmbientTransformGraph_over, ← he, Category.assoc, Iso.inv_hom_id_assoc]

end General

set_option backward.isDefEq.respectTransparency false in
/-- For any smooth integral member of the specified linear system and each
positive twist, the two modifications have the same smooth projective source. -/
theorem threefoldExample_commonResolution (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    {m : ℕ} (hm : 0 < m) :
    ∃ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
      (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
        (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
      let X := threefoldExampleSource σ
      let x := threefoldExampleSourceToComplex σ
      let W := threefoldFirstResolution o a b hab
      let w := threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o
      let Y := threefoldExampleTarget σ o m a b hV
      let y := threefoldExampleTargetToComplex σ o m a b hV
      let J := threefoldTargetCenterIdeal o m a b hV
      IsIntegral X ∧ SmoothOfRelativeDimension 3 x ∧ @Scheme.IsProjectiveOver ℂ _ X ⟨x⟩ ∧
      IsIntegral Y ∧ SmoothOfRelativeDimension 3 y ∧ @Scheme.IsProjectiveOver ℂ _ Y ⟨y⟩ ∧
      IsIntegral W ∧ SmoothOfRelativeDimension 3 w ∧ @Scheme.IsProjectiveOver ℂ _ W ⟨w⟩ ∧
      IsModification (threefoldFirstResolutionToSource o a b hab) ∧
      threefoldFirstResolutionToSource o a b hab ≫ x = w ∧
      ∃ (q : W ⟶ Y) (d : W ≅ J.blowup), IsModification q ∧ q ≫ y = w ∧ d.hom ≫ J.blowupToBase = q := by
  obtain ⟨o⟩ := threefoldSurface_has_rationalPoint σ
  obtain ⟨a, b, hV, hab, hY, hy, hp⟩ := threefoldExampleTarget_exists_smooth_projective σ o hm
  obtain ⟨q, _, d, _, _, hd, hq, hbase⟩ := threefoldFirstResolution_targetBlowup o m a b hV hab
  have hS := threefoldSurface_projective σ
  have : IsLocallyNoetherian (threefoldSurface σ) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  refine ⟨o, a, b, hab, hV, threefoldSource_integral (threefoldSurfaceToComplex σ),
    threefoldExampleSource_smooth σ, threefoldExampleSource_projective σ,
    hY, hy, hp, threefoldFirstResolution_integral o a b hab hS,
    threefoldFirstResolution_smoothOfRelativeDimension o a b hab hS,
    threefoldFirstResolution_projective o a b hab hS, threefoldFirstResolutionToSource_modification o a b hab hS,
    ?_, q, d, hq, ?_, hd⟩
  · rw [threefoldFirstResolutionToSource, threefoldExampleSourceToComplex, Category.assoc,
      ← Category.assoc (threefoldIntermediateToSource o), (threefoldIntermediateToSource_isPullback o).w,
      Category.assoc]
  rw [threefoldExampleTargetToComplex, ← Category.assoc, hbase, Category.assoc]

end DKInequality