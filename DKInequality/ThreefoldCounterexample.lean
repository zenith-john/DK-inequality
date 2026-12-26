module

public import DKInequality.PicardLiftingExistence
public import DKInequality.PicardAlgebraizationUniform
public import DKInequality.VeryGeneralPolynomial

/-! The threefold counterexamples. The Picard argument uses only the
restriction map for the particular divisor on E³ constructed here. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open DKInequality.PicardAlgebraization DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option autoImplicit false

/-- Choose the twist before choosing the thickening. No compatibility
between the lifts to different infinitesimal orders is needed. -/
theorem threefoldSurface_picard_of_formal_lifts (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (hσ : σ ≠ 0) (hf : ∀ (n : ℕ) (hn : 0 < n), Function.Surjective
      (LineBundleClass.pullback (threefoldIntoThickening σ n hn))) :
    Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) := by
  intro z
  obtain ⟨B,rfl⟩ := LineBundleClass.mk_surjective z
  obtain ⟨C,hC⟩ := uniform_codimension σ hσ B
  obtain ⟨D,hD⟩ := uniform_codimension σ hσ B.dual
  obtain ⟨m,hm⟩ := threefoldSurface_algebraize_of_codimension σ hσ B C D
  let n := 2*m+1
  have hn : 0 < n := by unfold n; omega
  obtain ⟨y,hy⟩ := hf n hn (LineBundleClass.mk B)
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective y
  have hd : LineBundleClass.pullback (threefoldIntoThickening σ n hn) (LineBundleClass.mk L.dual) =
      LineBundleClass.mk B.dual := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,hy,LineBundleClass.inv_mk]
  obtain ⟨W,hW⟩ := hm m le_rfl n (by unfold n; omega) L hy (hC m n hn L hy) (hD m n hn L.dual hd)
  exact ⟨_,hW⟩

theorem threefoldSurface_exists_picard_surjective :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) := by
  obtain ⟨σ,hσ,hi,hs,ho,hf⟩ := threefoldSurface_exists_formal_lifts
  exact ⟨σ,hσ,hi,hs,ho,threefoldSurface_picard_of_formal_lifts σ hσ hf⟩

section Avoidance

local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

/-- Even after excluding any prescribed countable family of proper
polynomial zero sets, one surface works simultaneously for all points,
admissible parameters and generating pairs. The target map is the
second blowup map and the discrepancy uses the first blowup ideal. -/
theorem threefold_family_avoiding {N : ℕ}
    (c : Γ(threefoldSurfaceLine.obj, ⊤) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : ℕ → MvPolynomial (Fin N) ℂ) (hP : ∀ i, P i ≠ 0) :
    ∃ (σ : LineSection threefoldSurfaceLine) (_ : σ ≠ 0) (_ : IsIntegral (threefoldSurface σ))
      (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      (∀ i, MvPolynomial.eval (c (threefoldSurfaceLine.obj.unitHomEquivTop σ)) (P i) ≠ 0) ∧
      Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ),
        (m : ZMod 3) = 1 →
        (∃ a b : Γ((threefoldExceptionalTwist o m).obj, ⊤),
          (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) ∧
        ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
          let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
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
            CanonicalDifferenceAlong X Y W p q 2 F hF ∧ ¬ HasComplexDerivedEmbedding X Y := by
  obtain ⟨σ,hσ,hi,hs,ho,hv,havoid⟩ := VeryGeneral.exists_surface_avoiding c P hP
  have hf := threefoldSurface_formal_lifts_of_cover σ
    (PicardLifting.liftingCover_of_variations σ hσ hv)
  have hpic := threefoldSurface_picard_of_formal_lifts σ hσ hf
  refine ⟨σ,hσ,hi,hs,havoid,hpic,ho,fun o m hm ↦ ?_⟩
  have hpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  refine ⟨threefoldExceptionalTwist_sections o hpos,fun a b hab ↦ ?_⟩
  obtain ⟨q,d,F,hF,hd,he,hcan⟩ := threefold_primeDifference_for_sections σ o m a b hab
  exact ⟨q,d,F,hF,hd,he,hcan,
    ThreefoldModular.no_embedding_of_noetherLefschetz σ o m a b
      (threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab) hab hσ hm hpic⟩

end Avoidance

/-- One surface works for every point, every m congruent to 1 modulo 3,
and every generating pair in the construction. -/
theorem threefold_family :
    ∃ (σ : LineSection threefoldSurfaceLine) (_ : σ ≠ 0) (_ : IsIntegral (threefoldSurface σ))
      (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ),
        (m : ZMod 3) = 1 →
        ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
          let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          (∃ q, HasPrimeCanonicalDifference X Y W (threefoldFirstResolutionToSource o a b hab) q 2) ∧
            ¬ HasComplexDerivedEmbedding X Y := by
  obtain ⟨σ,hσ,hi,hsm,ho,hpic⟩ := threefoldSurface_exists_picard_surjective
  exact ⟨σ,hσ,hi,hsm,ho,fun o m hm a b hab ↦
    ThreefoldModular.counterexample_of_lineTest σ o m a b hab hσ hm
      (SurfaceEuler.lineTest_of_noetherLefschetz σ hσ hpic)⟩

theorem paperThreefold : PaperThreefold := by
  obtain ⟨σ,hσ,_,_,_,hpic⟩ := threefoldSurface_exists_picard_surjective
  exact ThreefoldModular.paperThreefold_of_noetherLefschetz σ hσ hpic

end DKInequality
