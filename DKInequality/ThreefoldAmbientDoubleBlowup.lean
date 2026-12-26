module

public import DKInequality.ThreefoldInverseGraphModels
public import DKInequality.ThreefoldAmbientSourceCenterBasis
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! The two blowup descriptions of the graph in the projectivized dual bundles. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p) (m : ℕ)
  (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient graph is the blowup at the signed section and the blowup
at the target center. The isomorphisms respect the two graph projections. -/
theorem threefoldAmbientTransformGraph_doubleBlowup :
    let G := threefoldAmbientTransformGraph o m a b hV
    let J := threefoldAmbientSourceCenterIdeal o a b hab
    let I := threefoldTargetCenterIdeal o m a b hV
    ∃ (u : G ≅ J.blowup) (q : G ≅ I.blowup),
      u.hom ≫ J.blowupToBase =
        graphClosureSnd (threefoldTargetAlgebra o m a b hV).obj.relativeProjToBase
          (threefoldAmbientProjectiveToBase o) (threefoldTargetTransformOpen o m a b hV)
          (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) ∧
      q.hom ≫ I.blowupToBase = threefoldAmbientTransformGraphToTarget o m a b hV := by
  intro G J I
  obtain ⟨u, hu⟩ := threefoldAmbientTransformGraph_iso_blowup_of_inverse_charts o m a b hV hab J
    (fun U c hI v₀ v hv₁ ↦ threefoldAmbientSourceCenterIdeal_of_bases o m a b hV hab U c hI v₀ v hv₁)
  obtain ⟨q, hq⟩ := threefoldAmbientTransformGraph_iso_targetCenterBlowup o m a b hV hab
  exact ⟨u, q, hu, hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- Only the identification of the center under the projective bundle
isomorphism is needed to recover the first resolution in product coordinates. -/
theorem threefoldAmbientTransformGraph_iso_firstResolution_of_center
    (hΓ : (threefoldCenterIdeal o a b hab).comap (threefoldAmbientProjectiveIsoIntermediate o).val.hom =
      threefoldAmbientSourceCenterIdeal o a b hab) :
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ threefoldFirstResolution o a b hab,
      e.hom ≫ threefoldFirstResolutionToIntermediate o a b hab =
        threefoldAmbientTransformGraphToIntermediate o m a b hV := by
  apply threefoldAmbientTransformGraph_iso_firstResolution_of_comap o m a b hV hab
  rw [hΓ]
  obtain ⟨e, _, he, _⟩ := threefoldAmbientTransformGraph_doubleBlowup o m a b hV hab
  exact ⟨e, he⟩

set_option backward.isDefEq.respectTransparency false in
theorem threefoldAmbientTransformGraph_iso_firstResolution_of_section
    (hΓ : threefoldAmbientSourceCenterι o a b hab ≫ (threefoldAmbientProjectiveIsoIntermediate o).val.hom =
      threefoldCenterι o a b hab) :
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ threefoldFirstResolution o a b hab,
      e.hom ≫ threefoldFirstResolutionToIntermediate o a b hab =
        threefoldAmbientTransformGraphToIntermediate o m a b hV := by
  apply threefoldAmbientTransformGraph_iso_firstResolution_of_center o m a b hV hab
  rw [threefoldCenterIdeal, ← hΓ, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
end DKInequality