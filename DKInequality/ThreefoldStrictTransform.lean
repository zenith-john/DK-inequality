module

public import DKInequality.ThreefoldCenterSection
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! The strict transform of the exceptional product in the first resolution. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace DKInequality

universe u

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- The center ideal restricts to an effective Cartier divisor on the exceptional
product, so blowing up that restriction is an isomorphism. -/
theorem threefoldStrictTransform_blowupToBase_isIso :
    IsIso (((threefoldCenterIdeal o σ₁ σ₂ hσ).comap
      (threefoldExceptionalProductι o)).blowupToBase) := by
  apply (Scheme.IdealSheafData.isIso_blowupToBase_iff _).mpr
  rw [threefoldCenterIdeal_comap_exceptionalProduct]
  exact (threefoldCenterSection_isRelativeEffectiveCartier o σ₁ σ₂ hσ).isEffectiveCartier

/-- The strict transform is the closed image of the original exceptional product. -/
noncomputable def threefoldStrictTransformι :
    threefoldProduct (threefoldExceptionalToField o) ⟶ threefoldFirstResolution o σ₁ σ₂ hσ :=
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let i := threefoldExceptionalProductι o
  have := threefoldStrictTransform_blowupToBase_isIso o σ₁ σ₂ hσ
  inv (J.comap i).blowupToBase ≫ J.blowupMap i

theorem threefoldStrictTransformι_comp :
    threefoldStrictTransformι o σ₁ σ₂ hσ ≫ threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ =
      threefoldExceptionalProductι o := by
  rw [threefoldStrictTransformι, Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
    IsIso.inv_hom_id_assoc]

instance : IsClosedImmersion (threefoldStrictTransformι o σ₁ σ₂ hσ) := by
  have := threefoldStrictTransform_blowupToBase_isIso o σ₁ σ₂ hσ
  unfold threefoldStrictTransformι
  infer_instance

/-- The closed image has the scheme structure of the strict transform, computed
as the scheme-theoretic closure of the part away from the center. -/
theorem threefoldStrictTransformι_ker :
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let i := threefoldExceptionalProductι o
    let V := (pullback.fst i J.blowupToBase ≫ i) ⁻¹ᵁ J.support.compl
    (threefoldStrictTransformι o σ₁ σ₂ hσ).ker =
      (V.ι ≫ pullback.snd i J.blowupToBase).ker := by
  have := threefoldStrictTransform_blowupToBase_isIso o σ₁ σ₂ hσ
  rw [threefoldStrictTransformι, Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant,
    Scheme.IdealSheafData.ker_blowupMap]

end DKInequality