module

public import DKInequality.FourfoldComponentVertices
import DKInequality.ProjectiveSchemeBundles
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! The common roof and the blowup target over the selected incidence components. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}
    (a : A ⟶ Spec (.of k)) (f : SectionMatrix L) (W : A.Opens)

abbrev simultaneousComponentOpen :=
  simultaneousToImage a f ⁻¹ᵁ (imageIncidenceToBase a f ⁻¹ᵁ W)

abbrev simultaneousComponentToImage :
    (simultaneousComponentOpen a f W).toScheme ⟶ (imageIncidenceToBase a f ⁻¹ᵁ W).toScheme :=
  simultaneousToImage a f ∣_ (imageIncidenceToBase a f ⁻¹ᵁ W)

def simultaneousComponentToRow :
    (simultaneousComponentOpen a f W).toScheme ⟶ (rowIncidenceToBase a f ⁻¹ᵁ W).toScheme :=
  (incidencePullbackRestrict (IsPullback.of_hasPullback
    (imageIncidenceToBase a f) (rowIncidenceToBase a f)) W).val

theorem simultaneousComponentToRow_ι :
    simultaneousComponentToRow a f W ≫ (rowIncidenceToBase a f ⁻¹ᵁ W).ι =
      (simultaneousComponentOpen a f W).ι ≫ simultaneousToRow a f :=
  (incidencePullbackRestrict (IsPullback.of_hasPullback
    (imageIncidenceToBase a f) (rowIncidenceToBase a f)) W).property.1

theorem simultaneousComponent_cartesian :
    IsPullback (simultaneousComponentToImage a f W) (simultaneousComponentToRow a f W)
      ((imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f)
      ((rowIncidenceToBase a f ⁻¹ᵁ W).ι ≫ rowIncidenceToBase a f) :=
  (incidencePullbackRestrict (IsPullback.of_hasPullback
    (imageIncidenceToBase a f) (rowIncidenceToBase a f)) W).property.2

/-- Restrict the actual global center and the actual global strict transform. -/
abbrev componentCenterIdeal :=
  (centerIdeal a f).comap (imageIncidenceToBase a f ⁻¹ᵁ W).ι

abbrev componentStrictCenterIdeal :=
  (strictCenterIdeal a f).comap (simultaneousComponentOpen a f W).ι

abbrev componentCommonRoof := (componentStrictCenterIdeal a f W).blowup

abbrev componentCommonRoofToRow :
    componentCommonRoof a f W ⟶ (rowIncidenceToBase a f ⁻¹ᵁ W).toScheme :=
  (componentStrictCenterIdeal a f W).blowupToBase ≫ simultaneousComponentToRow a f W

/-- The blowup of the restricted strict transform is the base change of
the common roof to the selected simultaneous incidence. -/
theorem componentCommonRoof_cartesian :
    IsPullback (componentStrictCenterIdeal a f W).blowupToBase
      ((strictCenterIdeal a f).blowupMap (simultaneousComponentOpen a f W).ι)
      (simultaneousComponentOpen a f W).ι (strictCenterIdeal a f).blowupToBase :=
  (strictCenterIdeal a f).isPullback_blowupMap_of_flat _

theorem componentBlownUpIncidence_cartesian :
    IsPullback (componentCenterIdeal a f W).blowupToBase
      ((centerIdeal a f).blowupMap (imageIncidenceToBase a f ⁻¹ᵁ W).ι)
      (imageIncidenceToBase a f ⁻¹ᵁ W).ι (centerIdeal a f).blowupToBase :=
  (centerIdeal a f).isPullback_blowupMap_of_flat _

/-- Any global lift of the common roof induces a lift to the restricted
blowup on every selected component. -/
theorem componentCommonRoof_lift_of_global_lift (q : commonRoof a f ⟶ blownUpIncidence a f)
    (hq : q ≫ (centerIdeal a f).blowupToBase =
      (strictCenterIdeal a f).blowupToBase ≫ simultaneousToImage a f) :
    ∃! q' : componentCommonRoof a f W ⟶ (componentCenterIdeal a f W).blowup,
      q' ≫ (componentCenterIdeal a f W).blowupToBase =
        (componentStrictCenterIdeal a f W).blowupToBase ≫ simultaneousComponentToImage a f W ∧
      q' ≫ (centerIdeal a f).blowupMap (imageIncidenceToBase a f ⁻¹ᵁ W).ι =
        (strictCenterIdeal a f).blowupMap (simultaneousComponentOpen a f W).ι ≫ q := by
  let b := (componentStrictCenterIdeal a f W).blowupToBase
  let j := (strictCenterIdeal a f).blowupMap (simultaneousComponentOpen a f W).ι
  let U := imageIncidenceToBase a f ⁻¹ᵁ W
  have hw : (b ≫ simultaneousComponentToImage a f W) ≫ U.ι =
      (j ≫ q) ≫ (centerIdeal a f).blowupToBase := by
    rw [Category.assoc, Category.assoc, hq]
    dsimp only [simultaneousComponentToImage, U]
    rw [morphismRestrict_ι, ← Category.assoc b, (componentCommonRoof_cartesian a f W).w,
      Category.assoc]
  have h := componentBlownUpIncidence_cartesian a f W
  exact ⟨h.lift _ _ hw, ⟨h.lift_fst _ _ hw, h.lift_snd _ _ hw⟩,
    fun _ h' ↦ h.hom_ext (h'.1.trans (h.lift_fst _ _ hw).symm)
      (h'.2.trans (h.lift_snd _ _ hw).symm)⟩

namespace IncidenceComponent

variable {a f W} (h : IncidenceComponent a f W)

include h

theorem simultaneous_closed : IsClosedImmersion (simultaneousComponentOpen a f W).ι :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict (simultaneousToImage a f)
    (imageIncidenceToBase a f ⁻¹ᵁ W)) h.image_closed

theorem simultaneous_projective (ha : @Scheme.IsProjectiveOver k _ A ⟨a⟩) :
    @Scheme.IsProjectiveOver k _ (simultaneousComponentOpen a f W).toScheme
      ⟨(simultaneousComponentOpen a f W).ι ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a⟩ := by
  let p := simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a
  let U := simultaneousComponentOpen a f W
  let _ : (simultaneousIncidence a f).Over (Spec (.of k)) := ⟨p⟩
  let _ : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  have : (simultaneousIncidence a f).IsProjectiveOver k := simultaneousIncidence_projective a f ha
  have : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := h.simultaneous_closed
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k U.ι

theorem commonRoof_projective (ha : @Scheme.IsProjectiveOver k _ A ⟨a⟩) :
    @Scheme.IsProjectiveOver k _ (componentCommonRoof a f W)
      ⟨(componentStrictCenterIdeal a f W).blowupToBase ≫ (simultaneousComponentOpen a f W).ι ≫
        simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a⟩ :=
  blowup_projective _ (h.simultaneous_projective ha) (componentStrictCenterIdeal a f W)

theorem blownUpIncidence_projective :
    @Scheme.IsProjectiveOver k _ (componentCenterIdeal a f W).blowup
      ⟨(componentCenterIdeal a f W).blowupToBase ≫ (imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫
        imageIncidenceToBase a f ≫ a⟩ :=
  blowup_projective _ h.image_projective (componentCenterIdeal a f W)

theorem commonRoofToRow_proper [IsLocallyNoetherian A] :
    IsProper (componentCommonRoofToRow a f W) := by
  have := h.image_closed
  have := imageIncidenceToBase_proper a f
  have := rowIncidenceToBase_proper a f
  have := simultaneousToRow_proper a f
  have : IsLocallyNoetherian (rowIncidence a f) :=
    LocallyOfFiniteType.isLocallyNoetherian (rowIncidenceToBase a f)
  have : IsLocallyNoetherian (simultaneousIncidence a f) :=
    LocallyOfFiniteType.isLocallyNoetherian (simultaneousToRow a f)
  have : IsProper (simultaneousComponentToRow a f W) :=
    MorphismProperty.of_isPullback (simultaneousComponent_cartesian a f W)
      (inferInstance : IsProper ((imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f))
  unfold componentCommonRoofToRow
  infer_instance

end IncidenceComponent
end DKInequality.ProjectiveFourfold
