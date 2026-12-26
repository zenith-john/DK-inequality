module

public import DKInequality.AbelianPolarizations
public import DKInequality.FourfoldProjective

/-! The fourfold construction on the chosen product of six elliptic curves. -/

open AlgebraicGeometry CategoryTheory

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

/-- Parameters for the projective construction over the fixed polarized abelian sixfold. -/
abbrev AbelianSectionMatrix := SectionMatrix fourfoldHyperplane

abbrev abelianImageIncidence (f : AbelianSectionMatrix) :=
  imageIncidence fourfoldAbelianBase.toOver.hom f

abbrev abelianRowIncidence (f : AbelianSectionMatrix) :=
  rowIncidence fourfoldAbelianBase.toOver.hom f

abbrev abelianBlownUpIncidence (f : AbelianSectionMatrix) :=
  blownUpIncidence fourfoldAbelianBase.toOver.hom f

abbrev abelianSimultaneousIncidence (f : AbelianSectionMatrix) :=
  simultaneousIncidence fourfoldAbelianBase.toOver.hom f

/-- The blowup of the schematic strict transform in the simultaneous incidence
scheme on the fixed base. -/
abbrev abelianCommonRoof (f : AbelianSectionMatrix) :=
  commonRoof fourfoldAbelianBase.toOver.hom f

/-- The two actual incidence schemes on the abelian sixfold are projective over ℂ. -/
theorem abelianIncidences_projective (f : AbelianSectionMatrix) :
    @Scheme.IsProjectiveOver ℂ _ (abelianImageIncidence f)
      ⟨imageIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫ fourfoldAbelianBase.toOver.hom⟩ ∧
    @Scheme.IsProjectiveOver ℂ _ (abelianRowIncidence f)
      ⟨rowIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫ fourfoldAbelianBase.toOver.hom⟩ :=
  incidences_projective _ f fourfoldAbelianBase_projective

theorem abelianSimultaneousIncidence_projective (f : AbelianSectionMatrix) :
    @Scheme.IsProjectiveOver ℂ _ (abelianSimultaneousIncidence f)
      ⟨simultaneousToImage fourfoldAbelianBase.toOver.hom f ≫
        imageIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫ fourfoldAbelianBase.toOver.hom⟩ :=
  simultaneousIncidence_projective _ f fourfoldAbelianBase_projective

theorem abelianCenter_projective (f : AbelianSectionMatrix) :
    @Scheme.IsProjectiveOver ℂ _ (center fourfoldAbelianBase.toOver.hom f)
      ⟨(centerIdeal fourfoldAbelianBase.toOver.hom f).subschemeι ≫
        imageIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫ fourfoldAbelianBase.toOver.hom⟩ :=
  center_projective _ f fourfoldAbelianBase_projective

/-- The bundle of the incidence equations on the abelian base times the projective factor is ample. -/
theorem abelianIncidenceLineBundle_ample (m : ℕ) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      (incidenceLineBundle fourfoldAbelianBase.toOver.hom fourfoldHyperplane m)).IsAmple :=
  incidenceLineBundle_ample _ _ m fourfoldHyperplane_hasAffineNonvanishingCover

/-- Both projective incidence schemes over the fixed abelian base are proper over ℂ. -/
theorem abelianIncidences_proper (f : AbelianSectionMatrix) :
    IsProper (imageIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫
      fourfoldAbelianBase.toOver.hom) ∧
    IsProper (rowIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫
      fourfoldAbelianBase.toOver.hom) := by
  have := imageIncidenceToBase_proper fourfoldAbelianBase.toOver.hom f
  have := rowIncidenceToBase_proper fourfoldAbelianBase.toOver.hom f
  exact ⟨inferInstance, inferInstance⟩

/-- The blowup along the prescribed incidence center is proper over ℂ. -/
theorem abelianBlownUpIncidence_proper (f : AbelianSectionMatrix) :
    IsProper (blownUpIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫
      fourfoldAbelianBase.toOver.hom) := by
  have : IsLocallyNoetherian fourfoldAbelianBase.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian fourfoldAbelianBase.toOver.hom
  exact blownUpIncidence_proper_over_ground fourfoldAbelianBase.toOver.hom f

/-- The candidate roof has a proper morphism to the row incidence scheme. -/
theorem abelianCommonRoofToRow_proper (f : AbelianSectionMatrix) :
    IsProper (commonRoofToRow fourfoldAbelianBase.toOver.hom f) := by
  let a := fourfoldAbelianBase.toOver.hom
  have : IsProper (simultaneousToRow a f) := simultaneousToRow_proper a f
  have : IsProper (rowIncidenceToBase a f) := rowIncidenceToBase_proper a f
  have : IsLocallyNoetherian fourfoldAbelianBase.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian a
  have : IsLocallyNoetherian (rowIncidence a f) :=
    LocallyOfFiniteType.isLocallyNoetherian (rowIncidenceToBase a f)
  have : IsLocallyNoetherian (simultaneousIncidence a f) :=
    LocallyOfFiniteType.isLocallyNoetherian (simultaneousToRow a f)
  unfold commonRoofToRow
  infer_instance

end DKInequality.ProjectiveFourfold
