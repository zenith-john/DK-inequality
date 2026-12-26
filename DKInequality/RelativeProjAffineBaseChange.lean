module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.Affine

/-! Base change of relative Proj along a morphism to an affine base. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section

noncomputable section

namespace DKInequality

universe u

variable {X Y : Scheme.{u}} [IsAffine Y]
variable (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y)

set_option quotPrecheck false
local notation "B" => ((GradedQuasicoherentAlgebra.pullback g).obj A).obj
local notation "P" => Proj (A.obj.gradedSectionsGrading ⊤)
local notation "hT" => isAffineOpen_top Y

omit [IsAffine Y] in private theorem lePreimageTop (U : X.Opens) : U ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by simp

private def chartMap (U : X.AffineZariskiSite) :
    (B).relativeProjGluingData.functor.obj U ⟶ P :=
  Proj.map (A.pullbackGradedSectionsGradedHom g (lePreimageTop g U.toOpens))
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g
      (lePreimageTop g U.toOpens) hT U.property)

set_option backward.isDefEq.respectTransparency false in
private def comparisonCocone : Cocone (B).relativeProjGluingData.functor where
  pt := P
  ι :=
    { app := chartMap A g
      naturality := by
        intro U V i
        rw [Functor.const_obj_map]
        rw [CommMon.relativeProjGluingData_functor_map]
        unfold chartMap
        rw [← Proj.map_comp]
        refine (Proj.map_congr ?_ _ _).trans (Category.comp_id _).symm
        exact A.restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom g
          (lePreimageTop g V.toOpens) ((Scheme.AffineZariskiSite.toOpensFunctor X).map i) }

/-- The comparison from relative Proj after base change to the original projective
spectrum of global graded sections, when the original base is affine. -/
def relativeProjBaseChangeMap : (B).relativeProj ⟶ P :=
  colimit.desc _ (comparisonCocone A g)

/-- The comparison to the coefficient projective spectrum is induced by the graded
pullback homomorphism on each affine chart. -/
theorem relativeProjBaseChangeMap_chart (U : X.AffineZariskiSite) :
    ∃ hU, (B).relativeProjCover.f U ≫ relativeProjBaseChangeMap A g =
      Proj.map (A.pullbackGradedSectionsGradedHom g (show U.toOpens ≤ g ⁻¹ᵁ ⊤ by simp)) hU :=
  ⟨_, colimit.ι_desc (comparisonCocone A g) U⟩

private theorem chart_relativeProjBaseChangeMap (U : X.AffineZariskiSite) :
    (B).relativeProjCover.f U ≫ relativeProjBaseChangeMap A g = chartMap A g U :=
  colimit.ι_desc (comparisonCocone A g) U

/-- For an affine base, the relative Proj of the pulled-back graded algebra is
the fiber product with the projective spectrum of global graded sections. -/
theorem isPullback_relativeProjBaseChangeMap :
    IsPullback (B).relativeProjToBase (relativeProjBaseChangeMap A g) g
      (Proj.toSpecCoeff (A.obj.gradedSectionsGrading ⊤) ≫ Y.isoSpec.inv) := by
  refine Scheme.isPullback_of_openCover _ _ _ _
    (Scheme.AffineZariskiSite.directedCover X) fun U ↦ ?_
  have h := (A.isPullback_proj_pullbackGradedSections g (lePreimageTop g U.toOpens)
    hT U.property).flip
  have hc := ((B).isPullback_relativeProjCover U).flip
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec g hT U.property (lePreimageTop g U.toOpens)
  rw [IsAffineOpen.fromSpec_top, ← IsAffineOpen.isoSpec_inv_ι] at hs
  refine h.of_iso hc.isoPullback U.property.isoSpec.symm (Iso.refl _) Y.isoSpec.symm ?_ ?_ ?_ ?_
  · change _ = hc.isoPullback.hom ≫ pullback.snd (B).relativeProjToBase U.toOpens.ι
    exact hc.isoPullback_hom_snd.symm
  · change _ ≫ 𝟙 _ = hc.isoPullback.hom ≫
      (pullback.fst (B).relativeProjToBase U.toOpens.ι ≫ relativeProjBaseChangeMap A g)
    rw [Category.comp_id, ← Category.assoc, hc.isoPullback_hom_fst]
    exact (chart_relativeProjBaseChangeMap A g U).symm
  · exact hs
  · simp

/-- The comparison isomorphism to the pullback over an affine base, with both
projections specified. -/
@[expose] def relativeProjPullbackIso :
    { e : (B).relativeProj ≅ pullback g A.obj.relativeProjToBase //
      e.hom ≫ pullback.fst _ _ = (B).relativeProjToBase ∧
      e.hom ≫ pullback.snd _ _ = relativeProjBaseChangeMap A g ≫ A.obj.relativeProjIsoProj.inv } := by
  let h := isPullback_relativeProjBaseChangeMap A g
  have h' : IsPullback (B).relativeProjToBase
      (relativeProjBaseChangeMap A g ≫ A.obj.relativeProjIsoProj.inv)
      g A.obj.relativeProjToBase :=
    h.of_iso (Iso.refl _) (Iso.refl _) A.obj.relativeProjIsoProj.symm (Iso.refl _)
      (by simp) (by simp) (by simp)
      (by simpa using A.obj.relativeProjIsoProj_inv_relativeProjToBase.symm)
  exact ⟨h'.isoPullback, h'.isoPullback_hom_fst, h'.isoPullback_hom_snd⟩

/-- Relative Proj commutes with base change when the original base is affine.
The isomorphism is over the new base. -/
theorem exists_relativeProjPullbackIso :
    ∃ e : (B).relativeProj ≅ pullback g A.obj.relativeProjToBase,
      e.hom ≫ pullback.fst _ _ = (B).relativeProjToBase :=
  ⟨(relativeProjPullbackIso A g).val, (relativeProjPullbackIso A g).property.1⟩

end DKInequality
