module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import DKInequality.RelativeProjAffineMorphism

/-! Restriction of relative Proj along an open immersion. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section
noncomputable section
namespace DKInequality

universe u
variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y)
variable (g : X ⟶ Y) [IsOpenImmersion g]

set_option quotPrecheck false
local notation "B" => ((GradedQuasicoherentAlgebra.pullback g).obj A).obj

private def imageChart (V : X.AffineZariskiSite) : Y.AffineZariskiSite :=
  ⟨g ''ᵁ V.toOpens, V.property.image_of_isOpenImmersion g⟩

private theorem imageChart_mono : Monotone (imageChart g) := by
  intro V W h
  obtain ⟨r, hr⟩ := h
  exact ⟨(g.appIso W.toOpens).inv r, (Scheme.image_basicOpen g r).symm.trans (congrArg (g ''ᵁ ·) hr)⟩

private theorem lePreimageImage (V : X.AffineZariskiSite) :
    V.toOpens ≤ g ⁻¹ᵁ (imageChart g V).toOpens :=
  (g.preimage_image_eq V.toOpens).ge

private def projChartMap (V : X.AffineZariskiSite) :
    (B).relativeProjGluingData.functor.obj V ⟶ A.obj.relativeProjGluingData.functor.obj (imageChart g V) :=
  Proj.map (A.pullbackGradedSectionsGradedHom g (lePreimageImage g V))
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g (lePreimageImage g V)
      (imageChart g V).property V.property)

set_option backward.isDefEq.respectTransparency false in
private def restrictionCocone : Cocone (B).relativeProjGluingData.functor where
  pt := A.obj.relativeProj
  ι :=
    { app V := projChartMap A g V ≫ A.obj.relativeProjCover.f (imageChart g V)
      naturality := by
        intro V W i
        let j : imageChart g V ⟶ imageChart g W := (imageChart_mono g).functor.map i
        have hj : A.obj.relativeProjGluingData.functor.map j ≫
            A.obj.relativeProjCover.f (imageChart g W) = A.obj.relativeProjCover.f (imageChart g V) :=
          colimit.w A.obj.relativeProjGluingData.functor j
        change _ ≫ (projChartMap A g W ≫ A.obj.relativeProjCover.f (imageChart g W)) =
          projChartMap A g V ≫ A.obj.relativeProjCover.f (imageChart g V)
        rw [← hj, ← Category.assoc, ← Category.assoc]
        congr 1
        rw [CommMon.relativeProjGluingData_functor_map, CommMon.relativeProjGluingData_functor_map]
        unfold projChartMap
        rw [← Proj.map_comp, ← Proj.map_comp]
        apply Proj.map_congr
        rw [A.restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom,
          A.pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom] }

/-- The morphism from the relative Proj of the restricted graded algebra. -/
def relativeProjOpenRestrictionMap : (B).relativeProj ⟶ A.obj.relativeProj :=
  colimit.desc _ (restrictionCocone A g)

private theorem chart_relativeProjOpenRestrictionMap (V : X.AffineZariskiSite) :
    (B).relativeProjCover.f V ≫ relativeProjOpenRestrictionMap A g =
      projChartMap A g V ≫ A.obj.relativeProjCover.f (imageChart g V) :=
  colimit.ι_desc (restrictionCocone A g) V

set_option backward.isDefEq.respectTransparency false in
/-- The two relative projective base-change maps agree when an open immersion is affine. -/
theorem relativeProjOpenRestrictionMap_eq_affine [IsAffineHom g] :
    relativeProjOpenRestrictionMap A g = relativeProjMapOfAffine A g := by
  have onChart (U : Y.AffineZariskiSite) (V : X.AffineZariskiSite)
      (hV : V.toOpens = g ⁻¹ᵁ U.toOpens) :
      let f := A.pullbackGradedSectionsGradedHom g hV.le
      ∃ hf, (B).relativeProjCover.f V ≫ relativeProjMapOfAffine A g =
        Proj.map f hf ≫ A.obj.relativeProjCover.f U := by
    have hv : V = affinePreimageChart g U := Subtype.ext hV
    subst V
    exact relativeProjMapOfAffine_chart A g U
  refine (B).relativeProjCover.hom_ext _ _ fun V ↦ ?_
  obtain ⟨_, h⟩ := onChart (imageChart g V) V (g.preimage_image_eq V.toOpens).symm
  rw [h, chart_relativeProjOpenRestrictionMap]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the relative Proj of a graded quasicoherent algebra to an open immersion
agrees with restricting the algebra before forming its relative Proj. -/
theorem isPullback_relativeProjOpenRestrictionMap :
    IsPullback (B).relativeProjToBase (relativeProjOpenRestrictionMap A g) g A.obj.relativeProjToBase := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.AffineZariskiSite.directedCover X) fun V ↦ ?_
  let U := imageChart g V
  let i := g.resLE U.toOpens V.toOpens (lePreimageImage g V)
  have hs : Spec.map (g.appLE U.toOpens V.toOpens (lePreimageImage g V)) ≫ U.property.isoSpec.inv =
      V.property.isoSpec.inv ≫ i := by
    rw [← cancel_mono U.toOpens.ι, Category.assoc, Category.assoc,
      IsAffineOpen.isoSpec_inv_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      IsAffineOpen.isoSpec_inv_ι]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g U.property V.property (lePreimageImage g V)
  have h := (A.isPullback_proj_pullbackGradedSections g (lePreimageImage g V) U.property V.property).flip
  have h₁ : IsPullback (Proj.toSpecCoeff ((B).gradedSectionsGrading V.toOpens) ≫ V.property.isoSpec.inv)
      (projChartMap A g V) i (Proj.toSpecCoeff (A.obj.gradedSectionsGrading U.toOpens) ≫ U.property.isoSpec.inv) :=
    h.of_iso (Iso.refl _) V.property.isoSpec.symm (Iso.refl _) U.property.isoSpec.symm
      (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, projChartMap])
      hs (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]; rfl)
  have hh := h₁.paste_vert (A.obj.isPullback_relativeProjCover U)
  rw [Scheme.Hom.resLE_comp_ι] at hh
  let hc := ((B).isPullback_relativeProjCover V).flip
  refine hh.of_iso hc.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · change _ ≫ 𝟙 _ = hc.isoPullback.hom ≫ pullback.snd (B).relativeProjToBase V.toOpens.ι
    rw [Category.comp_id, hc.isoPullback_hom_snd]
  · change _ ≫ 𝟙 _ = hc.isoPullback.hom ≫ pullback.fst (B).relativeProjToBase V.toOpens.ι ≫ _
    rw [Category.comp_id, ← Category.assoc, hc.isoPullback_hom_fst]
    exact (chart_relativeProjOpenRestrictionMap A g V).symm

end DKInequality
