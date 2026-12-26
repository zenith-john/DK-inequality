module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski

/-! Base change of relative Proj along an affine morphism. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open Scheme.AffineZariskiSite

public section
noncomputable section

namespace DKInequality

universe u

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y) [IsAffineHom g]

set_option quotPrecheck false
local notation "B" => ((GradedQuasicoherentAlgebra.pullback g).obj A).obj
local notation "p" => (B).relativeProjToBase
local notation "q" => (p ≫ g)

/-- The inverse image of an affine chart under an affine morphism. -/
@[expose] def affinePreimageChart (U : Y.AffineZariskiSite) : X.AffineZariskiSite :=
  ⟨g ⁻¹ᵁ U.toOpens, U.property.preimage g⟩

private theorem affinePreimageChart_mono : Monotone (affinePreimageChart g) := by
  intro U V h
  obtain ⟨r, hr⟩ := h
  refine ⟨g.app V.toOpens r, ?_⟩
  exact (Scheme.preimage_basicOpen g r).symm.trans (congrArg (g ⁻¹ᵁ ·) hr)

private def chartMap (U : Y.AffineZariskiSite) :
    (B).relativeProjCover.X (affinePreimageChart g U) ⟶ A.obj.relativeProjCover.X U :=
  Proj.map (A.pullbackGradedSectionsGradedHom g (V := (affinePreimageChart g U).toOpens) le_rfl)
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g le_rfl U.property
      (affinePreimageChart g U).property)

private theorem chartRange (U : Y.AffineZariskiSite) :
    q ⁻¹ᵁ U.toOpens = ((B).relativeProjCover.f (affinePreimageChart g U)).opensRange := by
  rw [Scheme.Hom.comp_preimage]
  exact (B).relativeProjToBase_preimage (affinePreimageChart g U)

private def chartRestrictIso (U : Y.AffineZariskiSite) :
    (B).relativeProjCover.X (affinePreimageChart g U) ≅ (q ⁻¹ᵁ U.toOpens).toScheme :=
  ((B).relativeProjCover.f (affinePreimageChart g U)).isoOpensRange ≪≫
    (B).relativeProj.isoOfEq (chartRange A g U).symm

@[reassoc]
private theorem chartRestrictIso_hom_ι (U : Y.AffineZariskiSite) :
    (chartRestrictIso A g U).hom ≫ (q ⁻¹ᵁ U.toOpens).ι =
      (B).relativeProjCover.f (affinePreimageChart g U) := by
  rw [chartRestrictIso, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
    Scheme.Hom.isoOpensRange_hom_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem chartMap_naturality {U V : Y.AffineZariskiSite} (i : U ⟶ V) :
    (B).relativeProjGluingData.functor.map ((affinePreimageChart_mono g).functor.map i) ≫
        chartMap A g V = chartMap A g U ≫ A.obj.relativeProjGluingData.functor.map i := by
  rw [CommMon.relativeProjGluingData_functor_map, CommMon.relativeProjGluingData_functor_map]
  unfold chartMap
  rw [← Proj.map_comp, ← Proj.map_comp]
  apply Proj.map_congr
  rw [A.restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom,
    A.pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom]

private def restrictedChartMap (U : Y.AffineZariskiSite) :
    (q ⁻¹ᵁ U.toOpens).toScheme ⟶ A.obj.relativeProj :=
  (chartRestrictIso A g U).inv ≫ chartMap A g U ≫ A.obj.relativeProjCover.f U

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedChartMap_naturality {U V : Y.AffineZariskiSite} (i : U ⟶ V) :
    (B).relativeProj.homOfLE ((q).preimage_mono (toOpens_mono i.le)) ≫
      restrictedChartMap A g V = restrictedChartMap A g U := by
  let j := (affinePreimageChart_mono g).functor.map i
  let r := (B).relativeProj.homOfLE ((q).preimage_mono (toOpens_mono i.le))
  have hB : (B).relativeProjGluingData.functor.map j ≫ (chartRestrictIso A g V).hom =
      (chartRestrictIso A g U).hom ≫ r := by
    apply (cancel_mono (q ⁻¹ᵁ V.toOpens).ι).mp
    rw [Category.assoc, chartRestrictIso_hom_ι, Category.assoc, Scheme.homOfLE_ι,
      chartRestrictIso_hom_ι]
    exact colimit.w (B).relativeProjGluingData.functor j
  have hA : A.obj.relativeProjGluingData.functor.map i ≫ A.obj.relativeProjCover.f V =
      A.obj.relativeProjCover.f U := colimit.w A.obj.relativeProjGluingData.functor i
  apply (cancel_epi (chartRestrictIso A g U).hom).mp
  rw [← Category.assoc, ← hB]
  simp only [restrictedChartMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, chartMap_naturality A g i, Category.assoc, hA]

open TauCeti.AlgebraicGeometry.Scheme.AffineZariskiSite in
private theorem pulledBackChartMap_naturality
    {U V : ((directedCover Y).pullback₁ q).I₀} (i : U ⟶ V) :
    Scheme.Cover.trans ((directedCover Y).pullback₁ q) i ≫
      (pullbackRestrictIsoRestrict q V.toOpens).hom ≫ restrictedChartMap A g V =
        (pullbackRestrictIsoRestrict q U.toOpens).hom ≫ restrictedChartMap A g U := by
  exact (directedCover_pullback₁_trans_pullbackRestrictIsoRestrict_hom_assoc q i
    (restrictedChartMap A g V)).trans
      ((Category.assoc _ _ _).trans (congrArg _ (restrictedChartMap_naturality A g i)))

/-- The comparison from relative Proj of the pulled-back graded algebra to the
original relative Proj, assembled on the inverse images of affine base opens. -/
def relativeProjMapOfAffine : (B).relativeProj ⟶ A.obj.relativeProj :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected ((directedCover Y).pullback₁ q)
    (fun U ↦ (pullbackRestrictIsoRestrict q U.toOpens).hom ≫ restrictedChartMap A g U)
    (pulledBackChartMap_naturality A g)

set_option backward.isDefEq.respectTransparency false in
private theorem chart_relativeProjMapOfAffine (U : Y.AffineZariskiSite) :
    (B).relativeProjCover.f (affinePreimageChart g U) ≫ relativeProjMapOfAffine A g =
      chartMap A g U ≫ A.obj.relativeProjCover.f U := by
  have h : (q ⁻¹ᵁ U.toOpens).ι ≫ relativeProjMapOfAffine A g = restrictedChartMap A g U := by
    rw [← cancel_epi (pullbackRestrictIsoRestrict q U.toOpens).hom, ← Category.assoc,
      pullbackRestrictIsoRestrict_hom_ι]
    exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected ((directedCover Y).pullback₁ q) _
      (pulledBackChartMap_naturality A g) (U : ((directedCover Y).pullback₁ q).I₀)
  rw [← chartRestrictIso_hom_ι A g U, Category.assoc, h, restrictedChartMap, Iso.hom_inv_id_assoc]

/-- The global comparison on each affine chart is the map induced by pullback of graded sections. -/
theorem relativeProjMapOfAffine_chart (U : Y.AffineZariskiSite) :
    let f := A.pullbackGradedSectionsGradedHom g (U := U.toOpens)
      (V := (affinePreimageChart g U).toOpens) le_rfl
    ∃ hU, (B).relativeProjCover.f (affinePreimageChart g U) ≫ relativeProjMapOfAffine A g =
      Proj.map f hU ≫ A.obj.relativeProjCover.f U :=
  ⟨A.irrelevant_le_map_pullbackGradedSectionsGradedHom g le_rfl U.property
    (affinePreimageChart g U).property, chart_relativeProjMapOfAffine A g U⟩

set_option backward.isDefEq.respectTransparency false in
private theorem chartMap_isPullback (U : Y.AffineZariskiSite) :
    IsPullback (chartMap A g U)
      ((B).relativeProjCover.f (affinePreimageChart g U) ≫ p)
      (A.obj.relativeProjCover.f U ≫ A.obj.relativeProjToBase) g := by
  let V := affinePreimageChart g U
  let φ := g.appLE U.toOpens V.toOpens le_rfl
  have hg : IsPullback (Spec.map φ) V.property.fromSpec U.property.fromSpec g :=
    IsOpenImmersion.isPullback _ _ _ _
      (IsAffineOpen.SpecMap_appLE_fromSpec g U.property V.property le_rfl).symm
      (by rw [U.property.opensRange_fromSpec, V.property.opensRange_fromSpec]; rfl)
  have h := (A.isPullback_proj_pullbackGradedSections g
    (V := V.toOpens) le_rfl U.property V.property).paste_vert hg
  rw [CommMon.relativeProjCover_f_relativeProjToBase, CommMon.relativeProjCover_f_relativeProjToBase]
  exact h

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeProjMapOfAffine_over :
    relativeProjMapOfAffine A g ≫ A.obj.relativeProjToBase = q := by
  let 𝒰 : (B).relativeProj.OpenCover := (directedCover Y).pullback₁ q
  apply Scheme.Cover.hom_ext 𝒰
  intro U
  let e := chartRestrictIso A g U ≪≫ (pullbackRestrictIsoRestrict q U.toOpens).symm
  have he : e.hom ≫ 𝒰.f U = (B).relativeProjCover.f (affinePreimageChart g U) := by
    change (chartRestrictIso A g U).hom ≫ (pullbackRestrictIsoRestrict q U.toOpens).inv ≫
      pullback.fst q U.toOpens.ι = _
    rw [pullbackRestrictIsoRestrict_inv_fst, chartRestrictIso_hom_ι]
  apply (cancel_epi e.hom).mp
  simp only [← Category.assoc, he, chart_relativeProjMapOfAffine]
  exact (Category.assoc _ _ _).trans ((chartMap_isPullback A g U).w.trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Relative Proj commutes with base change along an affine morphism. -/
theorem isPullback_relativeProjMapOfAffine :
    IsPullback (relativeProjMapOfAffine A g) p A.obj.relativeProjToBase g := by
  refine Scheme.isPullback_of_openCover _ _ _ _ A.obj.relativeProjCover fun U ↦ ?_
  let V := affinePreimageChart g U
  have h : IsPullback (chartMap A g U) ((B).relativeProjCover.f V)
      (A.obj.relativeProjCover.f U) (relativeProjMapOfAffine A g) :=
    IsOpenImmersion.isPullback _ _ _ _ (chart_relativeProjMapOfAffine A g U) (by
      rw [← A.obj.relativeProjToBase_preimage, ← Scheme.Hom.comp_preimage,
        relativeProjMapOfAffine_over, chartRange])
  refine (chartMap_isPullback A g U).of_iso h.flip.isoPullback
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact h.flip.isoPullback_hom_snd.symm.trans (Category.comp_id _).symm
  · change (B).relativeProjCover.f V ≫ p ≫ 𝟙 X =
      h.flip.isoPullback.hom ≫ pullback.fst (relativeProjMapOfAffine A g) (A.obj.relativeProjCover.f U) ≫ p
    rw [← Category.assoc h.flip.isoPullback.hom, h.flip.isoPullback_hom_fst,
      Category.comp_id]
  · simp
  · simp

end DKInequality
