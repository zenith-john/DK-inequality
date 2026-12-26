module

public import DKInequality.AbelianExampleGeometry
public import DKInequality.FourfoldFlagIdentity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Simultaneous resolution of the two incidence components before the additional blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false in
/-- One matrix on the abelian sixfold works at every vertex. The chosen base
open keeps the full pair of fibers there. The strict transform blowup maps by modifications to both sides. -/
theorem exists_abelian_simultaneous_resolution :
    let a := fourfoldAbelianBase.toOver.hom
    ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f ∧
      TransverseVertices f ∧ Nonempty (vertexIdeal f).subscheme ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme ∧
      ∀ z : (vertexIdeal f).subscheme, ∃ W : fourfoldAbelianBase.toScheme.Opens,
        (vertexIdeal f).subschemeι z ∈ W ∧ IncidenceComponent a f W ∧
        let U := simultaneousComponentOpen a f W
        let s := U.ι ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a
        let p := simultaneousComponentToImage a f W
        let q := simultaneousComponentToRow a f W
        IsIntegral U.toScheme ∧ SmoothOfRelativeDimension 4 s ∧
        @Scheme.IsProjectiveOver ℂ _ U.toScheme ⟨s⟩ ∧
        IsModification p ∧ IsModification q ∧
        p ≫ (imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a = s ∧
        q ≫ (rowIncidenceToBase a f ⁻¹ᵁ W).ι ≫ rowIncidenceToBase a f ≫ a = s ∧
        (componentVertexIdeal a f W).IsEffectiveCartier ∧
        IsModification (componentCenterIdeal a f W).blowupToBase ∧
        IsIntegral (componentCenterIdeal a f W).blowup ∧
        IsModification (componentStrictCenterIdeal a f W).blowupToBase ∧
        IsIntegral (componentCommonRoof a f W) ∧ IsModification (componentCommonRoofToRow a f W) ∧
        let I := componentCenterIdeal a f W
        let J := componentStrictCenterIdeal a f W
        ∃ r : componentCommonRoof a f W ⟶ I.blowup, IsModification r ∧
          r ≫ I.blowupToBase = J.blowupToBase ≫ p ∧
          (I.comap I.blowupToBase).comap r =
            (componentVertexIdeal a f W).comap J.blowupToBase * J.comap J.blowupToBase := by
  intro a
  have ha : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨f, h, ht, hn, hf, hr, _⟩ := exists_smooth_abelian_incidences
  refine ⟨f, h, ht, hn, hf, hr, fun z ↦ ?_⟩
  obtain ⟨W, hz, c⟩ := h.exists_incidence_component a ha z
  obtain ⟨hp, hq, hi, hs⟩ := c.simultaneous_geometry h
  obtain ⟨mi, ii, mj, ij, mr⟩ := c.blowup_geometry h z hz
  obtain ⟨r, hr, _, hw, he⟩ := c.common_modification h z hz
  refine ⟨W, hz, c, hi, hs, c.simultaneous_projective ha, hp, hq, ?_, ?_, h.componentVertex_effective a W,
    mi, ii, mj, ij, mr, r, hr, hw, he⟩
  · exact morphismRestrict_ι_assoc _ _ _
  · rw [← Category.assoc (rowIncidenceToBase a f ⁻¹ᵁ W).ι, ← Category.assoc,
      ← (simultaneousComponent_cartesian a f W).w, Category.assoc, Category.assoc]
    exact morphismRestrict_ι_assoc _ _ _

end DKInequality.ProjectiveFourfold
