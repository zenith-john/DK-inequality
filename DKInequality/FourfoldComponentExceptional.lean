module

public import DKInequality.FourfoldExceptionalIntegral
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The two center schemes and their exceptional projections on actual components. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A : Scheme} {L : InvertibleSheaf A} (a : A ⟶ Spec (.of ℂ))
  [SmoothOfRelativeDimension 6 a] [QuasiCompact a] {f : SectionMatrix L}
  (h : HasDualEntryDerivations f) (W : A.Opens)

include h

theorem HasDualEntryDerivations.component_image_planeModel
    (x : (imageIncidenceToBase a f ⁻¹ᵁ W).toScheme)
    (hx : x ∈ (componentCenterIdeal a f W).support) :
    PlaneModelAt ((imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a)
      (componentCenterIdeal a f W) x := by
  rw [componentCenterIdeal, support_comap] at hx
  exact PlaneModelAt.comap _ x (h.image_planeModel a _ hx)

theorem HasDualEntryDerivations.component_strict_planeModel
    (x : (simultaneousComponentOpen a f W).toScheme)
    (hx : x ∈ (componentStrictCenterIdeal a f W).support) :
    PlaneModelAt ((simultaneousComponentOpen a f W).ι ≫ simultaneousToImage a f ≫
      imageIncidenceToBase a f ≫ a) (componentStrictCenterIdeal a f W) x := by
  rw [componentStrictCenterIdeal, support_comap] at hx
  exact PlaneModelAt.comap _ x (h.strict_planeModel a _ hx)

theorem HasDualEntryDerivations.component_strict_geometry :
    let I := componentStrictCenterIdeal a f W
    Smooth (I.subschemeι ≫ (simultaneousComponentOpen a f W).ι ≫ simultaneousToImage a f ≫
      imageIncidenceToBase a f ≫ a) ∧ SmoothOfRelativeDimension 1 (exceptionalProjection I) ∧
      GeometricallyIntegral (exceptionalProjection I) :=
  plane_model_geometry _ _ (h.component_strict_planeModel a W)

theorem HasDualEntryDerivations.component_image_geometry :
    let I := componentCenterIdeal a f W
    Smooth (I.subschemeι ≫ (imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a) ∧
      SmoothOfRelativeDimension 1 (exceptionalProjection I) ∧
      GeometricallyIntegral (exceptionalProjection I) :=
  plane_model_geometry _ _ (h.component_image_planeModel a W)

/-- It suffices to show that the strict center is connected. -/
theorem HasDualEntryDerivations.component_exceptional_integral
    [ConnectedSpace (componentStrictCenterIdeal a f W).subscheme] :
    let I := componentStrictCenterIdeal a f W
    IsIntegral (I.comap I.blowupToBase).subscheme :=
  plane_model_exceptional_integral _ _ (h.component_strict_planeModel a W)

theorem HasDualEntryDerivations.component_image_exceptional_integral
    [ConnectedSpace (componentCenterIdeal a f W).subscheme] :
    let I := componentCenterIdeal a f W
    IsIntegral (I.comap I.blowupToBase).subscheme :=
  plane_model_exceptional_integral _ _ (h.component_image_planeModel a W)

end DKInequality.ProjectiveFourfold
