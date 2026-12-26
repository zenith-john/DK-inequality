module

public import DKInequality.FourfoldExceptionalProjection
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Exceptional divisors over smooth centers with local plane models. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A : Scheme} (s : A ⟶ Spec (.of ℂ)) (I : A.IdealSheafData)

/-- A plane model at each point covers the center by smooth charts
on which the exceptional projection is a projective line bundle. -/
theorem plane_model_center_cover
    (h : ∀ x ∈ I.support, PlaneModelAt s I x) :
    ∃ 𝒰 : I.subscheme.OpenCover.{0}, (∀ i, Smooth (𝒰.f i ≫ I.subschemeι ≫ s)) ∧
      (∀ i, SmoothOfRelativeDimension 1 (𝒰.pullbackHom (exceptionalProjection I) i)) ∧
      (∀ i, GeometricallyIntegral (𝒰.pullbackHom (exceptionalProjection I) i)) := by
  have hp := plane_exceptional_property (@GeometricallyIntegral)
    (projectiveLine_geometricallyIntegral ℂ)
  have hline := projectiveLine.smoothOfRelativeDimension ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hline
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1 : MorphismProperty Scheme) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hdim := plane_exceptional_property (@SmoothOfRelativeDimension 1) hline
  have hlocal (x : I.subscheme) :
      ∃ (Y : Scheme) (i : Y ⟶ I.subscheme), IsOpenImmersion i ∧ x ∈ Set.range i ∧
        Smooth (i ≫ I.subschemeι ≫ s) ∧
        SmoothOfRelativeDimension 1 (pullback.snd (exceptionalProjection I) i) ∧
        GeometricallyIntegral (pullback.snd (exceptionalProjection I) i) := by
    have hx : I.subschemeι x ∈ I.support := by
      change I.subschemeι x ∈ (I.support : Set A)
      rw [← I.range_subschemeι]
      exact Set.mem_range_self x
    obtain ⟨T, j, g, hj, hr, hg, hs, he⟩ := h _ hx
    let i := centerMap I j
    have hb := flag_subscheme_pullback I j
    refine ⟨_, i, MorphismProperty.of_isPullback hb hj, ?_, ?_, ?_⟩
    · dsimp only [i, centerMap]
      rw [Scheme.Pullback.range_snd_of_isPullback hb]
      exact hr
    · dsimp only [i, centerMap]
      rw [← Category.assoc, ← hb.w, Category.assoc, hs, he]
      have hpg := flag_subscheme_pullback (planeOrigin ℂ).ker g
      rw [← Category.assoc, hpg.w, Category.assoc]
      have : Smooth (centerMap (planeOrigin ℂ).ker g) := MorphismProperty.of_isPullback hpg hg
      have := plane_origin_center_iso
      exact inferInstanceAs (Smooth (centerMap (planeOrigin ℂ).ker g ≫
        (planeOrigin ℂ).ker.subschemeι ≫ Spec.algebraMap ℂ ℂ[X][X]))
    · obtain ⟨m, hm⟩ := exceptionalProjection_cartesian I j
      have hprop (P : MorphismProperty Scheme) [P.RespectsIso] [P.IsStableUnderBaseChange]
          (hP : P (exceptionalProjection (planeOrigin ℂ).ker)) :
          P (pullback.snd (exceptionalProjection I) i) := by
        dsimp only [i]
        rw [← P.cancel_left_of_respectsIso hm.isoPullback.hom, hm.isoPullback_hom_snd, he]
        exact exceptionalProjection_property_of_flat P _ g hP
      exact ⟨hprop _ hdim, hprop _ hp⟩
  choose Y i hi hx hs hd hg using hlocal
  exact ⟨.mkOfCovers (↥I.subscheme) Y i (fun x ↦ ⟨x, hx x⟩) hi, hs, hd, hg⟩

theorem plane_model_geometry (h : ∀ x ∈ I.support, PlaneModelAt s I x) :
    Smooth (I.subschemeι ≫ s) ∧ SmoothOfRelativeDimension 1 (exceptionalProjection I) ∧
      GeometricallyIntegral (exceptionalProjection I) := by
  obtain ⟨𝒰, hs, hd, hg⟩ := plane_model_center_cover s I h
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  exact ⟨IsZariskiLocalAtSource.of_openCover 𝒰 hs,
    IsZariskiLocalAtTarget.of_openCover 𝒰 hd, IsZariskiLocalAtTarget.of_openCover 𝒰 hg⟩

theorem plane_model_exceptional_integral (h : ∀ x ∈ I.support, PlaneModelAt s I x)
    [ConnectedSpace I.subscheme] : IsIntegral (I.comap I.blowupToBase).subscheme := by
  obtain ⟨hs, hd, hg⟩ := plane_model_geometry s I h
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ s)
  have : ∀ x : I.subscheme, IsRegularLocalRing (I.subscheme.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (I.subschemeι ≫ s)
  have : IsIntegral I.subscheme := isIntegral_of_connected_of_isRegularLocalRing_stalk _
  have := SmoothOfRelativeDimension.smooth 1 (exceptionalProjection I)
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (exceptionalProjection I)

end DKInequality.ProjectiveFourfold
