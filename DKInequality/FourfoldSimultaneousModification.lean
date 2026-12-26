module

public import DKInequality.FourfoldSimultaneousCharts
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Birational.Irreducible

/-! Both projections of the simultaneous incidence are modifications,
globally and on each pair of selected components. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

/-- Restricting a modification to an open of its target again gives
a modification, for any presentation of the pullback. -/
theorem modification_of_pullback_open {X Y X' Y' : Scheme} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {i : Y' ⟶ Y} {j : X' ⟶ X} [IsOpenImmersion i] [IsOpenImmersion j] [IsModification f]
    (h : IsPullback g j i f) : IsModification g := by
  have : IsProper g := MorphismProperty.of_isPullback h.flip (inferInstance : IsProper f)
  obtain ⟨U, hU, hd, hi⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  refine ⟨⟨i ⁻¹ᵁ U, hU.preimage i.isOpenEmbedding.isOpenMap, ?_, ?_⟩⟩
  · rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage]
    exact hd.preimage j.isOpenEmbedding.isOpenMap
  · have hp := (isPullback_morphismRestrict g (i ⁻¹ᵁ U)).paste_vert h
    rw [← morphismRestrict_ι i U] at hp
    exact (hp.of_bot' (isPullback_morphismRestrict f U)).isIso_fst_of_isIso

theorem simultaneousComponent_row_pullback (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (W : A.Opens) :
    IsPullback (simultaneousComponentToRow a f W) (simultaneousComponentOpen a f W).ι
      (rowIncidenceToBase a f ⁻¹ᵁ W).ι (simultaneousToRow a f) := by
  apply IsOpenImmersion.isPullback
  · exact (simultaneousComponentToRow_ι a f W).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    have hw : simultaneousToRow a f ≫ rowIncidenceToBase a f =
        simultaneousToImage a f ≫ imageIncidenceToBase a f :=
      (pullback.condition (f := imageIncidenceToBase a f) (g := rowIncidenceToBase a f)).symm
    rw [← Scheme.Hom.comp_preimage, hw, Scheme.Hom.comp_preimage]

theorem simultaneousToRow_isIso_rankOne (a : A ⟶ Spec (.of k)) (f : SectionMatrix L) :
    IsIso (simultaneousToRow a f ∣_ (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f)) := by
  have h := isPullback_morphismRestrict (simultaneousToRow a f)
    (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f)
  have h' := simultaneousComponent_row_pullback a f (matrixNonzeroOpen f)
  have := (simultaneousRankOne_isIso a f).2
  rw [← h.isoIsPullback_hom_fst _ _ h']
  infer_instance

/-- Proper birational maps from the simultaneous incidence to both
resolutions, with the original rank-one opens as witnesses. -/
theorem HasDualEntryDerivations.simultaneous_modifications
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    IsModification (simultaneousToImage a f) ∧ IsModification (simultaneousToRow a f) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  obtain ⟨hi, hr⟩ := dense_incidence_rankOne a f
  obtain ⟨_, hs⟩ := h.smooth_dense_simultaneous a
  have := simultaneousToImage_proper a f
  have := simultaneousToRow_proper a f
  refine ⟨⟨⟨imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f, hi, hs,
      (simultaneousRankOne_isIso a f).1⟩⟩,
    ⟨⟨rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f, hr, ?_, simultaneousToRow_isIso_rankOne a f⟩⟩⟩
  have hw : simultaneousToRow a f ≫ rowIncidenceToBase a f =
      simultaneousToImage a f ≫ imageIncidenceToBase a f :=
    (pullback.condition (f := imageIncidenceToBase a f) (g := rowIncidenceToBase a f)).symm
  rw [← Scheme.Hom.comp_preimage, hw]
  exact hs

/-- The simultaneous incidence over the components selected by a base
open is itself a smooth integral fourfold, proper birational over each. -/
theorem IncidenceComponent.simultaneous_geometry {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) :
    IsModification (simultaneousComponentToImage a f W) ∧
      IsModification (simultaneousComponentToRow a f W) ∧
      IsIntegral (simultaneousComponentOpen a f W).toScheme ∧
      SmoothOfRelativeDimension 4 ((simultaneousComponentOpen a f W).ι ≫
        simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a) := by
  obtain ⟨hi, hr⟩ := h.simultaneous_modifications a
  have hm : IsModification (simultaneousComponentToImage a f W) :=
    modification_of_pullback_open (isPullback_morphismRestrict _ _)
  have hm' := modification_of_pullback_open (simultaneousComponent_row_pullback a f W)
  let p := simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a
  have hs : SmoothOfRelativeDimension 4 p := by
    dsimp only [p]
    rw [← Category.assoc]
    exact (h.smooth_dense_simultaneous a).1
  let U := simultaneousComponentOpen a f W
  have hs' : SmoothOfRelativeDimension 4 (U.ι ≫ p) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 4) (U.ι ≫ p))
  have := c.image_integral
  have : IrreducibleSpace U.toScheme :=
    (IsModification.birational (simultaneousComponentToImage a f W)).irreducibleSpace
  exact ⟨hm, hm', (integral_iff_connected_of_smooth_fourfold (U.ι ≫ p)).mpr inferInstance, hs'⟩

end DKInequality.ProjectiveFourfold
