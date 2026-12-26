module

public import DKInequality.FourfoldResidualPair
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Smoothness of the common roof and of both restricted fourfold blowups. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- Along the vertices the residual model gives plane coordinates by
étale pullback. On the rank-one locus the strict center agrees with
the original image-side center via the isomorphism there. -/
theorem HasDualEntryDerivations.strict_planeModel
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f)
    (x : simultaneousIncidence a f) (hx : x ∈ (strictCenterIdeal a f).support) :
    PlaneModelAt (simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a)
      (strictCenterIdeal a f) x := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  have := simultaneousToImage_proper a f
  have := imageIncidenceToBase_proper a f
  have : IsNoetherian (simultaneousIncidence a f) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
      (simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a)
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  let p := simultaneousToImage a f ≫ imageIncidenceToBase a f
  by_cases hz : p x ∈ Set.range (vertexIdeal f).subschemeι
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨T, m, l, c, d, ⟨y, hy⟩, ho, he, hs, hJ, _⟩ :=
      exists_flag_vertex_chart_over_model a f x z hz
    have hyJ : y ∈ ((strictCenterIdeal a f).comap m).support := by
      rw [support_comap]
      exact show m y ∈ (strictCenterIdeal a f).support from hy.symm ▸ hx
    rw [hJ, support_comap] at hyJ
    rw [← hy]
    apply PlaneModelAt.openChart m y
    rw [hs, hJ]
    exact PlaneModelAt.comap l y (flagResidual_planeModel c d (l y) hyJ)
  rw [(vertexIdeal f).range_subschemeι] at hz
  let E := simultaneousVertexIdeal a f
  let U : (simultaneousIncidence a f).Opens := E.support.compl
  have hU : U = simultaneousComponentOpen a f (matrixNonzeroOpen f) := by
    dsimp only [U, E, simultaneousVertexIdeal]
    rw [compl_support_comap, matrixNonzeroOpen_eq_vertex_support_compl]
    rfl
  have hxU : x ∈ U := by
    dsimp only [U, E, simultaneousVertexIdeal]
    rw [compl_support_comap]
    exact hz
  let l := U.ι ≫ simultaneousToImage a f
  have ho : IsOpenImmersion l := by
    have := (simultaneousRankOne_isIso a f).1
    dsimp only [l]
    rw [hU, simultaneousComponentOpen, ← morphismRestrict_ι]
    exact inferInstanceAs (IsOpenImmersion
      (simultaneousComponentToImage a f (matrixNonzeroOpen f) ≫
        (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f).ι))
  have hJ : (strictCenterIdeal a f).comap U.ι = (centerIdeal a f).comap l := by
    rw [show l = U.ι ≫ simultaneousToImage a f from rfl, comap_comp]
    exact strictAway_off _ E
  let y : U.toScheme := ⟨x, hxU⟩
  have hy : y ∈ ((strictCenterIdeal a f).comap U.ι).support := by
    rw [support_comap]
    exact hx
  rw [hJ, support_comap] at hy
  change PlaneModelAt _ _ (U.ι y)
  apply PlaneModelAt.openChart U.ι y
  rw [hJ, ← Category.assoc]
  exact PlaneModelAt.comap l y (h.image_planeModel a (l y) hy)

theorem HasDualEntryDerivations.roof_smooth
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    Smooth ((strictCenterIdeal a f).blowupToBase ≫ simultaneousToImage a f ≫
      imageIncidenceToBase a f ≫ a) := by
  have hs := (h.smooth_dense_simultaneous a).1
  rw [Category.assoc] at hs
  have := SmoothOfRelativeDimension.smooth 4
    (simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a)
  exact smooth_blowup_of_planeModel _ _ (h.strict_planeModel a)

private theorem smooth_restricted_blowup {X : Scheme} (s : X ⟶ Spec (.of ℂ))
    (I : X.IdealSheafData) (U : X.Opens) [IsIntegral U.toScheme]
    (hs : Smooth (I.blowupToBase ≫ s)) (hd : SmoothOfRelativeDimension 4 (U.ι ≫ s))
    (hm : IsModification (I.comap U.ι).blowupToBase) :
    SmoothOfRelativeDimension 4 ((I.comap U.ι).blowupToBase ≫ U.ι ≫ s) := by
  let q := (I.comap U.ι).blowupToBase
  have : Smooth (U.ι ≫ s) := SmoothOfRelativeDimension.smooth 4 _
  have : Smooth (q ≫ U.ι ≫ s) := by
    dsimp only [q]
    rw [← Category.assoc, ← I.blowupMap_blowupToBase U.ι, Category.assoc]
    infer_instance
  have hbir := IsModification.birational q
  have := hbir.irreducibleSpace
  have hdim := hbir.topologicalKrullDim_eq_of_locallyOfFiniteType (q ≫ U.ι ≫ s) (U.ι ≫ s)
  exact smoothOfRelativeDimension_of_topologicalKrullDim_eq _
    (hdim.trans (topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ s)))

/-- Both blowups in the component diagram are smooth fourfolds. -/
theorem IncidenceComponent.blowups_smooth {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W) :
    SmoothOfRelativeDimension 4 ((componentCenterIdeal a f W).blowupToBase ≫
      (imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a) ∧
    SmoothOfRelativeDimension 4 ((componentStrictCenterIdeal a f W).blowupToBase ≫
      (simultaneousComponentOpen a f W).ι ≫ simultaneousToImage a f ≫
      imageIncidenceToBase a f ≫ a) := by
  obtain ⟨hi, _, hj, _, _⟩ := c.blowup_geometry h z hz
  obtain ⟨_, _, hu, hd⟩ := c.simultaneous_geometry h
  have := c.image_integral
  exact ⟨smooth_restricted_blowup _ _ _ (h.image_blowup_smooth a) c.image_smooth hi,
    smooth_restricted_blowup _ _ _ (h.roof_smooth a) hd hj⟩

end DKInequality.ProjectiveFourfold
