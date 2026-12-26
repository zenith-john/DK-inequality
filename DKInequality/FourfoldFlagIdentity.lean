module

public import DKInequality.FourfoldFlagVertex
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Global schematic flag identity and the resulting common modification. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

/-- On the simultaneous incidence the full inverse image of the center
is the product of the vertex ideal and the schematic strict transform. -/
theorem global_flag_identity [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)] :
    (centerIdeal a f).comap (simultaneousToImage a f) =
      simultaneousVertexIdeal a f * strictCenterIdeal a f := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  have := simultaneousToImage_proper a f
  have := imageIncidenceToBase_proper a f
  have : IsNoetherian (simultaneousIncidence a f) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
      (simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a)
  let p := simultaneousToImage a f ≫ imageIncidenceToBase a f
  let I := (centerIdeal a f).comap (simultaneousToImage a f)
  let E := simultaneousVertexIdeal a f
  let J := strictCenterIdeal a f
  have hlocal (y : simultaneousIncidence a f) :
      ∃ (T : Scheme) (m : T ⟶ simultaneousIncidence a f), y ∈ Set.range m ∧ IsOpenImmersion m ∧
        I.comap m = (E * J).comap m := by
    by_cases hy : p y ∈ Set.range (vertexIdeal f).subschemeι
    · obtain ⟨z, hz⟩ := hy
      exact exists_flag_vertex_chart a f y z hz
    rw [(vertexIdeal f).range_subschemeι] at hy
    let U : (simultaneousIncidence a f).Opens := E.support.compl
    have hy' : y ∈ U := by
      dsimp only [U, E, simultaneousVertexIdeal]
      rw [compl_support_comap]
      exact hy
    refine ⟨_, U.ι, ⟨⟨y, hy'⟩, rfl⟩, inferInstance, ?_⟩
    have hu : E.comap U.ι = ⊤ := (comap_eq_top_iff _ _).mpr U.ι_preimage_self
    rw [comap_mul, hu, Scheme.IdealSheafData.top_mul]
    exact (strictAway_off I E).symm
  choose T m hm ho he using hlocal
  let 𝒰 : (simultaneousIncidence a f).OpenCover :=
    .mkOfCovers (simultaneousIncidence a f) T m (fun y ↦ ⟨y, hm y⟩) ho
  exact Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 he

theorem HasDualEntryDerivations.flag_identity
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    (centerIdeal a f).comap (simultaneousToImage a f) =
      simultaneousVertexIdeal a f * strictCenterIdeal a f := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  exact global_flag_identity a f

theorem HasDualEntryDerivations.component_flag_identity
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) (W : A.Opens) :
    (componentCenterIdeal a f W).comap (simultaneousComponentToImage a f W) =
      componentVertexIdeal a f W * componentStrictCenterIdeal a f W := by
  rw [componentCenterIdeal, simultaneousComponentToImage, componentVertexIdeal,
    componentStrictCenterIdeal, ← comap_comp, morphismRestrict_ι, comap_comp, h.flag_identity a,
    comap_mul]

/-- The center used on a selected component is also the intrinsic
schematic strict transform formed inside that component. -/
theorem componentStrictCenterIdeal_eq_strictAway (a : A ⟶ Spec (.of k))
    [Smooth a] [QuasiCompact a] (f : SectionMatrix L) (W : A.Opens) :
    componentStrictCenterIdeal a f W =
      strictAway ((componentCenterIdeal a f W).comap (simultaneousComponentToImage a f W))
        (componentVertexIdeal a f W) := by
  have := simultaneousToImage_proper a f
  have := imageIncidenceToBase_proper a f
  have : IsNoetherian (simultaneousIncidence a f) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
      (simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a)
  rw [componentCenterIdeal, simultaneousComponentToImage, ← comap_comp, morphismRestrict_ι,
    comap_comp]
  exact strictAway_comap _ (simultaneousVertexIdeal a f) (simultaneousComponentOpen a f W).ι

/-- The common roof maps properly and birationally to both sides.
The exceptional ideal of the image-side blowup pulls back to the product
of the ideals from the full vertex scheme and the strict center. -/
theorem IncidenceComponent.common_modification {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W) :
    let I := componentCenterIdeal a f W
    let J := componentStrictCenterIdeal a f W
    ∃ q : componentCommonRoof a f W ⟶ I.blowup,
      IsModification q ∧ IsModification (componentCommonRoofToRow a f W) ∧
      q ≫ I.blowupToBase = J.blowupToBase ≫ simultaneousComponentToImage a f W ∧
      (I.comap I.blowupToBase).comap q =
        (componentVertexIdeal a f W).comap J.blowupToBase * J.comap J.blowupToBase := by
  exact c.common_modification_of_flag h z hz (h.component_flag_identity a W)

end DKInequality.ProjectiveFourfold
