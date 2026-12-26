module

public import DKInequality.FourfoldSimultaneousModification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! Integrality and proper birationality of the component blowups. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {X A : Scheme} {L : InvertibleSheaf A}

/-- A blowup of an integral Noetherian scheme with nonempty complement
of the center is an integral modification. -/
theorem integral_modification_blowup [IsIntegral X] [IsNoetherian X]
    (I : X.IdealSheafData) (h : (I.support.compl : Set X).Nonempty) :
    IsModification I.blowupToBase ∧ IsIntegral I.blowup := by
  let U : X.Opens := I.support.compl
  let f := I.blowupToBase
  have : IsNoetherian I.blowup := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f
  have himm := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  rw [Scheme.IdealSheafData.compl_support_comap] at himm
  have : IsSchemeTheoreticallyDominant (f ⁻¹ᵁ U).ι := himm
  have : IsIso (f ∣_ U) := inferInstanceAs (IsIso (I.blowupToBase ∣_ I.support.compl))
  have hd : Dense ((f ⁻¹ᵁ U) : Set I.blowup) := by
    simpa only [DenseRange, Scheme.Opens.range_ι] using (f ⁻¹ᵁ U).ι.denseRange
  have hm : IsModification f := ⟨⟨U, U.isOpen.dense h, hd, inferInstance⟩⟩
  have : IrreducibleSpace I.blowup := (IsModification.birational f).irreducibleSpace
  have : IsReduced (f ⁻¹ᵁ U).toScheme := isReduced_of_isOpenImmersion ((f ∣_ U) ≫ U.ι)
  have := IsSchemeTheoreticallyDominant.isReduced (f ⁻¹ᵁ U).ι
  exact ⟨hm, isIntegral_of_irreducibleSpace_of_isReduced _⟩

/-- The schematic closure used for the strict center is contained in the
total inverse image of the center, also on any selected component. -/
theorem componentCenter_le_strict {k : Type} [Field k] (a : A ⟶ Spec (.of k))
    (f : SectionMatrix L) (W : A.Opens) :
    (componentCenterIdeal a f W).comap (simultaneousComponentToImage a f W) ≤
      componentStrictCenterIdeal a f W := by
  let I := (centerIdeal a f).comap (simultaneousToImage a f)
  let U := I.subschemeι ⁻¹ᵁ (simultaneousVertexIdeal a f).support.compl
  have h : I ≤ strictCenterIdeal a f :=
    (le_of_eq I.ker_subschemeι.symm).trans (Scheme.Hom.le_ker_comp U.ι I.subschemeι)
  rw [componentCenterIdeal, simultaneousComponentToImage, ← Scheme.IdealSheafData.comap_comp,
    morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem third_entry_le_center (f : SectionMatrix L) (i : Fin 2) :
    sectionZeroIdeal L (f i 2) ≤ centerBaseIdeal f := by
  rw [centerBaseIdeal]
  fin_cases i
  · exact le_sup_of_le_left le_sup_left
  · exact le_sup_of_le_left le_sup_right

set_option backward.isDefEq.respectTransparency false in
/-- A component containing a vertex meets the nonvanishing locus of an
entry of the third column, hence is not contained in the blowup center. -/
theorem componentCenter_compl_nonempty {k : Type} [Field k] [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (W : A.Opens) (z : (vertexIdeal f).subscheme) (hz : (vertexIdeal f).subschemeι z ∈ W) :
    ((componentCenterIdeal a f W).support.compl :
      Set (imageIncidenceToBase a f ⁻¹ᵁ W).toScheme).Nonempty := by
  let g := imageIncidenceToBase a f
  let U := g ⁻¹ᵁ W
  obtain ⟨x, hx⟩ := (imageIncidence_vertex_connected a f z).nonempty
  change g x = (vertexIdeal f).subschemeι z at hx
  obtain ⟨V, v, r, hxV, hv, hr, he⟩ := exists_etale_vertex_frame a f z
  obtain ⟨c, hc⟩ := exists_projective_coordinate a 1 ((imageIncidenceIdeal a f).subschemeι x)
  obtain ⟨l, hl, hlr, hlb⟩ := imageChart_reordered a f V v hv r hr c 2
  have hlx : x ∈ Set.range l := by
    rw [hlr, incidenceAmbientChartAt_eq]
    rw [← hx] at hxV
    exact ⟨hxV, hc⟩
  have hne : (l ⁻¹' (U : Set (imageIncidence a f))).Nonempty := by
    obtain ⟨w, hw⟩ := hlx
    refine ⟨w, ?_⟩
    change g (l w) ∈ W
    rwa [hw, hx]
  let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) (rowPivotColumn 2 j)
  let α := incidenceBaseAlgebraMap k a V
  let i := projectivePivotIndex c 0
  have he' := etale_matrixCoefficientMap_reindex α r he (projectivePivotIndex c) (rowPivotColumn 2)
  have hpb := imageChart_isPullback α r'
  have h₀ : (f i 2).app V (1 : Γ(A, V)) = r' 0 0 • v := by
    dsimp only [r', rowPivotColumn, i]
    rw [projectivePivotIndex_zero]
    exact hr _ _
  have hd := dense_lineSection_of_etale_chart f V v hv α r' i 2 h₀
    (algebraMap _ (UniversalImageRing k)) (universalImageChartEquivLocal k)
    (imageChartProjection r') (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r')))
    (MorphismProperty.of_isPullback hpb he') hpb.w (universalImageChart_entry_ne_zero k)
  obtain ⟨w, hw, hw'⟩ := hd.inter_open_nonempty _ (U.isOpen.preimage l.continuous) hne
  have hh : g (l w) ∈ lineSectionOpen (f i 2) := by
    change (l ≫ imageIncidenceToBase a f) w ∈ _
    rw [← hlb]
    exact hw'
  rw [lineSectionOpen_eq_support_compl] at hh
  have hle := third_entry_le_center f i
  rw [componentCenterIdeal, centerIdeal, Scheme.IdealSheafData.compl_support_comap,
    Scheme.IdealSheafData.compl_support_comap]
  exact ⟨⟨l w, hw⟩, fun hmem ↦ hh (Scheme.IdealSheafData.support_antitone hle hmem)⟩

/-- On the chosen pair through a vertex, both actual blowups are integral
and the candidate roof is proper birational over the row resolution. -/
theorem IncidenceComponent.blowup_geometry {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W) :
    IsModification (componentCenterIdeal a f W).blowupToBase ∧
      IsIntegral (componentCenterIdeal a f W).blowup ∧
      IsModification (componentStrictCenterIdeal a f W).blowupToBase ∧
      IsIntegral (componentCommonRoof a f W) ∧ IsModification (componentCommonRoofToRow a f W) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  obtain ⟨hmi, hmr, his, _⟩ := c.simultaneous_geometry h
  let I := componentCenterIdeal a f W
  let J := componentStrictCenterIdeal a f W
  let s := simultaneousComponentToImage a f W
  let U := imageIncidenceToBase a f ⁻¹ᵁ W
  let P := simultaneousComponentOpen a f W
  have := c.image_integral
  have := c.image_closed
  have := imageIncidenceToBase_proper a f
  have : IsNoetherian U.toScheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
    (U.ι ≫ imageIncidenceToBase a f ≫ a)
  have : IsNoetherian P.toScheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType s
  have hI := componentCenter_compl_nonempty a f W z hz
  obtain ⟨_, hx, y, rfl⟩ :=
    (show Dense (Set.range s) from s.denseRange).inter_open_nonempty _ I.support.compl.isOpen hI
  have hJ : (J.support.compl : Set P.toScheme).Nonempty := by
    have hy : y ∈ (I.comap s).support.compl := by
      rw [Scheme.IdealSheafData.compl_support_comap]
      exact hx
    exact ⟨y, fun hmem ↦ hy (Scheme.IdealSheafData.support_antitone
      (componentCenter_le_strict a f W) hmem)⟩
  obtain ⟨h₁, h₂⟩ := integral_modification_blowup I hI
  obtain ⟨h₃, h₄⟩ := integral_modification_blowup J hJ
  exact ⟨h₁, h₂, h₃, h₄, inferInstanceAs
    (IsModification (J.blowupToBase ≫ simultaneousComponentToRow a f W))⟩


/-- A proper birational triangle can be checked after composing with a
modification. The intersection of the two isomorphism loci works. -/
theorem modification_of_comp_modification {Y Z : Scheme} (p : X ⟶ Y) (q : Y ⟶ Z)
    [hq : IsModification q] [hpq : IsModification (p ≫ q)] : IsModification p := by
  have : IsProper p := IsProper.of_comp p q
  obtain ⟨U, hU, _, hu⟩ := hq.exists_isIso_morphismRestrict
  obtain ⟨V, hV, _, hv⟩ := hpq.exists_isIso_morphismRestrict
  let W := U ⊓ V
  have hd : Dense (W : Set Z) := hU.inter_of_isOpen_left hV U.isOpen
  have hi : IsIso (q ∣_ W) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) hu inf_le_left
  have hj : IsIso ((p ≫ q) ∣_ W) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) hv inf_le_right
  have : IsIso (p ∣_ (q ⁻¹ᵁ W) ≫ q ∣_ W) := by rw [← morphismRestrict_comp]; exact hj
  refine ⟨⟨q ⁻¹ᵁ W, hq.dense_preimage hd, ?_, IsIso.of_isIso_comp_right _ (q ∣_ W)⟩⟩
  rw [← Scheme.Hom.comp_preimage]
  exact hpq.dense_preimage hd

/-- Any lift to the image-side blowup is necessarily a modification of
the selected target. -/
theorem IncidenceComponent.lift_modification {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    (q : componentCommonRoof a f W ⟶ (componentCenterIdeal a f W).blowup)
    (hq : q ≫ (componentCenterIdeal a f W).blowupToBase =
      (componentStrictCenterIdeal a f W).blowupToBase ≫ simultaneousComponentToImage a f W) :
    IsModification q := by
  obtain ⟨h₁, _, h₂, _, _⟩ := c.blowup_geometry h z hz
  have := (c.simultaneous_geometry h).1
  have : IsModification (q ≫ (componentCenterIdeal a f W).blowupToBase) := by
    rw [hq]
    infer_instance
  exact modification_of_comp_modification q (componentCenterIdeal a f W).blowupToBase


/-- The exceptional ideal induced by all retained vertices. -/
abbrev componentVertexIdeal {k : Type} [Field k] (a : A ⟶ Spec (.of k))
    (f : SectionMatrix L) (W : A.Opens) :=
  (simultaneousVertexIdeal a f).comap (simultaneousComponentOpen a f W).ι

theorem HasDualEntryDerivations.componentVertex_compl_dense
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) (W : A.Opens) :
    Dense ((componentVertexIdeal a f W).support.compl :
      Set (simultaneousComponentOpen a f W).toScheme) := by
  rw [componentVertexIdeal, simultaneousVertexIdeal, Scheme.IdealSheafData.compl_support_comap,
    Scheme.IdealSheafData.compl_support_comap, ← matrixNonzeroOpen_eq_vertex_support_compl]
  exact (h.smooth_dense_simultaneous a).2.preimage
    (simultaneousComponentOpen a f W).ι.isOpenEmbedding.isOpenMap

/-- Effectivity on the simultaneous incidence suffices. It persists on
the roof by integrality and density of the complement of the vertices. -/
theorem IncidenceComponent.vertex_pullback_effective {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    (hE : (componentVertexIdeal a f W).IsEffectiveCartier) :
    ((componentVertexIdeal a f W).comap
      (componentStrictCenterIdeal a f W).blowupToBase).IsEffectiveCartier := by
  obtain ⟨_, _, hm, hi, _⟩ := c.blowup_geometry h z hz
  let b := (componentStrictCenterIdeal a f W).blowupToBase
  let V : (simultaneousComponentOpen a f W).toScheme.Opens :=
    (componentVertexIdeal a f W).support.compl
  have hd := hm.dense_preimage (V := V) (h.componentVertex_compl_dense a W)
  obtain ⟨y, hy⟩ := hd.nonempty
  apply hE.comap_of_isIntegral
  exact (genericPoint_specializes y).mem_open (b ⁻¹ᵁ V).isOpen hy

theorem HasDualEntryDerivations.componentVertex_effective
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) (W : A.Opens) :
    (componentVertexIdeal a f W).IsEffectiveCartier := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  exact (simultaneousVertexIdeal_effective a f).comap (simultaneousComponentOpen a f W).ι

/-- A flag factorization on the simultaneous component gives the common
proper birational diagram and the total-transform formula. -/
theorem IncidenceComponent.common_modification_of_flag {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    (hflag : (componentCenterIdeal a f W).comap (simultaneousComponentToImage a f W) =
      componentVertexIdeal a f W * componentStrictCenterIdeal a f W) :
    let I := componentCenterIdeal a f W
    let J := componentStrictCenterIdeal a f W
    ∃ q : componentCommonRoof a f W ⟶ I.blowup,
      IsModification q ∧ IsModification (componentCommonRoofToRow a f W) ∧
      q ≫ I.blowupToBase = J.blowupToBase ≫ simultaneousComponentToImage a f W ∧
      (I.comap I.blowupToBase).comap q =
        (componentVertexIdeal a f W).comap J.blowupToBase * J.comap J.blowupToBase := by
  intro I J
  obtain ⟨q, hq, _⟩ := flag_resolution_lift _ _ _ _ hflag
    (c.vertex_pullback_effective h z hz (h.componentVertex_effective a W))
  exact ⟨q, c.lift_modification h z hz q hq, (c.blowup_geometry h z hz).2.2.2.2,
    hq, flag_exceptional_pullback _ _ _ _ hflag hq⟩

end DKInequality.ProjectiveFourfold
