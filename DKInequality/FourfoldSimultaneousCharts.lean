module

public import DKInequality.FourfoldSimultaneousExceptional
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Simultaneous vertex charts as opens of the actual fiber product. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
theorem imageChart_reordered (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) (c : Fin 2) (d : Fin 3) :
    let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) (rowPivotColumn d j)
    let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val
    ∃ l : Spec (.of (ImageChartQuotient r')) ⟶ imageIncidence a f, IsOpenImmersion l ∧
      Set.range l = (U : Set (imageIncidence a f)) ∧
      imageChartProjection r' ≫ V.property.fromSpec = l ≫ imageIncidenceToBase a f := by
  intro r' U
  let r₀ (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) j
  let σ : (Fin 3) ≃ (Fin 3) := rowPivotColumn d
  have hrange : Set.range (imageChartEquation r') = Set.range (imageChartEquation r₀) := by
    change Set.range (imageChartEquation r₀ ∘ σ) = _
    exact σ.surjective.range_comp _
  let P (I : Ideal (MvPolynomial Unit Γ(A, V))) :=
    ∃ l : Spec (.of (MvPolynomial Unit Γ(A, V) ⧸ I)) ⟶ imageIncidence a f, IsOpenImmersion l ∧
      Set.range l = (U : Set (imageIncidence a f)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (MvPolynomial Unit Γ(A, V) ⧸ I))) ≫
        V.property.fromSpec = l ≫ imageIncidenceToBase a f
  change P (Ideal.span (Set.range (imageChartEquation r')))
  rw [hrange]
  let e := imageVertexChartIsoOverBase k a c f V v hv r₀ (fun i j ↦ hr (projectivePivotIndex c i) j)
  refine ⟨e.val.inv ≫ U.ι, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.val.inv.surjective, Set.image_univ, Scheme.Opens.range_ι]
  · rw [Category.assoc]
    exact (Iso.eq_inv_comp e.val).mpr e.property

set_option backward.isDefEq.respectTransparency false in
private theorem rowChart_reordered (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) (c : Fin 2) (d : Fin 3) :
    let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) (rowPivotColumn d j)
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 2 d a V).val
    ∃ l : Spec (.of (RowChartQuotient r')) ⟶ rowIncidence a f, IsOpenImmersion l ∧
      Set.range l = (U : Set (rowIncidence a f)) ∧
      rowChartProjection r' ≫ V.property.fromSpec = l ≫ rowIncidenceToBase a f := by
  intro r' U
  let r₀ (i : Fin 2) (j : Fin 3) := r i (rowPivotColumn d j)
  let σ : (Fin 2 × Fin 3 × Fin 3) ≃ (Fin 2 × Fin 3 × Fin 3) := (Equiv.prodCongr (projectivePivotIndex c) (Equiv.refl (Fin 3 × Fin 3)))
  have hrange : Set.range (rowChartEquation r') = Set.range (rowChartEquation r₀) := by
    change Set.range (rowChartEquation r₀ ∘ σ) = _
    exact σ.surjective.range_comp _
  let P (I : Ideal (MvPolynomial (Fin 2) Γ(A, V))) :=
    ∃ l : Spec (.of (MvPolynomial (Fin 2) Γ(A, V) ⧸ I)) ⟶ rowIncidence a f, IsOpenImmersion l ∧
      Set.range l = (U : Set (rowIncidence a f)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (MvPolynomial (Fin 2) Γ(A, V) ⧸ I))) ≫
        V.property.fromSpec = l ≫ rowIncidenceToBase a f
  change P (Ideal.span (Set.range (rowChartEquation r')))
  rw [hrange]
  let e := rowVertexChartIsoOverBase k a d f V v hv r₀ (fun i j ↦ hr i (rowPivotColumn d j))
  refine ⟨e.val.inv ≫ U.ι, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.val.inv.surjective, Set.image_univ, Scheme.Opens.range_ι]
  · rw [Category.assoc]
    exact (Iso.eq_inv_comp e.val).mpr e.property

theorem exists_projective_coordinate (a : A ⟶ Spec (.of k)) (m : ℕ)
    (y : projectiveSpaceProduct a m) :
    ∃ i, incidenceProjectiveProjection a m y ∈ (projectiveChartAt k m i).val := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [iSup_projectiveChartAt]
  trivial

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the simultaneous incidence above a vertex lies in a
smooth open chart with dense rank-one locus. -/
theorem exists_simultaneous_vertex_chart [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (y : simultaneousIncidence a f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z =
      (simultaneousToImage a f ≫ imageIncidenceToBase a f) y) :
    let p := simultaneousToImage a f ≫ imageIncidenceToBase a f
    ∃ (T : Scheme) (m : T ⟶ simultaneousIncidence a f),
      y ∈ Set.range m ∧ IsOpenImmersion m ∧ SmoothOfRelativeDimension 4 (m ≫ p ≫ a) ∧
      Dense ((m ≫ p) ⁻¹' (matrixNonzeroOpen f : Set A)) ∧
      ((simultaneousVertexIdeal a f).comap m).IsEffectiveCartier := by
  intro p
  let g := imageIncidenceToBase a f
  let q := rowIncidenceToBase a f
  let s := simultaneousToImage a f
  let t := simultaneousToRow a f
  have hw : s ≫ g = t ≫ q := pullback.condition
  obtain ⟨V, v, r, hxV, hv, hr, he⟩ := exists_etale_vertex_frame a f z
  obtain ⟨c, hc⟩ := exists_projective_coordinate a 1 ((imageIncidenceIdeal a f).subschemeι (s y))
  obtain ⟨d, hd⟩ := exists_projective_coordinate a 2 ((rowIncidenceIdeal a f).subschemeι (t y))
  let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) (rowPivotColumn d j)
  obtain ⟨l, hl, hlr, hlb⟩ := imageChart_reordered a f V v hv r hr c d
  obtain ⟨n, hn, hnr, hnb⟩ := rowChart_reordered a f V v hv r hr c d
  let i := imageChartProjection r'
  let j := rowChartProjection r'
  let m := pullback.map i j g q l n V.property.fromSpec hlb hnb
  have hm : y ∈ Set.range m := by
    dsimp only [m]
    rw [Scheme.Pullback.range_map, hlr, hnr, incidenceAmbientChartAt_eq, incidenceAmbientChartAt_eq]
    rw [hz] at hxV
    have hxV' : (t ≫ q) y ∈ V.val := by rw [← hw]; exact hxV
    exact ⟨⟨hxV, hc⟩, ⟨hxV', hd⟩⟩
  have hb : m ≫ p = (pullback.fst i j ≫ i) ≫ V.property.fromSpec := by
    change m ≫ s ≫ g = _
    rw [← Category.assoc, Category.assoc (pullback.fst i j), hlb]
    dsimp only [m, s, g, q]
    rw [simultaneousToImage, pullback.map, pullback.lift_fst, Category.assoc]
  have he' := etale_matrixCoefficientMap_reindex _ _ he (projectivePivotIndex c) (rowPivotColumn d)
  obtain ⟨hs, hD⟩ := smooth_dense_simultaneousChart a f V v hv r' (projectivePivotIndex c 0)
    (rowPivotColumn d 0) (hr _ _) he'
  exact ⟨_, m, hm, inferInstanceAs (IsOpenImmersion
    (pullback.map i j g q l n V.property.fromSpec hlb hnb)),
    by rw [← Category.assoc, hb]; exact hs, by rw [hb]; exact hD, by
      rw [simultaneousVertexIdeal, ← Scheme.IdealSheafData.comap_comp, hb]
      exact simultaneousChart_vertex_effective f V v hv r hr _ (projectivePivotIndex c)
        (rowPivotColumn d) he'⟩

/-- All exceptional fibers together form an effective Cartier divisor on
the simultaneous incidence, including on charts along either coordinate axis. -/
theorem simultaneousVertexIdeal_effective [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)] :
    (simultaneousVertexIdeal a f).IsEffectiveCartier := by
  apply Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro y
  let p := simultaneousToImage a f ≫ imageIncidenceToBase a f
  by_cases hy : p y ∈ Set.range (vertexIdeal f).subschemeι
  · obtain ⟨z, hz⟩ := hy
    obtain ⟨T, m, hm, ho, _, _, hE⟩ := exists_simultaneous_vertex_chart a f y z hz
    exact ⟨T, m, ho, hm, hE⟩
  rw [(vertexIdeal f).range_subschemeι] at hy
  let U : (simultaneousIncidence a f).Opens := (simultaneousVertexIdeal a f).support.compl
  have hy' : y ∈ U := by
    dsimp only [U, simultaneousVertexIdeal]
    rw [Scheme.IdealSheafData.compl_support_comap]
    exact hy
  refine ⟨_, U.ι, inferInstance, ⟨⟨y, hy'⟩, rfl⟩, ?_⟩
  rw [(Scheme.IdealSheafData.comap_eq_top_iff _ _).mpr U.ι_preimage_self]
  exact Scheme.IdealSheafData.isEffectiveCartier_top _

/-- The simultaneous incidence is a smooth fourfold, and the open over
which both projections are isomorphisms is dense. -/
theorem HasDualEntryDerivations.smooth_dense_simultaneous
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    let p := simultaneousToImage a f ≫ imageIncidenceToBase a f
    SmoothOfRelativeDimension 4 (p ≫ a) ∧ Dense (p ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  intro p
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  have hlocal (y : simultaneousIncidence a f) :
      ∃ (T : Scheme) (m : T ⟶ simultaneousIncidence a f),
        y ∈ Set.range m ∧ IsOpenImmersion m ∧ SmoothOfRelativeDimension 4 (m ≫ p ≫ a) ∧
        Dense ((m ≫ p) ⁻¹' (matrixNonzeroOpen f : Set A)) := by
    by_cases hy : p y ∈ Set.range (vertexIdeal f).subschemeι
    · obtain ⟨z, hz⟩ := hy
      obtain ⟨T, m, hm, ho, hs, hd, _⟩ := exists_simultaneous_vertex_chart a f y z hz
      exact ⟨T, m, hm, ho, hs, hd⟩
    rw [(vertexIdeal f).range_subschemeι] at hy
    let U := simultaneousComponentOpen a f (matrixNonzeroOpen f)
    have hy' : p y ∈ matrixNonzeroOpen f := by
      rw [matrixNonzeroOpen_eq_vertex_support_compl]
      exact hy
    refine ⟨_, U.ι, ⟨⟨y, hy'⟩, rfl⟩, inferInstance, ?_, fun x ↦ subset_closure x.property⟩
    rw [show p = simultaneousToImage a f ≫ imageIncidenceToBase a f from rfl, Category.assoc
      (simultaneousToImage a f)]
    exact simultaneousRankOne_smooth a h
  choose T m hm ho hs hd using hlocal
  constructor
  · let 𝒰 : (simultaneousIncidence a f).OpenCover :=
      .mkOfCovers (simultaneousIncidence a f) T m (fun y ↦ ⟨y, hm y⟩) ho
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 4)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 4))
    exact IsZariskiLocalAtSource.of_openCover 𝒰 hs
  · intro y
    obtain ⟨x, hx⟩ := hm y
    have hmem := mem_closure_image (m y).continuous.continuousAt (hd y x)
    rw [hx] at hmem
    exact closure_mono (Set.image_subset_iff.mpr (fun _ hy ↦ hy)) hmem

end DKInequality.ProjectiveFourfold
