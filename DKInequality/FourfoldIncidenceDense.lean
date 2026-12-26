module

public import DKInequality.FourfoldIncidenceSmooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The common rank-one open is dense in both smooth incidence schemes. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
theorem dense_lineSection_of_etale_chart
    (f : SectionMatrix L) (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val)
    (α : k →+* Γ(A, V)) (r : Fin 2 → Fin 3 → Γ(A, V)) (i : Fin 2) (j : Fin 3)
    (hr : (f i j).app V (1 : Γ(A, V)) = r 0 0 • v)
    {T : Scheme} {R : Type} [CommRing R] (β : UniversalMatrixRing k →+* R)
    (E : R ≃+* MvPolynomial (Fin 4) k)
    (g : T ⟶ Spec Γ(A, V)) (q : T ⟶ Spec (.of R)) (he : Etale q)
    (hw : g ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)) =
      q ≫ Spec.map (CommRingCat.ofHom β))
    (hn : β (universalMatrix k 0 0) ≠ 0) :
    Dense ((g ≫ V.property.fromSpec) ⁻¹' (lineSectionOpen (f i j) : Set A)) := by
  have : IsDomain R := E.toMulEquiv.isDomain _
  let U := PrimeSpectrum.basicOpen (β (universalMatrix k 0 0))
  have hd : Dense (U : Set (PrimeSpectrum R)) :=
    U.isOpen.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, hn⟩
  have hV : A.basicOpen (r 0 0) ≤ lineSectionOpen (f i j) := by
    have h := lineSectionOpen_restrict (f i j) V.val
    rw [hr, Scheme.Modules.nonvanishingLocus_smul, hv, inf_eq_left.mpr (A.basicOpen_le _)] at h
    exact h.le.trans inf_le_right
  refine (hd.preimage q.isOpenMap).mono ?_
  intro x hx
  apply hV
  change g x ∈ V.property.fromSpec ⁻¹ᵁ A.basicOpen (r 0 0)
  rw [V.property.fromSpec_preimage_basicOpen]
  let p := universalMatrix k 0 0
  have h : (q ≫ Spec.map (CommRingCat.ofHom β)) x
      ∈ PrimeSpectrum.basicOpen p := hx
  rw [← hw] at h
  change matrixCoefficientMap α r (universalMatrix k 0 0) ∉ (g x).asIdeal at h
  rw [matrixCoefficientMap_entry] at h
  exact h

theorem dense_chart_of_etale
    (f : SectionMatrix L) (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val)
    (α : k →+* Γ(A, V)) (r : Fin 2 → Fin 3 → Γ(A, V)) (i : Fin 2) (j : Fin 3)
    (hr : (f i j).app V (1 : Γ(A, V)) = r 0 0 • v)
    {T : Scheme} {R : Type} [CommRing R] (β : UniversalMatrixRing k →+* R)
    (E : R ≃+* MvPolynomial (Fin 4) k)
    (g : T ⟶ Spec Γ(A, V)) (q : T ⟶ Spec (.of R)) (he : Etale q)
    (hw : g ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)) =
      q ≫ Spec.map (CommRingCat.ofHom β))
    (hn : β (universalMatrix k 0 0) ≠ 0) :
    Dense ((g ≫ V.property.fromSpec) ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  apply (dense_lineSection_of_etale_chart f V v hv α r i j hr β E g q he hw hn).mono
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem dense_chart_of_isPullback
    (f : SectionMatrix L) (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val)
    (α : k →+* Γ(A, V)) (r : Fin 2 → Fin 3 → Γ(A, V)) (i : Fin 2) (j : Fin 3)
    (hr : (f i j).app V (1 : Γ(A, V)) = r 0 0 • v)
    {T X : Scheme} {R : Type} [CommRing R] [Algebra (UniversalMatrixRing k) R]
    (e : T ≅ X) (E : R ≃+* MvPolynomial (Fin 4) k)
    {g : X ⟶ Spec Γ(A, V)} {q : X ⟶ Spec (.of R)}
    (hpb : IsPullback g q (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (algebraMap (UniversalMatrixRing k) R))))
    (he : Etale (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r))))
    (hn : algebraMap _ R (universalMatrix k 0 0) ≠ 0)
    (F : T ⟶ A) (hF : e.hom ≫ g ≫ V.property.fromSpec = F) :
    Dense (F ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  have : Etale q := MorphismProperty.of_isPullback hpb he
  rw [← hF, ← Category.assoc]
  exact dense_chart_of_etale f V v hv α r i j hr (algebraMap _ R) E
    (e.hom ≫ g) (e.hom ≫ q) inferInstance (by rw [Category.assoc, hpb.w, Category.assoc]) hn

set_option backward.isDefEq.respectTransparency false in
private theorem dense_imageVertexChart (a : A ⟶ Spec (.of k)) (c : Fin 2) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))) :
    let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val
    Dense ((U.ι ≫ imageIncidenceToBase a f) ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) j
  let E := imageVertexChartIsoOverBase k a c f V v hv r' (fun i j ↦ hr (projectivePivotIndex c i) j)
  have he' := etale_matrixCoefficientMap_reindex _ _ he (projectivePivotIndex c) (Equiv.refl _)
  exact dense_chart_of_isPullback f V v hv (incidenceBaseAlgebraMap k a V) r'
    (projectivePivotIndex c 0) 0 (hr (projectivePivotIndex c 0) 0) E.val (universalImageChartEquivLocal k)
    (imageChart_isPullback _ r') he' (universalImageChart_entry_ne_zero k) _ E.property

set_option backward.isDefEq.respectTransparency false in
private theorem dense_rowVertexChart (a : A ⟶ Spec (.of k)) (c : Fin 3) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))) :
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 2 c a V).val
    Dense ((U.ι ≫ rowIncidenceToBase a f) ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  let r' (i : Fin 2) (j : Fin 3) := r i (rowPivotColumn c j)
  let E := rowVertexChartIsoOverBase k a c f V v hv r' (fun i j ↦ hr i (rowPivotColumn c j))
  have he' := etale_matrixCoefficientMap_reindex _ _ he (Equiv.refl _) (rowPivotColumn c)
  exact dense_chart_of_isPullback f V v hv (incidenceBaseAlgebraMap k a V) r'
    0 (rowPivotColumn c 0) (hr 0 (rowPivotColumn c 0)) E.val (universalRowChartEquiv k)
    (rowChart_isPullback _ r') he' (universalRowChart_entry_ne_zero k) _ E.property

private theorem dense_incidence_of_chart_cover [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (m : ℕ) (I : (projectiveSpaceProduct a m).IdealSheafData)
    (g : I.subscheme ⟶ A) (hg : g = I.subschemeι ≫ incidenceBaseProjection a m)
    (h₀ : ∀ (c : Fin (m + 1)) (V : A.affineOpens) (v : Γ(L.obj, V)),
      L.obj.nonvanishingLocus v = V.val →
      ∀ (r : Fin 2 → Fin 3 → Γ(A, V)),
        (∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) →
        Etale (Spec.map (CommRingCat.ofHom
          (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r))) →
        Dense (((I.subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k m c a V).val).ι ≫ g) ⁻¹'
          (matrixNonzeroOpen f : Set A))) :
    Dense (g ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  let P (U : I.subscheme.Opens) := Dense ((U.ι ≫ g) ⁻¹' (matrixNonzeroOpen f : Set A))
  have h₁ : P (g ⁻¹ᵁ matrixNonzeroOpen f) := fun y ↦ subset_closure y.property
  intro x
  obtain ⟨U, hx, h⟩ := exists_incidence_chart a f m I g hg P h₁ h₀ x
  have hm := mem_closure_image U.ι.continuous.continuousAt (h ⟨x, hx⟩)
  exact closure_mono (Set.image_subset_iff.mpr (fun _ hy ↦ hy)) hm

/-- The common rank-one locus is dense on each resolution. At a vertex,
this follows by pulling back the nonvanishing set of a coordinate on
affine four-space along an étale map. -/
theorem dense_incidence_rankOne [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)] :
    Dense (imageIncidenceToBase a f ⁻¹' (matrixNonzeroOpen f : Set A)) ∧
      Dense (rowIncidenceToBase a f ⁻¹' (matrixNonzeroOpen f : Set A)) :=
  ⟨dense_incidence_of_chart_cover a f 1 (imageIncidenceIdeal a f) (imageIncidenceToBase a f)
    rfl (fun c ↦ dense_imageVertexChart a c f),
   dense_incidence_of_chart_cover a f 2 (rowIncidenceIdeal a f) (rowIncidenceToBase a f)
    rfl (fun c ↦ dense_rowVertexChart a c f)⟩

private theorem integral_iff_connected_dense_open {X : Scheme} (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 4 p] (U : X.Opens) (hd : Dense (U : Set X)) :
    IsIntegral X ↔ ConnectedSpace U.toScheme := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hd.nonempty
    have : Nonempty U.toScheme := ⟨⟨x, hx⟩⟩
    have := U.ι.isOpenEmbedding.irreducibleSpace
    infer_instance
  · intro h
    apply (integral_iff_connected_of_smooth_fourfold p).mpr
    apply connectedSpace_iff_univ.mpr
    rw [← hd.closure_eq]
    exact (isConnected_iff_connectedSpace.mpr h).closure

/-- Integrality of either smooth resolution is equivalent to connectedness
of the same rank-one scheme. -/
theorem HasDualEntryDerivations.integral_incidence_iff
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    (IsIntegral (imageIncidence a f) ↔ ConnectedSpace (rankOneLocus f).toScheme) ∧
    (IsIntegral (rowIncidence a f) ↔ ConnectedSpace (rankOneLocus f).toScheme) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  obtain ⟨hi, hr⟩ := h.smooth_incidence a
  obtain ⟨hdi, hdr⟩ := dense_incidence_rankOne a f
  exact ⟨(integral_iff_connected_dense_open (imageIncidenceToBase a f ≫ a)
    (imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f) hdi).trans
      (imageIncidenceRankOneIso ℂ a f).hom.homeomorph.connectedSpace_iff,
    (integral_iff_connected_dense_open (rowIncidenceToBase a f ≫ a)
    (rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f) hdr).trans
      (rowIncidenceRankOneIso ℂ a f).hom.homeomorph.connectedSpace_iff⟩

end DKInequality.ProjectiveFourfold
