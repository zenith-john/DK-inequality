module

public import DKInequality.FourfoldUniversalRow
public import DKInequality.FourfoldIncidenceVertexCharts
public import DKInequality.FourfoldRankOneTransverse
import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! Smoothness of both incidence schemes, including all points above the vertices. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

/-- Étaleness of a matrix classifying map is independent of the order of its entries. -/
theorem etale_matrixCoefficientMap_reindex {R : Type} [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R)
    (he : Etale (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r))))
    (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) :
    Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap α fun i j ↦ r (ρ i) (σ j)))) := by
  let e := (renameEquiv k (Equiv.prodCongr ρ σ)).toRingEquiv
  have heq : (matrixCoefficientMap α fun i j ↦ r (ρ i) (σ j)) =
      (matrixCoefficientMap α r).comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change _ = matrixCoefficientMap α r (rename (Equiv.prodCongr ρ σ) (C x))
      rw [rename_C, matrixCoefficientMap_C, matrixCoefficientMap_C]
    · rintro ⟨i, j⟩
      change _ = matrixCoefficientMap α r (rename (Equiv.prodCongr ρ σ) (X (i, j)))
      rw [rename_X]
      simp [matrixCoefficientMap]
  rw [heq, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective)
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)

/-- Every isolated reduced vertex has an affine frame on which the six
entries give étale coordinates. -/
theorem exists_etale_vertex_frame [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (z : (vertexIdeal f).subscheme) :
    ∃ (V : A.affineOpens) (v : Γ(L.obj, V)) (r : Fin 2 → Fin 3 → Γ(A, V)),
      (vertexIdeal f).subschemeι z ∈ V.val ∧ L.obj.nonvanishingLocus v = V.val ∧
      (∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) ∧
      Etale (Spec.map (CommRingCat.ofHom
        (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r))) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨V, v, r, b, _, hv, hr, hz⟩ :=
    exists_affineMatrixJacobianOpen_of_reduced_vertex a f z ⊤ trivial
  obtain ⟨v', r', hv', hr', he⟩ := exists_etale_frame_on_JacobianOpen k a V f v hv r hr b
  exact ⟨_, v', r', hz, hv', hr', he⟩

private theorem smooth_chart_of_isPullback {T X Y Z W B S : Scheme} (e : T ≅ X)
    {g : X ⟶ Y} {q : X ⟶ Z} {φ : Y ⟶ W} {π : Z ⟶ W}
    (hpb : IsPullback g q φ π) (he : Etale φ)
    (ρ : W ⟶ S) (hs : SmoothOfRelativeDimension 4 (π ≫ ρ))
    (b : Y ⟶ B) (a : B ⟶ S) (hbase : b ≫ a = φ ≫ ρ) (F : T ⟶ B)
    (hF : e.hom ≫ g ≫ b = F) : SmoothOfRelativeDimension 4 (F ≫ a) := by
  have : Etale q := MorphismProperty.of_isPullback hpb he
  rw [← hF, Category.assoc, Category.assoc, hbase, ← Category.assoc g, hpb.w, Category.assoc]
  have : SmoothOfRelativeDimension 4 (q ≫ π ≫ ρ) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 4) (q ≫ π ≫ ρ))
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 4) (e.hom ≫ q ≫ π ≫ ρ))

theorem matrixCoefficientMap_over_base (a : A ⟶ Spec (.of k)) (V : A.affineOpens)
    (r : Fin 2 → Fin 3 → Γ(A, V)) :
    V.property.fromSpec ≫ a =
      Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)) ≫
        Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k)) := by
  rw [← incidenceBaseAlgebraMap_spec k a V, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g : k →+* Γ(A, V) ↦ Spec.map (CommRingCat.ofHom g))
    (RingHom.ext fun t ↦ (matrixCoefficientMap_C _ _ t).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness in any image-incidence chart above an étale frame. -/
theorem smooth_imageVertexChart (a : A ⟶ Spec (.of k)) (c : Fin 2) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))) :
    let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val
    SmoothOfRelativeDimension 4 (U.ι ≫ imageIncidenceToBase a f ≫ a) := by
  intro U
  let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) j
  let E := imageVertexChartIsoOverBase k a c f V v hv r' (fun i j ↦ hr (projectivePivotIndex c i) j)
  have he' := etale_matrixCoefficientMap_reindex _ _ he (projectivePivotIndex c) (Equiv.refl _)
  rw [← Category.assoc]
  exact smooth_chart_of_isPullback E.val (imageChart_isPullback (incidenceBaseAlgebraMap k a V) r')
    he' _ (universalImageChart_smooth k) _ a (matrixCoefficientMap_over_base a V r') _ E.property

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness in any row-incidence chart above an étale frame. -/
theorem smooth_rowVertexChart (a : A ⟶ Spec (.of k)) (c : Fin 3) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))) :
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 2 c a V).val
    SmoothOfRelativeDimension 4 (U.ι ≫ rowIncidenceToBase a f ≫ a) := by
  intro U
  let r' (i : Fin 2) (j : Fin 3) := r i (rowPivotColumn c j)
  let E := rowVertexChartIsoOverBase k a c f V v hv r' (fun i j ↦ hr i (rowPivotColumn c j))
  have he' := etale_matrixCoefficientMap_reindex _ _ he (Equiv.refl _) (rowPivotColumn c)
  rw [← Category.assoc]
  exact smooth_chart_of_isPullback E.val (rowChart_isPullback (incidenceBaseAlgebraMap k a V) r')
    he' _ (universalRowChart_smooth k) _ a (matrixCoefficientMap_over_base a V r') _ E.property

/-- A property of opens that holds on the nonzero locus and the charts over étale
frames holds on some neighborhood of every point of the incidence scheme. -/
theorem exists_incidence_chart [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (m : ℕ) (I : (projectiveSpaceProduct a m).IdealSheafData)
    (g : I.subscheme ⟶ A) (hg : g = I.subschemeι ≫ incidenceBaseProjection a m)
    (P : I.subscheme.Opens → Prop) (h₁ : P (g ⁻¹ᵁ matrixNonzeroOpen f))
    (h₀ : ∀ (c : Fin (m + 1)) (V : A.affineOpens) (v : Γ(L.obj, V)),
      L.obj.nonvanishingLocus v = V.val →
      ∀ (r : Fin 2 → Fin 3 → Γ(A, V)),
        (∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) →
        Etale (Spec.map (CommRingCat.ofHom
          (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r))) →
        P (I.subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k m c a V).val)) (x : I.subscheme) :
    ∃ U : I.subscheme.Opens, x ∈ U ∧ P U := by
  by_cases hx : g x ∈ ((vertexIdeal f).support : Set A)
  · rw [← (vertexIdeal f).range_subschemeι] at hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨V, v, r, hxV, hv, hr, he⟩ := exists_etale_vertex_frame a f z
    rw [hz, hg] at hxV
    let y := incidenceProjectiveProjection a m (I.subschemeι x)
    have hy : y ∈ ⨆ i : Fin (m + 1), (projectiveChartAt k m i).val := by
      rw [iSup_projectiveChartAt]
      trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    refine ⟨_, ?_, h₀ c V v hv r hr he⟩
    rw [incidenceAmbientChartAt_eq]
    exact ⟨hxV, hc⟩
  · refine ⟨_, ?_, h₁⟩
    rw [matrixNonzeroOpen_eq_vertex_support_compl]
    exact hx

private theorem smooth_incidence_of_chart_cover [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (m : ℕ) (I : (projectiveSpaceProduct a m).IdealSheafData)
    (g : I.subscheme ⟶ A) (hg : g = I.subschemeι ≫ incidenceBaseProjection a m)
    (h₁ : SmoothOfRelativeDimension 4 ((g ⁻¹ᵁ matrixNonzeroOpen f).ι ≫ g ≫ a))
    (h₀ : ∀ (c : Fin (m + 1)) (V : A.affineOpens) (v : Γ(L.obj, V)),
      L.obj.nonvanishingLocus v = V.val →
      ∀ (r : Fin 2 → Fin 3 → Γ(A, V)),
        (∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) →
        Etale (Spec.map (CommRingCat.ofHom
          (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r))) →
        SmoothOfRelativeDimension 4
          ((I.subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k m c a V).val).ι ≫ g ≫ a)) :
    SmoothOfRelativeDimension 4 (g ≫ a) := by
  have h := exists_incidence_chart a f m I g hg
    (fun U ↦ SmoothOfRelativeDimension 4 (U.ι ≫ g ≫ a)) h₁ h₀
  choose U hx hs using h
  have hU : ⨆ x, U x = ⊤ := top_unique fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 4)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 4))
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 4)
    (I.subscheme.openCoverOfIsOpenCover U hU)).mpr hs

set_option backward.isDefEq.respectTransparency false in
/-- Both resolutions are smooth of dimension four, on the entire projective
incidence schemes, for the same choice of the six sections. -/
theorem HasDualEntryDerivations.smooth_incidence
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    SmoothOfRelativeDimension 4 (imageIncidenceToBase a f ≫ a) ∧
      SmoothOfRelativeDimension 4 (rowIncidenceToBase a f ≫ a) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  obtain ⟨hi, hr⟩ := h.smooth_incidence_rankOne a
  exact ⟨smooth_incidence_of_chart_cover a f 1 (imageIncidenceIdeal a f)
      (imageIncidenceToBase a f) rfl hi (fun c ↦ smooth_imageVertexChart a c f),
    smooth_incidence_of_chart_cover a f 2 (rowIncidenceIdeal a f)
      (rowIncidenceToBase a f) rfl hr (fun c ↦ smooth_rowVertexChart a c f)⟩


/-- For either smooth incidence scheme, integrality is equivalent to connectedness. -/
theorem integral_iff_connected_of_smooth_fourfold {X : Scheme} (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 4 p] : IsIntegral X ↔ ConnectedSpace X := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 4 p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
    fun x ↦ isRegularLocalRing_stalk_of_smooth p x
  constructor
  · intro h
    infer_instance
  · intro h
    exact isIntegral_of_connected_of_isRegularLocalRing_stalk X

/-- Each component of a smooth projective fourfold is itself a smooth
integral projective fourfold, with the induced open-subscheme structure. -/
theorem smooth_projective_fourfold_component {X : Scheme} (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 4 p] (hp : @Scheme.IsProjectiveOver k _ X ⟨p⟩) (x : X) :
    letI := SmoothOfRelativeDimension.smooth 4 p
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let U := X.connectedComponentOpen x
    SmoothOfRelativeDimension 4 (U.ι ≫ p) ∧ IsIntegral U.toScheme ∧
      @Scheme.IsProjectiveOver k _ U.toScheme ⟨U.ι ≫ p⟩ := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 4 p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let U := X.connectedComponentOpen x
  have hs : SmoothOfRelativeDimension 4 (U.ι ≫ p) := inferInstanceAs (SmoothOfRelativeDimension (0 + 4) (U.ι ≫ p))
  let _ : X.Over (Spec (.of k)) := ⟨p⟩
  let _ : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  have : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  refine ⟨hs, (integral_iff_connected_of_smooth_fourfold (U.ι ≫ p)).mpr ?_, ?_⟩
  · exact Scheme.connectedSpace_connectedComponentOpen X x
  · exact Scheme.IsProjectiveOver.of_isClosedImmersion k U.ι

end DKInequality.ProjectiveFourfold
