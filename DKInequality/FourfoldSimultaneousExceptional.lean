module

public import DKInequality.FourfoldSimultaneousEtale
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Mathlib.Tactic.FinCases

/-! The exceptional ideal of the simultaneous incidence in every vertex chart. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

abbrev matrixOriginIdeal (k : Type) [Field k] : Ideal (UniversalMatrixRing k) :=
  Ideal.span (Set.range fun p : MatrixEntry ↦ universalMatrix k p.1 p.2)

abbrev matrixOriginSheaf (k : Type) [Field k] :
    (Spec (.of (UniversalMatrixRing k))).IdealSheafData :=
  ofIdealTop ((matrixOriginIdeal k).map (Scheme.ΓSpecIso (.of (UniversalMatrixRing k))).inv.hom)

theorem matrixOriginIdeal_map {R : Type} [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) :
    (matrixOriginIdeal k).map (matrixCoefficientMap α r) =
      Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) := by
  rw [matrixOriginIdeal, Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, matrixCoefficientMap_entry]

theorem matrixOriginIdeal_simultaneous (k : Type) [Field k] :
    (matrixOriginIdeal k).map (simultaneousMatrixMap k) =
      Ideal.span {algebraMap _ (SimultaneousChartRing k) (rowModelEntry k 0 0)} := by
  let b := algebraMap (RowModel k) (SimultaneousChartRing k)
  rw [simultaneousMatrixMap, ← Ideal.map_map, matrixOriginIdeal_map, Ideal.map_span,
    ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change b (rowModelEntry k i j) ∈ Ideal.span {b (rowModelEntry k 0 0)}
    have h : b (X 1) = b (X 0) * Ideal.Quotient.mk _ (X ()) := simultaneousChart_relation k
    simp only [rowModelEntry, Matrix.cons_val_zero, mul_one, map_mul]
    apply Ideal.mul_mem_right
    fin_cases i
    · exact Ideal.subset_span (Set.mem_singleton _)
    · change b (X 1) ∈ _
      rw [h]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_range_self (0, 0)))

/-- In each affine chart of the simultaneous universal incidence the
exceptional scheme is the Cartier divisor of the first matrix entry. -/
theorem matrixOriginSheaf_simultaneous_effective (k : Type) [Field k] :
    ((matrixOriginSheaf k).comap
      (Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)))).IsEffectiveCartier := by
  have : IsDomain (SimultaneousChartRing k) := (simultaneousChartEquiv k).toMulEquiv.isDomain _
  have h : IsSMulRegular (SimultaneousChartRing k)
      (algebraMap _ (SimultaneousChartRing k) (rowModelEntry k 0 0)) :=
    fun _ _ hab ↦ mul_left_cancel₀ (simultaneousChart_entry_ne_zero k) hab
  rw [matrixOriginSheaf, comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
    matrixOriginIdeal_simultaneous, Ideal.map_span, Set.image_singleton]
  have hC := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop
    (𝟙 (Spec (.of (SimultaneousChartRing k)))) (Scheme.isSMulRegular_ΓSpecIso_inv h)
  rwa [Scheme.Hom.id_appTop] at hC

set_option backward.isDefEq.respectTransparency false in
theorem vertexIdeal_comap_matrixOrigin (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (α : k →+* Γ(A, V)) (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) :
    (vertexIdeal f).comap V.property.fromSpec =
    (matrixOriginSheaf k).comap (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap α fun i j ↦ r (ρ i) (σ j)))) := by
  rw [comap_fromSpec_eq_ofIdealTop, matrixOriginSheaf, comap_ofIdealTop_map_ΓSpecIso_inv,
    CommRingCat.hom_ofHom, matrixOriginIdeal_map]
  have hs : Set.range (fun p : MatrixEntry ↦ r (ρ p.1) (σ p.2)) =
      Set.range (fun p : MatrixEntry ↦ r p.1 p.2) :=
    (Equiv.prodCongr ρ σ).surjective.range_comp (fun p : MatrixEntry ↦ r p.1 p.2)
  rw [hs]
  exact congrArg (fun I : Ideal Γ(A, V) ↦ ofIdealTop (X := Spec Γ(A, V))
    (I.map (Scheme.ΓSpecIso Γ(A, V)).inv.hom))
    (vertexIdeal_eq_span_entryCoefficients f V v hv r hr)

/-- Flat pullback of the universal Cartier equation on a vertex chart. -/
theorem simultaneousChart_vertex_effective (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (α : k →+* Γ(A, V)) (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3)
    (he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap α fun i j ↦ r (ρ i) (σ j))))) :
    let r' (i : Fin 2) (j : Fin 3) := r (ρ i) (σ j)
    let p := imageChartProjection r'
    let q := rowChartProjection r'
    ((vertexIdeal f).comap ((pullback.fst p q ≫ p) ≫ V.property.fromSpec)).IsEffectiveCartier := by
  intro r' p q
  obtain ⟨l, hl, hw⟩ := exists_etale_simultaneousChart α r' he
  rw [comap_comp, vertexIdeal_comap_matrixOrigin f V v hv r hr α ρ σ, ← comap_comp, hw, comap_comp]
  exact (matrixOriginSheaf_simultaneous_effective k).comap l

end DKInequality.ProjectiveFourfold
