module

public import DKInequality.PlaneIdealIntersection
public import DKInequality.FourfoldEtaleDiagram
import all DKInequality.FourfoldFlagModel
import all DKInequality.FourfoldSimultaneousEtale
import Mathlib.Algebra.MvPolynomial.Division
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The two row equations form a regular pair in the étale model. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable (k : Type) [Field k]

abbrev rowVariable (i : Fin 2) : RowModel k := ![X 0, X 1] i
abbrev rowDivisor (i : Fin 2) := flagSpecIdeal (Ideal.span {rowVariable k i})

theorem rowDivisor_effective (i : Fin 2) : (rowDivisor k i).IsEffectiveCartier := by
  have hn : rowVariable k i ≠ 0 := by fin_cases i <;> exact X_ne_zero _
  have h : IsSMulRegular (RowModel k) (rowVariable k i) := fun _ _ ↦ mul_left_cancel₀ hn
  rw [rowDivisor, flagSpecIdeal, Ideal.map_span, Set.image_singleton]
  have hc := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop
    (𝟙 (Spec (.of (RowModel k)))) (Scheme.isSMulRegular_ΓSpecIso_inv h)
  rwa [Scheme.Hom.id_appTop] at hc

theorem rowDivisor_regular :
    ((rowDivisor k 0).comap (rowDivisor k 1).subschemeι).IsEffectiveCartier := by
  let J := Ideal.span {(X 1 : RowModel k)}
  have : J.IsPrime := Ideal.span_singleton_prime (X_ne_zero _) |>.mpr prime_X
  have h : Ideal.Quotient.mk J (X 0) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, show J = Ideal.span {(X 1 : RowModel k)} from rfl,
      Ideal.mem_span_singleton, X_dvd_X]
    decide
  exact flagSpecIdeal_regular_mod J (X 0) (fun _ _ ↦ mul_left_cancel₀ h)

theorem rowDivisor_model (i : Fin 2) :
    (Ideal.span (Set.range (rowModelEntry k i))) = Ideal.span {rowVariable k i} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rintro _ ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨![1, X 2, X 3] j, rfl⟩
  · have he : rowVariable k i = rowModelEntry k i 0 := by
      simp [rowVariable, rowModelEntry]
    rw [he]
    exact Ideal.subset_span (Set.mem_range_self _)

variable {k}
theorem rowDivisor_model_pullback {T : Scheme} (l : T ⟶ Spec (.of (RowModel k))) [Flat l] :
    (((rowDivisor k 0).comap l).comap ((rowDivisor k 1).comap l).subschemeι).IsEffectiveCartier := by
  let J := rowDivisor k 1
  let j := (J.comap l).subschemeMap J l (J.le_map_comap l)
  have hp := flag_subscheme_pullback J l
  have : Flat j := MorphismProperty.of_isPullback hp (inferInstance : Flat l)
  rw [← comap_comp, hp.w, comap_comp]
  exact (rowDivisor_regular k).comap j

namespace AbelianFourfoldModel
local notation "a₆" => fourfoldAbelianBase.toOver.hom

variable (B : AbelianFourfoldModel) (V : fourfoldAbelianBase.toScheme.affineOpens)
  (v : Γ(fourfoldHyperplane.obj, V)) (hv : fourfoldHyperplane.obj.nonvanishingLocus v = V.val)
  (r : Fin 2 → Fin 3 → Γ(fourfoldAbelianBase.toScheme, V))
  (hr : ∀ i j, (B.f i j).app V (1 : Γ(fourfoldAbelianBase.toScheme, V)) = r i j • v)
include hv hr

theorem rowIdeal_frame (i : Fin 2) :
    (B.rowIdeal i).ideal V = Ideal.span (Set.range (r i)) := by
  let L := fourfoldHyperplane
  have hw (S : _) (j : S ⟶ V.val) :
      Function.Bijective fun c : Γ(fourfoldAbelianBase.toScheme, S) ↦
        c • L.obj.presheaf.map j.op v := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff v (𝟙 V.val)).mp hv.ge S j
  let frame := normalizedDualFrameOfGenerator L V v hw
  have hnorm := normalizedDualFrameOfGenerator_pairing L V v hw
  have h (j : Fin 3) : sectionCoefficient L (B.f i j) V frame = r i j :=
    sectionCoefficient_eq_of_app_one L (B.f i j) V frame v _ hnorm (hr i j)
  rw [rowIdeal, sectionFamily_ideal_eq_span L (B.f i) V frame]
  exact congrArg (Ideal.span ∘ Set.range) (funext h)

theorem rowIdeal_chart (σ : Fin 3 ≃ Fin 3) (i : Fin 2) :
    let α := incidenceBaseAlgebraMap ℂ a₆ V
    let r' (i : Fin 2) (j : Fin 3) := r i (σ j)
    (B.rowIdeal i).comap (rowChartProjection r' ≫ V.property.fromSpec) =
      (rowDivisor ℂ i).comap (rowLocal α r') := by
  intro α r'
  have h : Set.range (r i) = Set.range (r' i) := (σ.surjective.range_comp (r i)).symm
  have he := (rowModel_isPullback α r').w
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at he
  rw [rowLocal, ← Spec.map_comp]
  rw [comap_comp, comap_fromSpec_eq_ofIdealTop, B.rowIdeal_frame V v hv r hr, h,
    rowChartProjection, comap_ofIdealTop_map_ΓSpecIso_inv, rowDivisor, flagSpecIdeal,
    comap_ofIdealTop_map_ΓSpecIso_inv, ← rowDivisor_model]
  simp only [Ideal.map_span, ← Set.range_comp]
  congr 3
  funext j
  have hh := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hj := DFunLike.congr_fun hh (universalMatrix ℂ i j)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    matrixCoefficientMap_entry] at hj
  simp only [Function.comp_apply, CommRingCat.hom_ofHom]
  exact congrArg (Scheme.ΓSpecIso _).inv.hom hj

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
