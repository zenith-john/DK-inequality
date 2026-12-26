module

public import DKInequality.FourfoldImageBlowupSmooth
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-! Two independent local equations for the strict center in the simultaneous model. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

private abbrev ratioX (j : Fin 4) : SimultaneousChartRing ℂ :=
  algebraMap (RowModel ℂ) _ (X j)

set_option maxHeartbeats 500000 in
private theorem ratio_derivative (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    ∃ D : Derivation ℚ (SimultaneousChartRing ℂ) (SimultaneousChartRing ℂ),
      D (flagSlope ℂ) = 0 ∧
      ∀ i, D (ratioX i) = if i = j then 1 else 0 := by
  let d : Derivation ℚ (RowModel ℂ) (RowModel ℂ) := (pderiv j).restrictScalars ℚ
  let f := algebraMap (RowModel ℂ) (SimultaneousChartRing ℂ)
  let r := rowModelEntry ℂ
  let t := imageSlope r
  have hd (i : Fin 4) : d (X i) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · simp [d, h]
    · simp [d, h]
  have ht (n) : f (d (r 1 n)) + t * f ((0 : Derivation ℚ (RowModel ℂ) (RowModel ℂ)) (r 1 n)) =
      (f (d (r 0 n)) + t * f ((0 : Derivation ℚ (RowModel ℂ) (RowModel ℂ)) (r 0 n))) * t := by
    have hs : f (X 1) = f (X 0) * t := simultaneousChart_relation ℂ
    have h₀ : (0 : Fin 4) ≠ j := by rcases hj with rfl | rfl <;> decide
    have h₁ : (1 : Fin 4) ≠ j := by rcases hj with rfl | rfl <;> decide
    simp only [r, rowModelEntry, Matrix.cons_val_one, Matrix.cons_val_zero, Derivation.leibniz,
      hd, ite_eq_right h₀, ite_eq_right h₁, smul_eq_mul, mul_zero, add_zero, map_mul, hs,
      FunLike.coe_zero, Pi.zero_apply, map_zero]
    ring
  obtain ⟨D, hD, hdf⟩ := imageChart_derivation_of_tangent r d 0 ht
  refine ⟨D, hD, fun i ↦ ?_⟩
  have h := hdf (X i)
  rw [hd] at h
  by_cases hi : i = j <;> simpa [hi, ratioX, r] using h

private theorem ratio_pair {R : Type} [CommRing R] [Algebra ℚ R]
    (x y t : R) (D E : Derivation ℚ R R)
    (hD : D x = 1) (hE : E x = 0) (hy : E y = 1) (ht : E t = 0) :
    IndependentPair x (y + t) ∧ IndependentPair x (1 + t * y) ∧ IndependentPair x 1 := by
  refine ⟨⟨D, E, hD, hE, ?_⟩, ⟨D, E, hD, hE, ?_⟩, ⟨D, E, hD, hE, ?_⟩⟩
  · intro P hP _ _
    rw [map_add, hy, ht, add_zero]
    exact P.one_notMem
  · intro P hP _ hb
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hy, ht,
      smul_zero, add_zero, smul_eq_mul, mul_one]
    intro h
    exact P.one_notMem (by simpa using P.sub_mem hb (P.mul_mem_right y h))
  · intro P hP _ h
    exact (P.one_notMem h).elim

private theorem span_residual {R : Type} [CommRing R] (x t b : R) :
    Ideal.span {x, t * x, b} = Ideal.span {x, b} ∧
    Ideal.span {t * x, x, b} = Ideal.span {x, b} := by
  have hx : t * x ∈ Ideal.span {x, b} :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have h : Ideal.span {t * x, x, b} = Ideal.span {x, b} := by
    rw [Ideal.span_insert, sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)]
  exact ⟨by rw [Set.insert_comm, h], h⟩

set_option maxHeartbeats 900000 in
/-- If the third column is the pivot, the strict center is empty on
this chart. Otherwise one coordinate equation and the trace equation
cut it out transversely. -/
theorem flagResidual_pair (c : Fin 2) (d : Fin 3) :
    ∃ a b : SimultaneousChartRing ℂ, IndependentPair a b ∧
      flagResidualIdeal ℂ (projectivePivotIndex c) (rowPivotColumn d) =
        Ideal.span {a, b} := by
  obtain ⟨D, _, hd⟩ := ratio_derivative 3 (Or.inr rfl)
  obtain ⟨E, ht, he⟩ := ratio_derivative 2 (Or.inl rfl)
  let x := ratioX 3
  let y := ratioX 2
  let t := flagSlope ℂ
  obtain ⟨hp, hq, hr⟩ := ratio_pair x y t D E (by simp [x, hd])
    (by simp [x, he]) (by simp [y, he]) ht
  have hu : Ideal.span {x, (1 : SimultaneousChartRing ℂ)} = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))
  fin_cases c <;> fin_cases d
  · refine ⟨x, 1 + t * y, hq, ?_⟩
    change Ideal.span {1 * x, t * x, 1 * 1 + t * y} = _
    rw [one_mul, one_mul, (span_residual x t _).1]
  · refine ⟨x, y + t, hp, ?_⟩
    change Ideal.span {1 * x, t * x, 1 * y + t * 1} = _
    rw [one_mul, one_mul, mul_one, (span_residual x t _).1]
  · refine ⟨x, 1, hr, ?_⟩
    change Ideal.span {1 * 1, t * 1, 1 * y + t * x} = _
    rw [hu, one_mul]
    exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))
  · refine ⟨x, y + t, hp, ?_⟩
    change Ideal.span {t * x, 1 * x, t * 1 + 1 * y} = _
    rw [one_mul, one_mul, mul_one, add_comm t y, (span_residual x t _).2]
  · refine ⟨x, 1 + t * y, hq, ?_⟩
    change Ideal.span {t * x, 1 * x, t * y + 1 * 1} = _
    rw [one_mul, one_mul, add_comm (t * y) 1, (span_residual x t _).2]
  · refine ⟨x, 1, hr, ?_⟩
    change Ideal.span {t * 1, 1 * 1, t * y + 1 * x} = _
    rw [hu, one_mul]
    exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))

abbrev flagModelToField :=
  Spec.map (CommRingCat.ofHom (simultaneousMatrixMap ℂ)) ≫
    Spec.map (CommRingCat.ofHom (C : ℂ →+* UniversalMatrixRing ℂ))

theorem flagResidual_planeModel (c : Fin 2) (d : Fin 3)
    (x : Spec (.of (SimultaneousChartRing ℂ))) :
    let J := flagSpecIdeal (flagResidualIdeal ℂ (projectivePivotIndex c) (rowPivotColumn d))
    x ∈ J.support → PlaneModelAt flagModelToField J x := by
  intro J hx
  have := simultaneousMatrixMap_smooth ℂ
  have : Smooth flagModelToField := SmoothOfRelativeDimension.smooth 4 _
  obtain ⟨a, b, hab, he⟩ := flagResidual_pair c d
  refine planeModelAt_of_independent_chart _ _ (𝟙 _) a b hab ?_ x hx ⟨x, rfl⟩
  dsimp only [J]
  rw [Scheme.IdealSheafData.comap_id, he]

end DKInequality.ProjectiveFourfold
