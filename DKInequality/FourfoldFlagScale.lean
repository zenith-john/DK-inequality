module

public import DKInequality.FourfoldSimultaneousExceptional
import Mathlib.Tactic.FinCases

/-! A regular equation on the residual center in the simultaneous chart. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {R : Type} [CommRing R] [IsDomain R]

/-- If the equations are fixed by specialization at a coordinate equal
to zero, that coordinate acts injectively on the quotient. -/
theorem regular_mod_span_of_retraction (a : R) (ha : a ≠ 0) (e : R →+* R)
    (he : e a = 0) (hd : ∀ r, r - e r ∈ Ideal.span {a})
    (S : Set R) (hs : ∀ r ∈ S, e r = r) :
    IsSMulRegular (R ⧸ Ideal.span S) (Ideal.Quotient.mk (Ideal.span S) a) := by
  let J := Ideal.span S
  let K := Ideal.span {a} * J
  have hmem (x : R) (hx : x ∈ J) : x - e x ∈ K := by
    induction hx using Submodule.span_induction with
    | mem x hx => rw [hs x hx, sub_self]; exact K.zero_mem
    | zero => simp
    | add x y _ _ h₁ h₂ =>
      rw [map_add, add_sub_add_comm]
      exact K.add_mem h₁ h₂
    | smul r x hx ih =>
      rw [smul_eq_mul, map_mul,
        show r * x - e r * e x = (r - e r) * x + e r * (x - e x) by ring]
      exact K.add_mem (Ideal.mul_mem_mul (hd r) hx) (K.mul_mem_left _ ih)
  have hcancel (x : R) (hx : a * x ∈ J) : x ∈ J := by
    have h := hmem _ hx
    rw [map_mul, he, zero_mul, sub_zero] at h
    obtain ⟨z, hz, heq⟩ := Ideal.mem_span_singleton_mul.mp h
    exact mul_left_cancel₀ ha heq ▸ hz
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk J a * Ideal.Quotient.mk J x =
    Ideal.Quotient.mk J a * Ideal.Quotient.mk J y at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (hcancel _ h)

variable (k : Type) [Field k]

abbrev flagScale : SimultaneousChartRing k :=
  algebraMap _ _ (X 0 : RowModel k)

abbrev flagSlope : SimultaneousChartRing k :=
  Ideal.Quotient.mk _ (X ())

abbrev flagRatio (j : Fin 3) : SimultaneousChartRing k :=
  ![1, algebraMap _ _ (X 2 : RowModel k), algebraMap _ _ (X 3 : RowModel k)] j

abbrev flagDirection (i : Fin 2) (j : Fin 3) : SimultaneousChartRing k :=
  ![1, flagSlope k] i * flagRatio k j

theorem flagScale_ne_zero : flagScale k ≠ 0 := by
  have h := simultaneousChart_entry_ne_zero k
  simp only [rowModelEntry, Matrix.cons_val_zero, mul_one] at h
  exact h

theorem simultaneousMatrixMap_entry (i : Fin 2) (j : Fin 3) :
    simultaneousMatrixMap k (universalMatrix k i j) = flagScale k * flagDirection k i j := by
  rw [simultaneousMatrixMap, RingHom.comp_apply, matrixCoefficientMap_entry, rowModelEntry, map_mul]
  have hr : algebraMap _ (SimultaneousChartRing k)
      (![1, X 2, X 3] j : RowModel k) = flagRatio k j := by
    fin_cases j <;> simp [flagRatio]
  rw [hr, flagDirection, ← mul_assoc]
  congr 1
  fin_cases i
  · simp [flagScale]
  · exact simultaneousChart_relation k

private def scaleZeroCoeff : RowModel k →+* SimultaneousChartRing k :=
  eval₂Hom (algebraMap k _) ![0, 0, algebraMap _ _ (X 2 : RowModel k),
    algebraMap _ _ (X 3 : RowModel k)]

private def scaleZero : SimultaneousChartRing k →+* SimultaneousChartRing k :=
  Ideal.Quotient.lift _ (eval₂Hom (scaleZeroCoeff k) (fun _ ↦ flagSlope k))
    (by
      have h : Ideal.span (Set.range (imageChartEquation (rowModelEntry k))) ≤
          RingHom.ker (eval₂Hom (scaleZeroCoeff k) fun _ ↦ flagSlope k) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change eval₂Hom _ _ (imageChartEquation (rowModelEntry k) j) = 0
        rw [imageChartEquation, map_sub, map_mul, eval₂Hom_C, eval₂Hom_C]
        simp [rowModelEntry, scaleZeroCoeff]
      exact fun _ hx ↦ h hx)

private theorem scaleZero_mk (p : MvPolynomial Unit (RowModel k)) :
    scaleZero k (Ideal.Quotient.mk _ p) = eval₂Hom (scaleZeroCoeff k) (fun _ ↦ flagSlope k) p :=
  Ideal.Quotient.lift_mk _ _ _

private theorem scaleZero_coeff (p : RowModel k) :
    scaleZero k (algebraMap _ (SimultaneousChartRing k) p) = scaleZeroCoeff k p := by
  change scaleZero k (Ideal.Quotient.mk _ (C p)) = _
  rw [scaleZero_mk, eval₂Hom_C]

private theorem scaleZero_scale : scaleZero k (flagScale k) = 0 := by
  rw [flagScale, scaleZero_coeff, scaleZeroCoeff, eval₂Hom_X']
  rfl

private theorem scaleZero_slope : scaleZero k (flagSlope k) = flagSlope k := by
  rw [flagSlope, scaleZero_mk, eval₂Hom_X']

private theorem scaleZero_direction (i : Fin 2) (j : Fin 3) :
    scaleZero k (flagDirection k i j) = flagDirection k i j := by
  rw [flagDirection, map_mul]
  congr 1
  · fin_cases i <;> simp [scaleZero_slope]
  · fin_cases j <;> simp [flagRatio, scaleZero_coeff, scaleZeroCoeff]

set_option maxHeartbeats 500000 in
private theorem scaleZero_sub_mem (p : SimultaneousChartRing k) :
    p - scaleZero k p ∈ Ideal.span {flagScale k} := by
  let I := Ideal.span {flagScale k}
  let q := Ideal.Quotient.mk I
  have hq : q (flagScale k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : q.comp (scaleZero k) = q := by
    apply Ideal.Quotient.ringHom_ext
    apply ringHom_ext
    · have hc : (q.comp (scaleZeroCoeff k)) =
          q.comp (algebraMap (RowModel k) (SimultaneousChartRing k)) := by
        apply ringHom_ext
        · intro t
          rw [RingHom.comp_apply, scaleZeroCoeff, eval₂Hom_C]
          rfl
        · intro i
          rw [RingHom.comp_apply, scaleZeroCoeff, eval₂Hom_X', RingHom.comp_apply]
          fin_cases i
          · change q 0 = q (flagScale k)
            rw [map_zero, hq]
          · change q 0 = q (algebraMap _ _ (X 1 : RowModel k))
            rw [map_zero, simultaneousChart_relation, map_mul, hq]
            exact (zero_mul (q (flagSlope k))).symm
          · rfl
          · rfl
      intro t
      change q (scaleZero k (algebraMap _ (SimultaneousChartRing k) t)) =
        q (algebraMap _ (SimultaneousChartRing k) t)
      rw [scaleZero_coeff]
      exact RingHom.congr_fun hc t
    · intro i
      obtain rfl : i = () := Subsingleton.elim _ _
      exact congrArg q (scaleZero_slope k)
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun he p).symm

abbrev flagResidualSet (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) : Set (SimultaneousChartRing k) :=
  {flagDirection k (ρ.symm 0) (σ.symm 2), flagDirection k (ρ.symm 1) (σ.symm 2),
   flagDirection k (ρ.symm 0) (σ.symm 0) + flagDirection k (ρ.symm 1) (σ.symm 1)}

abbrev flagResidualIdeal (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) :=
  Ideal.span (flagResidualSet k ρ σ)

/-- The scale coordinate is a nonzerodivisor modulo the residual
equations, including in charts where the residual center is empty. -/
theorem flagScale_regular_mod_residual (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3) :
    IsSMulRegular (SimultaneousChartRing k ⧸ flagResidualIdeal k ρ σ)
      (Ideal.Quotient.mk (flagResidualIdeal k ρ σ) (flagScale k)) := by
  have : IsDomain (SimultaneousChartRing k) := (simultaneousChartEquiv k).toMulEquiv.isDomain _
  apply regular_mod_span_of_retraction _ (flagScale_ne_zero k) (scaleZero k)
    (scaleZero_scale k) (scaleZero_sub_mem k)
  intro x hx
  simp only [flagResidualSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp only [map_add, scaleZero_direction]

end DKInequality.ProjectiveFourfold
