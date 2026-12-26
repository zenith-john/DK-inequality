module

public import DKInequality.FourfoldUniversalRow
import Mathlib.Tactic.FinCases

/-! The universal chart recording both lines is an affine four-space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k]

abbrev SimultaneousChartRing := ImageChartQuotient (rowModelEntry k)

private def simultaneousCoordinates : RowModel k →+* RowModel k :=
  eval₂Hom (algebraMap k _) ![X 0, X 0 * X 1, X 2, X 3]

private def simultaneousChartToModel : SimultaneousChartRing k →+* RowModel k :=
  Ideal.Quotient.lift _ (eval₂Hom (simultaneousCoordinates k) (fun _ ↦ X 1))
    (by
      have h : Ideal.span (Set.range (imageChartEquation (rowModelEntry k))) ≤
          RingHom.ker (eval₂Hom (simultaneousCoordinates k) fun _ ↦ X 1) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change eval₂Hom _ _ (imageChartEquation (rowModelEntry k) j) = 0
        rw [imageChartEquation, map_sub, map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X']
        simp only [rowModelEntry, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
        simp only [simultaneousCoordinates, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      exact fun _ hp ↦ h hp)

private def modelToSimultaneousChart : RowModel k →+* SimultaneousChartRing k :=
  eval₂Hom (algebraMap k _)
    ![algebraMap _ _ (X 0 : RowModel k), Ideal.Quotient.mk _ (X ()),
      algebraMap _ _ (X 2 : RowModel k), algebraMap _ _ (X 3 : RowModel k)]

private theorem simultaneousChartToModel_mk (p : MvPolynomial Unit (RowModel k)) :
    simultaneousChartToModel k (Ideal.Quotient.mk _ p) =
      eval₂Hom (simultaneousCoordinates k) (fun _ ↦ X 1) p :=
  Ideal.Quotient.lift_mk _ _ _

theorem simultaneousChart_relation :
    algebraMap _ (SimultaneousChartRing k) (X 1 : RowModel k) =
      algebraMap _ (SimultaneousChartRing k) (X 0 : RowModel k) * Ideal.Quotient.mk _ (X ()) := by
  have h := (Ideal.Quotient.eq_zero_iff_mem
    (I := Ideal.span (Set.range (imageChartEquation (rowModelEntry k))))).mpr
      (Ideal.subset_span (Set.mem_range_self 0))
  rw [imageChartEquation, map_sub, map_mul, sub_eq_zero] at h
  simp only [rowModelEntry, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
  exact h

set_option maxHeartbeats 500000 in
/-- The first matrix coordinate, the image ratio and the two row ratios
are free coordinates, with all other matrix entries determined. -/
def simultaneousChartEquiv : SimultaneousChartRing k ≃+* RowModel k :=
  RingEquiv.ofRingHom (simultaneousChartToModel k) (modelToSimultaneousChart k)
    (by
      apply ringHom_ext
      · intro t
        change simultaneousChartToModel k (modelToSimultaneousChart k (C t)) = C t
        rw [modelToSimultaneousChart, eval₂Hom_C]
        change simultaneousChartToModel k (Ideal.Quotient.mk _ (C (C t))) = _
        rw [simultaneousChartToModel_mk, eval₂Hom_C, simultaneousCoordinates, eval₂Hom_C]
        rfl
      · intro i
        change simultaneousChartToModel k (modelToSimultaneousChart k (X i)) = X i
        rw [modelToSimultaneousChart, eval₂Hom_X']
        fin_cases i <;> change simultaneousChartToModel k (Ideal.Quotient.mk _ _) = _
        all_goals simp [simultaneousChartToModel_mk, simultaneousCoordinates])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply ringHom_ext
      · have hC :
            ((modelToSimultaneousChart k).comp (simultaneousChartToModel k)).comp
              ((Ideal.Quotient.mk _).comp C) = (Ideal.Quotient.mk _).comp C := by
          apply ringHom_ext
          · intro t
            change modelToSimultaneousChart k
              (simultaneousChartToModel k (Ideal.Quotient.mk _ (C (C t)))) =
              Ideal.Quotient.mk _ (C (C t))
            rw [simultaneousChartToModel_mk, eval₂Hom_C, simultaneousCoordinates, eval₂Hom_C]
            exact eval₂Hom_C _ _ _
          · intro i
            change modelToSimultaneousChart k
              (simultaneousChartToModel k (Ideal.Quotient.mk _ (C (X i)))) =
              algebraMap _ (SimultaneousChartRing k) (X i : RowModel k)
            rw [simultaneousChartToModel_mk, eval₂Hom_C, simultaneousCoordinates, eval₂Hom_X']
            fin_cases i
            · exact eval₂Hom_X' _ _ 0
            · change modelToSimultaneousChart k (X 0 * X 1) =
                algebraMap _ (SimultaneousChartRing k) (X 1 : RowModel k)
              rw [simultaneousChart_relation, map_mul, modelToSimultaneousChart,
                eval₂Hom_X', eval₂Hom_X']
              rfl
            · exact eval₂Hom_X' _ _ 2
            · exact eval₂Hom_X' _ _ 3
        exact RingHom.congr_fun hC
      · intro i
        obtain rfl : i = () := Subsingleton.elim _ _
        change modelToSimultaneousChart k
          (simultaneousChartToModel k (Ideal.Quotient.mk _ (X ()))) = Ideal.Quotient.mk _ (X ())
        rw [simultaneousChartToModel_mk, eval₂Hom_X', modelToSimultaneousChart, eval₂Hom_X']
        rfl)

theorem simultaneousChartEquiv_scalar (t : k) :
    simultaneousChartEquiv k (algebraMap k (SimultaneousChartRing k) t) =
      algebraMap k (RowModel k) t := by
  change simultaneousChartToModel k (Ideal.Quotient.mk _ (C (C t))) = _
  rw [simultaneousChartToModel_mk, eval₂Hom_C, simultaneousCoordinates, eval₂Hom_C]

theorem simultaneousChartEquiv_symm_X (i : Fin 4) :
    (simultaneousChartEquiv k).symm (X i) =
      ![algebraMap _ _ (X 0 : RowModel k), Ideal.Quotient.mk _ (X ()),
        algebraMap _ _ (X 2 : RowModel k), algebraMap _ _ (X 3 : RowModel k)] i := by
  change modelToSimultaneousChart k (X i) = _
  rw [modelToSimultaneousChart, eval₂Hom_X']

theorem simultaneousChart_entry_ne_zero :
    algebraMap _ (SimultaneousChartRing k) (rowModelEntry k 0 0) ≠ 0 := by
  intro h
  have he := congrArg (simultaneousChartEquiv k) h
  rw [map_zero] at he
  change simultaneousChartToModel k (Ideal.Quotient.mk _ (C (rowModelEntry k 0 0))) = 0 at he
  rw [simultaneousChartToModel_mk, eval₂Hom_C] at he
  apply MvPolynomial.X_ne_zero (R := k) (0 : Fin 4)
  simp only [rowModelEntry, Matrix.cons_val_zero, mul_one, simultaneousCoordinates,
    eval₂Hom_X'] at he
  exact he

theorem simultaneousChart_smooth :
    SmoothOfRelativeDimension 4
      (Spec.map (CommRingCat.ofHom (algebraMap (RowModel k) (SimultaneousChartRing k))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (RowModel k)))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact DKInequality.LocalFourfold.smoothSpec_of_polynomialEquiv k
    (AlgEquiv.ofRingEquiv (simultaneousChartEquiv_scalar k))

end DKInequality.ProjectiveFourfold
