module

public import DKInequality.FourfoldVertexRowChart
public import DKInequality.FourfoldChartBlowup
import Mathlib.Tactic.FinCases

/-! The universal incidence charts are affine four-spaces. -/

open AlgebraicGeometry CategoryTheory MvPolynomial

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k]

abbrev UniversalRowRing := RowChartQuotient (universalMatrix k)

abbrev RowModel := MvPolynomial (Fin 4) k

@[expose] def rowModelEntry (i : Fin 2) (j : Fin 3) : RowModel k :=
  ![X 0, X 1] i * ![1, X 2, X 3] j

private def universalRowToModel : UniversalRowRing k →+* RowModel k :=
  Ideal.Quotient.lift _
    (eval₂Hom (matrixCoefficientMap (algebraMap k _) (rowModelEntry k)) ![X 2, X 3])
    (by
      have h : Ideal.span (Set.range (rowChartEquation (universalMatrix k))) ≤ RingHom.ker
          (eval₂Hom (matrixCoefficientMap (algebraMap k _) (rowModelEntry k)) ![X 2, X 3]) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨⟨i, j, l⟩, rfl⟩
        change eval₂Hom _ _ (rowChartEquation (universalMatrix k) (i, j, l)) = 0
        have he (t : Fin 3) :
            eval₂Hom (matrixCoefficientMap (algebraMap k _) (rowModelEntry k))
              ![X 2, X 3] (firstRowCoordinates t) = ![1, X 2, X 3] t := by
          fin_cases t <;> simp [firstRowCoordinates]
        rw [rowChartEquation, map_sub, map_mul, map_mul, he, he, eval₂Hom_C, eval₂Hom_C,
          matrixCoefficientMap_entry, matrixCoefficientMap_entry]
        dsimp only [rowModelEntry]
        ring
      exact fun _ hp ↦ h hp)

private def rowModelToUniversal : RowModel k →+* UniversalRowRing k :=
  eval₂Hom (algebraMap k _)
    ![algebraMap _ _ (X (0, 0) : UniversalMatrixRing k),
      algebraMap _ _ (X (1, 0) : UniversalMatrixRing k),
      Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)]

private theorem universalRowToModel_mk (p : MvPolynomial (Fin 2) (UniversalMatrixRing k)) :
    universalRowToModel k (Ideal.Quotient.mk _ p) =
      eval₂Hom (matrixCoefficientMap (algebraMap k _) (rowModelEntry k)) ![X 2, X 3] p :=
  Ideal.Quotient.lift_mk _ _ _

private theorem rowModelEntry_relation (i : Fin 2) (j : Fin 3) :
    algebraMap _ (UniversalRowRing k) (X (i, j) : UniversalMatrixRing k) =
      algebraMap _ (UniversalRowRing k) (X (i, 0) : UniversalMatrixRing k) *
        Ideal.Quotient.mk _ (firstRowCoordinates j) := by
  have h := (Ideal.Quotient.eq_zero_iff_mem
    (I := Ideal.span (Set.range (rowChartEquation (universalMatrix k))))).mpr
      (Ideal.subset_span (Set.mem_range_self (i, j, 0)))
  rw [rowChartEquation, map_sub, map_mul, map_mul, sub_eq_zero] at h
  change _ * Ideal.Quotient.mk _ (1 : MvPolynomial (Fin 2) (UniversalMatrixRing k)) = _ at h
  rw [map_one, mul_one] at h
  exact h

set_option maxHeartbeats 600000 in
/-- On the universal row chart, the first column and the two affine
coordinate ratios are algebraically independent coordinates. -/
def universalRowChartEquiv : UniversalRowRing k ≃+* MvPolynomial (Fin 4) k :=
  RingEquiv.ofRingHom (universalRowToModel k) (rowModelToUniversal k)
    (by
      apply ringHom_ext
      · intro r
        change universalRowToModel k (rowModelToUniversal k (C r)) = C r
        rw [rowModelToUniversal, eval₂Hom_C]
        change universalRowToModel k (Ideal.Quotient.mk _ (C (C r))) = _
        rw [universalRowToModel_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_C]
        rfl
      · intro i
        change universalRowToModel k (rowModelToUniversal k (X i)) = X i
        rw [rowModelToUniversal, eval₂Hom_X']
        fin_cases i <;> change universalRowToModel k (Ideal.Quotient.mk _ _) = _
        all_goals simp [universalRowToModel_mk, matrixCoefficientMap, rowModelEntry])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply ringHom_ext
      · have hC :
            ((rowModelToUniversal k).comp (universalRowToModel k)).comp
              ((Ideal.Quotient.mk _).comp C) = (Ideal.Quotient.mk _).comp C := by
          apply ringHom_ext
          · intro r
            change rowModelToUniversal k (universalRowToModel k (Ideal.Quotient.mk _ (C (C r)))) =
              Ideal.Quotient.mk _ (C (C r))
            rw [universalRowToModel_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_C]
            exact eval₂Hom_C _ _ _
          · rintro ⟨i, j⟩
            change rowModelToUniversal k (universalRowToModel k (Ideal.Quotient.mk _ (C (X (i, j))))) =
              algebraMap _ (UniversalRowRing k) (X (i, j) : UniversalMatrixRing k)
            rw [universalRowToModel_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_X',
              rowModelEntry_relation k i j, rowModelEntry, map_mul]
            congr 1
            · fin_cases i <;> simp [rowModelToUniversal]
            · fin_cases j <;> simp [rowModelToUniversal, firstRowCoordinates]
        exact RingHom.congr_fun hC
      · intro i
        change rowModelToUniversal k (universalRowToModel k (Ideal.Quotient.mk _ (X i))) =
          Ideal.Quotient.mk _ (X i)
        rw [universalRowToModel_mk, eval₂Hom_X']
        fin_cases i <;> simp [rowModelToUniversal])

/-- The universal row chart equivalence respects the ground field. -/
theorem universalRowChartEquiv_scalar (t : k) :
    universalRowChartEquiv k (algebraMap k (UniversalRowRing k) t) =
      algebraMap k (MvPolynomial (Fin 4) k) t := by
  change universalRowToModel k (Ideal.Quotient.mk _ (C (C t))) = _
  rw [universalRowToModel_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_C]

/-- The matrix entries in the four free coordinates of the row chart. -/
theorem universalRowChartEquiv_entry (i : Fin 2) (j : Fin 3) :
    universalRowChartEquiv k (algebraMap _ (UniversalRowRing k) (universalMatrix k i j)) =
      rowModelEntry k i j := by
  change universalRowToModel k (Ideal.Quotient.mk _ (C (universalMatrix k i j))) = _
  rw [universalRowToModel_mk, eval₂Hom_C, matrixCoefficientMap_entry]

theorem universalRowChartEquiv_matrix :
    (universalRowChartEquiv k).toRingHom.comp
      (algebraMap (UniversalMatrixRing k) (UniversalRowRing k)) =
      matrixCoefficientMap (algebraMap k _) (rowModelEntry k) := by
  apply ringHom_ext
  · intro t
    rw [matrixCoefficientMap_C]
    exact universalRowChartEquiv_scalar k t
  · rintro ⟨i, j⟩
    exact (universalRowChartEquiv_entry k i j).trans
      (matrixCoefficientMap_entry (algebraMap k _) (rowModelEntry k) i j).symm

/-- The first matrix coordinate on the universal row chart is nonzero. -/
theorem universalRowChart_entry_ne_zero :
    algebraMap _ (UniversalRowRing k) (universalMatrix k 0 0) ≠ 0 := by
  intro h
  have he := congrArg (universalRowChartEquiv k) h
  rw [map_zero] at he
  change universalRowToModel k (Ideal.Quotient.mk _ (C (universalMatrix k 0 0))) = 0 at he
  rw [universalRowToModel_mk, eval₂Hom_C, matrixCoefficientMap_entry] at he
  apply MvPolynomial.X_ne_zero (R := k) (0 : Fin 4)
  change (X 0 : RowModel k) * 1 = 0 at he
  rwa [mul_one] at he

/-- The universal image chart over the ground field is smooth of dimension four. -/
theorem universalImageChart_smooth :
    SmoothOfRelativeDimension 4
      (Spec.map (CommRingCat.ofHom (algebraMap (UniversalMatrixRing k) (UniversalImageRing k))) ≫
        Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact DKInequality.LocalFourfold.smoothSpec_of_polynomialEquiv k
    (AlgEquiv.ofRingEquiv (universalImageChartEquivLocal_scalar k))

/-- The universal row chart over the ground field is smooth of dimension four. -/
theorem universalRowChart_smooth :
    SmoothOfRelativeDimension 4
      (Spec.map (CommRingCat.ofHom (algebraMap (UniversalMatrixRing k) (UniversalRowRing k))) ≫
        Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact DKInequality.LocalFourfold.smoothSpec_of_polynomialEquiv k
    (AlgEquiv.ofRingEquiv (universalRowChartEquiv_scalar k))

end DKInequality.ProjectiveFourfold
