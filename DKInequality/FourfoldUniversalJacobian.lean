module

public import DKInequality.FourfoldJacobian
public import DKInequality.FourfoldFlagScale

/-! The Jacobian ideals on the polynomial models of the two incidence charts. -/

open MvPolynomial KaehlerDifferential
open scoped Pointwise

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k]

set_option maxHeartbeats 700000

theorem flag_basis :
    ∃ d : Module.Basis (Fin 4) (SimultaneousChartRing k) Ω[SimultaneousChartRing k⁄k],
      ⇑d = D k _ ∘ ![flagScale k, flagSlope k, flagRatio k 1, flagRatio k 2] := by
  obtain ⟨d, hd⟩ := exists_basis_D_polynomialCoordinates
    (AlgEquiv.ofRingEquiv (simultaneousChartEquiv_scalar k)).symm
  refine ⟨d, funext fun i ↦ ?_⟩
  rw [hd]
  change D k _ ((simultaneousChartEquiv k).symm (X i)) = _
  rw [simultaneousChartEquiv_symm_X]
  fin_cases i <;> rfl

theorem universal_row_range :
    LinearMap.range (affineTopDifferentialMap (k := k) (R := RowModel k)
      (A := SimultaneousChartRing k) 4) =
      (Ideal.span {flagScale k} : Ideal (SimultaneousChartRing k)) •
        (⊤ : Submodule _ (⋀[SimultaneousChartRing k]^4 Ω[SimultaneousChartRing k⁄k])) := by
  obtain ⟨d, hd⟩ := flag_basis k
  obtain ⟨b, hb⟩ := exists_basis_D_polynomialCoordinates (AlgEquiv.refl : RowModel k ≃ₐ[k] RowModel k)
  refine row_chart_range (fun i ↦ X i) _ _ _ _ ?_ b (funext hb) d hd
  funext i
  fin_cases i
  · rfl
  · exact simultaneousChart_relation k
  · rfl
  · rfl

/-- The image chart is ordered by the first row entries and then the slope. -/
def flagImageMap : LocalFourfold.ImageChartRing k →ₐ[k] SimultaneousChartRing k :=
  aeval ![flagScale k, flagScale k * flagRatio k 1, flagScale k * flagRatio k 2, flagSlope k]

theorem flagImageMap_entry (j : Fin 3) :
    flagImageMap k (X j.castSucc) = simultaneousMatrixMap k (universalMatrix k 0 j) := by
  rw [simultaneousMatrixMap_entry, flagDirection, Matrix.cons_val_zero, one_mul,
    flagImageMap, aeval_X]
  fin_cases j <;> simp [flagRatio]

theorem universal_image_range :
    letI : Algebra (LocalFourfold.ImageChartRing k) (SimultaneousChartRing k) :=
      (flagImageMap k).toRingHom.toAlgebra
    letI :=
      IsScalarTower.of_algebraMap_eq (R := k) (S := LocalFourfold.ImageChartRing k) (A := SimultaneousChartRing k) fun a ↦ ((flagImageMap k).commutes a).symm
    LinearMap.range (affineTopDifferentialMap (k := k) (R := LocalFourfold.ImageChartRing k)
      (A := SimultaneousChartRing k) 4) =
      (Ideal.span {flagScale k} : Ideal (SimultaneousChartRing k)) ^ 2 •
        (⊤ : Submodule _ (⋀[SimultaneousChartRing k]^4 Ω[SimultaneousChartRing k⁄k])) := by
  letI : Algebra (MvPolynomial (Fin 4) k) (SimultaneousChartRing k) :=
    (flagImageMap k).toRingHom.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R := k) (S := MvPolynomial (Fin 4) k)
    (A := SimultaneousChartRing k) fun a ↦ ((flagImageMap k).commutes a).symm
  obtain ⟨d, hd⟩ := flag_basis k
  obtain ⟨b, hb⟩ := exists_basis_D_polynomialCoordinates (AlgEquiv.refl : RowModel k ≃ₐ[k] RowModel k)
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 2 3)
  refine image_chart_range (R := MvPolynomial (Fin 4) k) (A := SimultaneousChartRing k) (fun i ↦ X i) (flagScale k) (flagRatio k 1) (flagRatio k 2)
    (flagSlope k) ?_ b (funext hb) (d.reindex e) ?_
  · funext i
    change flagImageMap k (X i) = _
    rw [flagImageMap, aeval_X]
  · funext i
    rw [Module.Basis.reindex_apply, hd]
    fin_cases i <;> rfl

end DKInequality.ProjectiveFourfold
