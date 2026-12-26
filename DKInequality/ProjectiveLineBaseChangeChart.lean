module

public import DKInequality.SymmetricProjCoordinates
import all TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-! Affine coordinates for the coefficient projection of a projective line. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct

public section
noncomputable section

namespace DKInequality

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "G[" T "]" => TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)

set_option backward.isDefEq.respectTransparency false in
/-- The projective line's coefficient projection preserves the affine chart variable. -/
theorem projectiveLine_polynomialChartι_comp_baseChangeProjection (l : Fin 2) :
    projectiveLine.polynomialChartι S l ≫ projectiveLine.baseChangeProjection R S =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R S))) ≫
        projectiveLine.polynomialChartι R l := by
  rw [projectiveLine.baseChangeProjection, Proj.symmetricAlgebraMapIso_hom,
    Proj.symmetricAlgebraScalarTensorIso_hom, Proj.baseChangeProjection_def,
    ← Proj.map_comp, ← Proj.map_comp]
  apply projectiveLine_polynomialChartι_comp_map (algebraMap R S)
  · intro j
    simp only [GradedRingHom.comp_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
      _root_.SymmetricAlgebra.gradedMap_apply, projectiveLine.coord]
    change _root_.SymmetricAlgebra.map S (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
      (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom ((1 : S) ⊗ₜ[R]
        _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single j 1))) = _
    rw [TensorProduct.scalarTensorGradedAlgHom_apply, SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι,
      _root_.SymmetricAlgebra.map_apply_ι]
    rw [← TensorProduct.piScalarRight_symm_single (R := R) (S := S) (N := S) (ι := Fin 2) (1 : S) j]
    exact congrArg (_root_.SymmetricAlgebra.ι S (Fin 2 → S))
      ((TensorProduct.piScalarRight R S S (Fin 2)).apply_symm_apply (Pi.single j 1))
  · intro a
    simp only [GradedRingHom.comp_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
      _root_.SymmetricAlgebra.gradedMap_apply]
    change _root_.SymmetricAlgebra.map S (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
      (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom ((1 : S) ⊗ₜ[R]
        algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) a)) = _
    have h : (1 : S) ⊗ₜ[R] algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) a =
        algebraMap R S a ⊗ₜ[R] (1 : _root_.SymmetricAlgebra R (Fin 2 → R)) := by
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [h, TensorProduct.scalarTensorGradedAlgHom_apply, SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one,
      AlgHom.commutes]

end DKInequality
