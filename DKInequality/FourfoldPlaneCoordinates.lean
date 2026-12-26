module

public import DKInequality.ThreefoldCanonicalBaseChange
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Transporting several transverse coordinates through étale base change. -/

@[expose] public section

open Polynomial KaehlerDifferential TauCeti TensorProduct
open scoped TensorProduct

namespace DKInequality.ProjectiveFourfold.PlaneCoordinates

universe u

noncomputable section

variable {n : ℕ} {k B : Type u} [Field k] [CommRing B] [Algebra k B]

/-- A polynomial plane and an étale family of transverse coordinates
give a frame for the absolute differential module. -/
theorem exists_planeProduct_differentialFrame {T : Type u} [CommRing T] [Algebra k T]
    [Algebra (MvPolynomial (Fin n) B) T] [IsScalarTower k (MvPolynomial (Fin n) B) T]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) B) T]
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] B) :
    ∃ basis : Module.Basis (Fin n ⊕ Fin 2) T Ω[T⁄k],
      (∀ i, basis (.inl i) = D k T (algebraMap (MvPolynomial (Fin n) B) T (MvPolynomial.X i))) ∧
      ∀ i, basis (.inr i) = D k T (algebraMap (MvPolynomial (Fin n) B) T
        (MvPolynomial.C (e (MvPolynomial.X i)))) := by
  let P := MvPolynomial (Fin n) B
  let E : MvPolynomial (Fin n ⊕ Fin 2) k ≃ₐ[k] P :=
    (MvPolynomial.sumAlgEquiv k (Fin n) (Fin 2)).trans (MvPolynomial.mapAlgEquiv (Fin n) e)
  have eL (i : Fin n) : E (MvPolynomial.X (.inl i)) = MvPolynomial.X i := by
    rw [show E _ = _ from AlgEquiv.trans_apply _ _ _, MvPolynomial.sumAlgEquiv_X_inl]
    change MvPolynomial.map e.toRingHom (MvPolynomial.X i) = _
    exact MvPolynomial.map_X _ _
  have eR (i : Fin 2) : E (MvPolynomial.X (.inr i)) = MvPolynomial.C (e (MvPolynomial.X i)) := by
    rw [show E _ = _ from AlgEquiv.trans_apply _ _ _, MvPolynomial.sumAlgEquiv_X_inr]
    change MvPolynomial.map e.toRingHom (MvPolynomial.C (MvPolynomial.X i)) = _
    exact MvPolynomial.map_C _ _
  obtain ⟨basis, hb⟩ := exists_basis_D_polynomialCoordinates (k := k) (A := P) E
  refine ⟨kaehlerBasisOfFormallyEtale k P T basis, ?_, ?_⟩
  · intro i
    rw [kaehlerBasisOfFormallyEtale_apply, hb, KaehlerDifferential.map_D, eL]
  · intro i
    rw [kaehlerBasisOfFormallyEtale_apply, hb, KaehlerDifferential.map_D, eR]

section TensorChart

variable {R C A : Type u} [CommRing R] [CommRing C] [CommRing A]
    [Algebra R C] [Algebra R A]
    [Algebra (MvPolynomial (Fin n) R) A] [IsScalarTower R (MvPolynomial (Fin n) R) A]

local instance polynomialCoefficientAlgebra :
    Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) C) :=
  (MvPolynomial.map (algebraMap R C)).toAlgebra

/-- Polynomial extension and coefficient base change commute, over the
polynomial ring with the original coefficients. -/
def polynomialCoefficientTensorEquiv :
    MvPolynomial (Fin n) R ⊗[R] C ≃ₐ[MvPolynomial (Fin n) R] MvPolynomial (Fin n) C where
  __ := ((Algebra.TensorProduct.comm R (MvPolynomial (Fin n) R) C).toRingEquiv).trans
    (MvPolynomial.algebraTensorAlgEquiv R C).toRingEquiv
  commutes' p := by
    change MvPolynomial.algebraTensorAlgEquiv R C
      (Algebra.TensorProduct.comm R (MvPolynomial (Fin n) R) C (p ⊗ₜ[R] (1 : C))) =
      MvPolynomial.map (algebraMap R C) p
    simp

/-- This étale presentation transport is on the genuine tensor-product affine
base change. It does not impose flatness beyond what is needed to relate the
tensor product to the particular blowup under consideration. -/
def polynomialFrame_baseChangeRingEquiv :
    (MvPolynomial (Fin n) C) ⊗[MvPolynomial (Fin n) R] A ≃+* C ⊗[R] A :=
  let P := MvPolynomial (Fin n) R
  let e := polynomialCoefficientTensorEquiv (n := n) (R := R) (C := C)
  (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : A ≃ₐ[P] A)).toRingEquiv.trans <|
    (Algebra.TensorProduct.comm P (P ⊗[R] C) A).toRingEquiv.trans <|
      (Algebra.TensorProduct.cancelBaseChange R P P A C).toRingEquiv.trans <|
        (Algebra.TensorProduct.comm R A C).toRingEquiv

theorem polynomialFrame_baseChangeRingEquiv_one_tmul (a : A) :
    polynomialFrame_baseChangeRingEquiv (n := n) (R := R) (C := C) (A := A)
        (1 ⊗ₜ[MvPolynomial (Fin n) R] a) = (1 : C) ⊗ₜ[R] a := by
  simp [polynomialFrame_baseChangeRingEquiv, Algebra.TensorProduct.one_def]

theorem polynomialFrame_baseChangeRingEquiv_C_tmul (c : C) (a : A) :
    polynomialFrame_baseChangeRingEquiv (n := n) (R := R) (C := C) (A := A)
        (MvPolynomial.C c ⊗ₜ[MvPolynomial (Fin n) R] a) = c ⊗ₜ[R] a := by
  have he : (polynomialCoefficientTensorEquiv (n := n) (R := R) (C := C)).symm (MvPolynomial.C c) =
      (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] c := by
    apply (polynomialCoefficientTensorEquiv (n := n) (R := R) (C := C)).injective
    rw [AlgEquiv.apply_symm_apply]
    change MvPolynomial.C c = MvPolynomial.algebraTensorAlgEquiv R C
      (Algebra.TensorProduct.comm R (MvPolynomial (Fin n) R) C (1 ⊗ₜ[R] c))
    simp only [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul,
      map_one, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  simp [polynomialFrame_baseChangeRingEquiv, he]

theorem polynomialFrame_baseChangeRingEquiv_X_tmul_one (i : Fin n) :
    polynomialFrame_baseChangeRingEquiv (n := n) (R := R) (C := C) (A := A)
        (MvPolynomial.X i ⊗ₜ[MvPolynomial (Fin n) R] (1 : A)) =
      (1 : C) ⊗ₜ[R] (algebraMap (MvPolynomial (Fin n) R) A (MvPolynomial.X i)) := by
  have he : (polynomialCoefficientTensorEquiv (n := n) (R := R) (C := C)).symm (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial (Fin n) R) ⊗ₜ[R] (1 : C) := by
    apply (polynomialCoefficientTensorEquiv (n := n) (R := R) (C := C)).injective
    rw [AlgEquiv.apply_symm_apply]
    change MvPolynomial.X i = MvPolynomial.algebraTensorAlgEquiv R C
      (Algebra.TensorProduct.comm R (MvPolynomial (Fin n) R) C (MvPolynomial.X i ⊗ₜ[R] 1))
    simp [MvPolynomial.map_X]
  simp [polynomialFrame_baseChangeRingEquiv, he, Algebra.smul_def]

/-- The tensor presentation comparison respects the chart coefficient algebra. -/
def polynomialFrame_baseChangeAlgEquiv :
    (MvPolynomial (Fin n) C) ⊗[MvPolynomial (Fin n) R] A ≃ₐ[C] C ⊗[R] A where
  __ := polynomialFrame_baseChangeRingEquiv (n := n) (R := R) (C := C) (A := A)
  commutes' c :=
    polynomialFrame_baseChangeRingEquiv_C_tmul (n := n) (R := R) c (1 : A)
/-- After the flat chart base change, the transverse coordinates remain
unchanged and the two remaining coordinates come from the new plane chart. -/
theorem exists_planeProduct_baseChange_differentialFrame
    [Algebra k R] [Algebra k C] [IsScalarTower k R C]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) R) A]
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] C) :
    ∃ basis : Module.Basis (Fin n ⊕ Fin 2) (C ⊗[R] A) Ω[(C ⊗[R] A)⁄k],
      (∀ i, basis (.inl i) = D k (C ⊗[R] A)
        (1 ⊗ₜ[R] algebraMap (MvPolynomial (Fin n) R) A (MvPolynomial.X i))) ∧
      ∀ i, basis (.inr i) = D k (C ⊗[R] A) (e (MvPolynomial.X i) ⊗ₜ[R] (1 : A)) := by
  let P := MvPolynomial (Fin n) R
  let Q := MvPolynomial (Fin n) C
  let T := Q ⊗[P] A
  let U := C ⊗[R] A
  let E : T ≃ₐ[k] U := (polynomialFrame_baseChangeAlgEquiv (n := n) (R := R) (C := C) (A := A)).restrictScalars k
  obtain ⟨basis, hL, hR⟩ := exists_planeProduct_differentialFrame (n := n) (T := T) e
  let x : Fin n ⊕ Fin 2 → T := Sum.elim
    (fun i ↦ MvPolynomial.X i ⊗ₜ[P] (1 : A))
    (fun i ↦ MvPolynomial.C (e (MvPolynomial.X i)) ⊗ₜ[P] (1 : A))
  have hx (i : Fin n ⊕ Fin 2) : basis i = D k T (x i) := by
    rcases i with i | i
    · exact hL i
    · exact hR i
  obtain ⟨basis', hb⟩ := exists_basis_D_of_algEquiv E basis x hx
  refine ⟨basis', fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hb]
    exact congrArg (D k U) (polynomialFrame_baseChangeRingEquiv_X_tmul_one (R := R) (C := C) (A := A) i)
  · rw [hb]
    exact congrArg (D k U) (polynomialFrame_baseChangeRingEquiv_C_tmul (n := n) (R := R)
      (e (MvPolynomial.X i)) (1 : A))
end TensorChart
end

end DKInequality.ProjectiveFourfold.PlaneCoordinates
