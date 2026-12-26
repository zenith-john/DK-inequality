module

public import DKInequality.ThreefoldCanonicalFrame
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Transporting three-coordinate differential frames through étale base change. -/

@[expose] public section

open Polynomial KaehlerDifferential TauCeti TensorProduct
open scoped TensorProduct

namespace DKInequality

universe u

noncomputable section

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]

/-- Over any étale algebra over a polynomial curve over a polynomial plane,
the two plane coordinates and the curve coordinate give an absolute
differential frame. The statement specifies which curve coordinate survives. -/
theorem exists_planeProduct_differentialFrame {T : Type u} [CommRing T] [Algebra k T]
    [Algebra (MvPolynomial (Fin 1) B) T] [IsScalarTower k (MvPolynomial (Fin 1) B) T]
    [Algebra.FormallyEtale (MvPolynomial (Fin 1) B) T]
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] B) :
    ∃ basis : Module.Basis (Fin 1 ⊕ Fin 2) T Ω[T⁄k],
      basis (.inl 0) = D k T (algebraMap (MvPolynomial (Fin 1) B) T (MvPolynomial.X 0)) ∧
      ∀ i, basis (.inr i) = D k T (algebraMap (MvPolynomial (Fin 1) B) T
        (MvPolynomial.C (e (MvPolynomial.X i)))) := by
  let P := MvPolynomial (Fin 1) B
  let E : MvPolynomial (Fin 1 ⊕ Fin 2) k ≃ₐ[k] P :=
    (MvPolynomial.sumAlgEquiv k (Fin 1) (Fin 2)).trans (MvPolynomial.mapAlgEquiv (Fin 1) e)
  have eL : E (MvPolynomial.X (.inl 0)) = MvPolynomial.X 0 := by
    rw [show E _ = _ from AlgEquiv.trans_apply _ _ _, MvPolynomial.sumAlgEquiv_X_inl]
    change MvPolynomial.map e.toRingHom (MvPolynomial.X 0) = _
    exact MvPolynomial.map_X _ _
  have eR (i : Fin 2) : E (MvPolynomial.X (.inr i)) = MvPolynomial.C (e (MvPolynomial.X i)) := by
    rw [show E _ = _ from AlgEquiv.trans_apply _ _ _, MvPolynomial.sumAlgEquiv_X_inr]
    change MvPolynomial.map e.toRingHom (MvPolynomial.C (MvPolynomial.X i)) = _
    exact MvPolynomial.map_C _ _
  obtain ⟨basis, hb⟩ := exists_basis_D_polynomialCoordinates (k := k) (A := P) E
  refine ⟨kaehlerBasisOfFormallyEtale k P T basis, ?_, ?_⟩
  · rw [kaehlerBasisOfFormallyEtale_apply, hb, KaehlerDifferential.map_D, eL]
  · intro i
    rw [kaehlerBasisOfFormallyEtale_apply, hb, KaehlerDifferential.map_D, eR]

set_option backward.isDefEq.respectTransparency false in
/-- Transport a differential basis through an algebra isomorphism, retaining
the images of the functions whose differentials make up the basis. -/
theorem exists_basis_D_of_algEquiv {A T : Type u} [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
    {ι : Type*} (e : A ≃ₐ[k] T) (basis : Module.Basis ι A Ω[A⁄k]) (x : ι → A)
    (hx : ∀ i, basis i = D k A (x i)) :
    ∃ basis' : Module.Basis ι T Ω[T⁄k], ∀ i, basis' i = D k T (e (x i)) := by
  let _ : Algebra A T := e.toRingHom.toAlgebra
  have : IsScalarTower k A T := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Algebra.FormallyEtale A T := by
    let e' : A ≃ₐ[A] T := AlgEquiv.ofBijective (Algebra.ofId A T) e.bijective
    exact .of_equiv e'
  refine ⟨kaehlerBasisOfFormallyEtale k A T basis, fun i ↦ ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, hx, KaehlerDifferential.map_D]
  rfl
section TensorChart

variable {R C A : Type u} [CommRing R] [CommRing C] [CommRing A]
    [Algebra R C] [Algebra R A]
    [Algebra (MvPolynomial (Fin 1) R) A] [IsScalarTower R (MvPolynomial (Fin 1) R) A]

local instance polynomialCoefficientAlgebra :
    Algebra (MvPolynomial (Fin 1) R) (MvPolynomial (Fin 1) C) :=
  (MvPolynomial.map (algebraMap R C)).toAlgebra

/-- Polynomial extension and coefficient base change commute, over the
polynomial ring with the original coefficients. -/
def polynomialCoefficientTensorEquiv :
    MvPolynomial (Fin 1) R ⊗[R] C ≃ₐ[MvPolynomial (Fin 1) R] MvPolynomial (Fin 1) C where
  __ := ((Algebra.TensorProduct.comm R (MvPolynomial (Fin 1) R) C).toRingEquiv).trans
    (MvPolynomial.algebraTensorAlgEquiv R C).toRingEquiv
  commutes' p := by
    change MvPolynomial.algebraTensorAlgEquiv R C
      (Algebra.TensorProduct.comm R (MvPolynomial (Fin 1) R) C (p ⊗ₜ[R] (1 : C))) =
      MvPolynomial.map (algebraMap R C) p
    simp

/-- This étale presentation transport is on the genuine tensor-product affine
base change. It does not impose flatness beyond what is needed to relate the
tensor product to the particular blowup under consideration. -/
def polynomialFrame_baseChangeRingEquiv :
    (MvPolynomial (Fin 1) C) ⊗[MvPolynomial (Fin 1) R] A ≃+* C ⊗[R] A :=
  let P := MvPolynomial (Fin 1) R
  let e := polynomialCoefficientTensorEquiv (R := R) (C := C)
  (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : A ≃ₐ[P] A)).toRingEquiv.trans <|
    (Algebra.TensorProduct.comm P (P ⊗[R] C) A).toRingEquiv.trans <|
      (Algebra.TensorProduct.cancelBaseChange R P P A C).toRingEquiv.trans <|
        (Algebra.TensorProduct.comm R A C).toRingEquiv

theorem polynomialFrame_baseChangeRingEquiv_one_tmul (a : A) :
    polynomialFrame_baseChangeRingEquiv (R := R) (C := C) (A := A)
        (1 ⊗ₜ[MvPolynomial (Fin 1) R] a) = (1 : C) ⊗ₜ[R] a := by
  simp [polynomialFrame_baseChangeRingEquiv, Algebra.TensorProduct.one_def]

theorem polynomialFrame_baseChangeRingEquiv_C_tmul (c : C) (a : A) :
    polynomialFrame_baseChangeRingEquiv (R := R) (C := C) (A := A)
        (MvPolynomial.C c ⊗ₜ[MvPolynomial (Fin 1) R] a) = c ⊗ₜ[R] a := by
  have he : (polynomialCoefficientTensorEquiv (R := R) (C := C)).symm (MvPolynomial.C c) =
      (1 : MvPolynomial (Fin 1) R) ⊗ₜ[R] c := by
    apply (polynomialCoefficientTensorEquiv (R := R) (C := C)).injective
    rw [AlgEquiv.apply_symm_apply]
    change MvPolynomial.C c = MvPolynomial.algebraTensorAlgEquiv R C
      (Algebra.TensorProduct.comm R (MvPolynomial (Fin 1) R) C (1 ⊗ₜ[R] c))
    simp only [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul,
      map_one, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  simp [polynomialFrame_baseChangeRingEquiv, he]

theorem polynomialFrame_baseChangeRingEquiv_X_tmul_one (i : Fin 1) :
    polynomialFrame_baseChangeRingEquiv (R := R) (C := C) (A := A)
        (MvPolynomial.X i ⊗ₜ[MvPolynomial (Fin 1) R] (1 : A)) =
      (1 : C) ⊗ₜ[R] (algebraMap (MvPolynomial (Fin 1) R) A (MvPolynomial.X i)) := by
  have he : (polynomialCoefficientTensorEquiv (R := R) (C := C)).symm (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial (Fin 1) R) ⊗ₜ[R] (1 : C) := by
    apply (polynomialCoefficientTensorEquiv (R := R) (C := C)).injective
    rw [AlgEquiv.apply_symm_apply]
    change MvPolynomial.X i = MvPolynomial.algebraTensorAlgEquiv R C
      (Algebra.TensorProduct.comm R (MvPolynomial (Fin 1) R) C (MvPolynomial.X i ⊗ₜ[R] 1))
    simp [MvPolynomial.map_X]
  simp [polynomialFrame_baseChangeRingEquiv, he, Algebra.smul_def]

/-- The tensor presentation comparison respects the chart coefficient algebra. -/
def polynomialFrame_baseChangeAlgEquiv :
    (MvPolynomial (Fin 1) C) ⊗[MvPolynomial (Fin 1) R] A ≃ₐ[C] C ⊗[R] A where
  __ := polynomialFrame_baseChangeRingEquiv (R := R) (C := C) (A := A)
  commutes' c :=
    polynomialFrame_baseChangeRingEquiv_C_tmul (R := R) c (1 : A)
/-- If A is étale over a polynomial curve over R, base change to the polynomial
plane chart C preserves the transverse differential and replaces the other
two vectors with the chart-coordinate differentials. -/
theorem exists_planeProduct_baseChange_differentialFrame
    [Algebra k R] [Algebra k C] [IsScalarTower k R C]
    [Algebra.FormallyEtale (MvPolynomial (Fin 1) R) A]
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] C) :
    ∃ basis : Module.Basis (Fin 1 ⊕ Fin 2) (C ⊗[R] A) Ω[(C ⊗[R] A)⁄k],
      basis (.inl 0) = D k (C ⊗[R] A)
        (1 ⊗ₜ[R] algebraMap (MvPolynomial (Fin 1) R) A (MvPolynomial.X 0)) ∧
      ∀ i, basis (.inr i) = D k (C ⊗[R] A) (e (MvPolynomial.X i) ⊗ₜ[R] (1 : A)) := by
  let P := MvPolynomial (Fin 1) R
  let Q := MvPolynomial (Fin 1) C
  let T := Q ⊗[P] A
  let U := C ⊗[R] A
  let E : T ≃ₐ[k] U := (polynomialFrame_baseChangeAlgEquiv (R := R) (C := C) (A := A)).restrictScalars k
  obtain ⟨basis, hL, hR⟩ := exists_planeProduct_differentialFrame (T := T) e
  let x : Fin 1 ⊕ Fin 2 → T := Sum.elim
    (fun i ↦ MvPolynomial.X i ⊗ₜ[P] (1 : A))
    (fun i ↦ MvPolynomial.C (e (MvPolynomial.X i)) ⊗ₜ[P] (1 : A))
  have hx (i : Fin 1 ⊕ Fin 2) : basis i = D k T (x i) := by
    rcases i with i | i
    · fin_cases i
      exact hL
    · exact hR i
  obtain ⟨basis', hb⟩ := exists_basis_D_of_algEquiv E basis x hx
  refine ⟨basis', ?_, fun i ↦ ?_⟩
  · rw [hb]
    exact congrArg (D k U) (polynomialFrame_baseChangeRingEquiv_X_tmul_one (R := R) (C := C) (A := A) 0)
  · rw [hb]
    exact congrArg (D k U) (polynomialFrame_baseChangeRingEquiv_C_tmul (R := R)
      (e (MvPolynomial.X i)) (1 : A))
end TensorChart
end

end DKInequality