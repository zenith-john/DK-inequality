module

public import DKInequality.ThreefoldBlowupDifferentialFrame
public import DKInequality.FourfoldPlaneCoordinates

/-! Differential frames on affine charts of the smooth pullback of a plane blowup. -/

@[expose] public section

open Polynomial KaehlerDifferential TauCeti TauCeti.Localization TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace DKInequality.ProjectiveFourfold.PlaneCoordinates

universe u

noncomputable section

variable {n : ℕ} {k R A : Type u} [Field k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra R A] [Algebra k A] [IsScalarTower k R A] [Module.Flat R A]
  [Algebra (MvPolynomial (Fin n) R) A] [IsScalarTower R (MvPolynomial (Fin n) R) A]
  [Algebra.FormallyEtale (MvPolynomial (Fin n) R) A]

set_option maxHeartbeats 600000 in
/-- The basis of the differential module on a polynomial plane chart lifts to
the actual base-changed blowup chart, preserving every transverse coordinate. -/
theorem exists_affineBlowupBaseChange_differentialFrame (I : Ideal R)
    {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    let C := I.affineBlowup b (Localization.Away b)
    letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
    let I' := I.map (algebraMap R A)
    let a' := algebraMap R A a
    let b' := algebraMap R A b
    let B := I'.affineBlowup b' (Localization.Away b')
    letI : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    ∀ (e : MvPolynomial (Fin 2) k ≃ₐ[k] C),
      e (MvPolynomial.X 0) = algebraMap R C b →
      e (MvPolynomial.X 1) = (⟨divBy a b, I.divBy_mem_affineBlowup ha⟩ : C) →
      ∃ basis : Module.Basis (Fin n ⊕ Fin 2) B Ω[B⁄k],
        (∀ i, basis (.inl i) = D k B
          (algebraMap A B (algebraMap (MvPolynomial (Fin n) R) A (MvPolynomial.X i)))) ∧
        basis (.inr 0) = D k B (algebraMap A B b') ∧
        basis (.inr 1) = D k B
          (⟨divBy a' b', I'.divBy_mem_affineBlowup (Ideal.mem_map_of_mem _ ha)⟩ : B) := by
  dsimp only
  let C := I.affineBlowup b (Localization.Away b)
  let _ : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let I' := I.map (algebraMap R A)
  let a' := algebraMap R A a
  let b' := algebraMap R A b
  let B := I'.affineBlowup b' (Localization.Away b')
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro e h0 h1
  let E := ((Algebra.TensorProduct.comm R C A).restrictScalars k).trans
    ((affineBlowupFlatBaseChangeEquiv (A := A) I hb).restrictScalars k)
  obtain ⟨basis, hL, hR⟩ := exists_planeProduct_baseChange_differentialFrame (n := n) (R := R) (C := C) (A := A) e
  let x : Fin n ⊕ Fin 2 → C ⊗[R] A := Sum.elim
    (fun i ↦ 1 ⊗ₜ[R] algebraMap (MvPolynomial (Fin n) R) A (MvPolynomial.X i))
    (fun i ↦ e (MvPolynomial.X i) ⊗ₜ[R] (1 : A))
  have hx (i : Fin n ⊕ Fin 2) : basis i = D k (C ⊗[R] A) (x i) := by
    rcases i with i | i
    · exact hL i
    · exact hR i
  obtain ⟨basis', h'⟩ := exists_basis_D_of_algEquiv E basis x hx
  refine ⟨basis', ?_, ?_, ?_⟩
  · intro i
    rw [h']
    apply congrArg (D k B)
    exact (affineBlowupFlatBaseChangeEquiv (A := A) I hb).commutes
      (algebraMap (MvPolynomial (Fin n) R) A (MvPolynomial.X i))
  · rw [h']
    apply congrArg (D k B)
    change affineBlowupFlatBaseChangeEquiv (A := A) I hb
      (1 ⊗ₜ[R] e (MvPolynomial.X 0)) = _
    have h := (Algebra.TensorProduct.includeRight : C →ₐ[R] A ⊗[R] C).commutes b
    change (1 : A) ⊗ₜ[R] algebraMap R C b = algebraMap A (A ⊗[R] C) b' at h
    rw [h0, h]
    exact (affineBlowupFlatBaseChangeEquiv (A := A) I hb).commutes b'
  · rw [h']
    apply congrArg (D k B)
    change affineBlowupFlatBaseChangeEquiv (A := A) I hb
      (1 ⊗ₜ[R] e (MvPolynomial.X 1)) = _
    rw [h1]
    exact affineBlowupFlatBaseChangeEquiv_divBy (A := A) I ha hb

section Plane

variable (k : Type u) [Field k]

/-- Common transverse coordinates and the differential frames on the base
of a plane blowup and on both genuine affine blowup charts. -/
def SmoothPlaneBlowupDifferentialFrames (n : ℕ) (A : Type u) [CommRing A]
    [Algebra k A] [Algebra k[X][X] A] : Prop :=
    let R := k[X][X]
    let t : k[X] := X
    let I := elementaryCenter t
    let a : R := X
    let b := C t
    let a' := algebraMap R A a
    let b' := algebraMap R A b
    let J := I.map (algebraMap R A)
    let Xa := J.affineBlowup a' (Localization.Away a')
    let Xb := J.affineBlowup b' (Localization.Away b')
    letI : Algebra k Xa := ((algebraMap A Xa).comp (algebraMap k A)).toAlgebra
    letI : Algebra k Xb := ((algebraMap A Xb).comp (algebraMap k A)).toAlgebra
    ∃ z : Fin n → A,
      (∃ frame : Module.Basis (Fin n ⊕ Fin 2) A Ω[A⁄k],
        (∀ i, frame (.inl i) = D k A (z i)) ∧ frame (.inr 0) = D k A a' ∧ frame (.inr 1) = D k A b') ∧
      (∃ frame : Module.Basis (Fin n ⊕ Fin 2) Xa Ω[Xa⁄k],
        (∀ i, frame (.inl i) = D k Xa (algebraMap A Xa (z i))) ∧
        frame (.inr 0) = D k Xa (algebraMap A Xa a') ∧
        frame (.inr 1) = D k Xa ⟨divBy b' a', J.divBy_mem_affineBlowup
          (Ideal.mem_map_of_mem _ (mem_elementaryCenter_C t))⟩) ∧
      (∃ frame : Module.Basis (Fin n ⊕ Fin 2) Xb Ω[Xb⁄k],
        (∀ i, frame (.inl i) = D k Xb (algebraMap A Xb (z i))) ∧
        frame (.inr 0) = D k Xb (algebraMap A Xb b') ∧
        frame (.inr 1) = D k Xb ⟨divBy a' b', J.divBy_mem_affineBlowup
          (Ideal.mem_map_of_mem _ (mem_elementaryCenter_X t))⟩)

set_option maxHeartbeats 1000000 in
/-- The same transverse coordinates work on the source and on both blowup
charts of a standard-smooth family over the coordinate plane. -/
theorem exists_smoothPlaneBlowup_differentialFrames {A : Type u} [CommRing A]
    [Algebra k A] [Algebra k[X][X] A] [IsScalarTower k k[X][X] A]
    [Algebra.IsStandardSmoothOfRelativeDimension n k[X][X] A] :
    SmoothPlaneBlowupDifferentialFrames k n A := by
  dsimp only [SmoothPlaneBlowupDifferentialFrames]
  let R := k[X][X]
  let P := MvPolynomial (Fin n) R
  let I := elementaryCenter (X : k[X])
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n R A
  let _ : Algebra P A := g.toRingHom.toAlgebra
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : IsScalarTower k P A := IsScalarTower.to₁₃₄ k R P A
  have : Algebra.Etale P A := (RingHom.etale_algebraMap (R := P) (S := A)).mp hg
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := k[X][X]) (S := A) n
  have : Algebra.Smooth R A := inferInstanceAs (Algebra.Smooth k[X][X] A)
  let z (i : Fin n) := algebraMap P A (MvPolynomial.X i)
  refine ⟨z, ?_, ?_, ?_⟩
  · obtain ⟨frame, hf, he⟩ := exists_planeProduct_differentialFrame (n := n) (T := A) (planePolynomialEquiv k)
    refine ⟨frame, hf, ?_, ?_⟩
    · rw [he, planePolynomialEquiv_X_zero, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply R P A]
    · rw [he, planePolynomialEquiv_X_one, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply R P A]
  · obtain ⟨e, he₀, he₁⟩ := exists_planeBlowup_xChart_polynomialCoordinates k
    exact exists_affineBlowupBaseChange_differentialFrame (n := n) (k := k) (A := A) I
      (mem_elementaryCenter_C (X : k[X])) (mem_elementaryCenter_X (X : k[X])) e he₀ he₁
  · obtain ⟨e, he₀, he₁⟩ := exists_planeBlowup_tChart_polynomialCoordinates k
    exact exists_affineBlowupBaseChange_differentialFrame (n := n) (k := k) (A := A) I
      (mem_elementaryCenter_X (X : k[X])) (mem_elementaryCenter_C (X : k[X])) e he₀ he₁
end Plane
end
end DKInequality.ProjectiveFourfold.PlaneCoordinates
