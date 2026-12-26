module

public import TauCeti.RingTheory.Ideal.AffineBlowup
public import Mathlib.RingTheory.Flat.Basic

/-! Flat base change on the affine charts of a blowup. -/

@[expose] public section

open TensorProduct TauCeti TauCeti.Localization
open scoped TensorProduct

namespace DKInequality

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Regularity of a scalar is preserved by flat base change in a tensor
product, with the original algebra in the right tensor factor. -/
theorem isLeftRegular_one_tmul_of_flat [Module.Flat R A] {C : Type u} [CommRing C] [Algebra R C]
    {b : C} (hb : IsLeftRegular b) : IsLeftRegular (1 ⊗ₜ[R] b : A ⊗[R] C) := by
  let m := (Algebra.lmul R C) b
  have hm : Function.Injective (m.lTensor A) := Module.Flat.lTensor_preserves_injective_linearMap m hb
  have h : m.lTensor A = ((Algebra.lmul R (A ⊗[R] C)) (1 ⊗ₜ[R] b)) := by
    ext a c
    simp [m, Algebra.TensorProduct.tmul_mul_tmul]
  rw [h] at hm
  exact hm

/-- Flat base change of a standard affine blowup chart is the corresponding
chart of the base-changed ideal. The comparison preserves the structure
algebra of the base-changed scheme. -/
noncomputable def affineBlowupFlatBaseChangeEquiv [Module.Flat R A]
    (I : Ideal R) {b : R} (hb : b ∈ I) :
    let C := I.affineBlowup b (Localization.Away b)
    let I' := I.map (algebraMap R A)
    let b' := algebraMap R A b
    A ⊗[R] C ≃ₐ[A] I'.affineBlowup b' (Localization.Away b') := by
  let C := I.affineBlowup b (Localization.Away b)
  let I' := I.map (algebraMap R A)
  let b' := algebraMap R A b
  let D := I'.affineBlowup b' (Localization.Away b')
  let B := A ⊗[R] C
  have hb' : b' ∈ I' := Ideal.mem_map_of_mem _ hb
  let _ : Algebra R D := ((algebraMap A D).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRD : I.map (algebraMap R D) = Ideal.span {algebraMap A D b'} := by
    rw [IsScalarTower.algebraMap_eq R A D, ← Ideal.map_map]
    exact Ideal.map_algebraMap_affineBlowup (S := Localization.Away b') hb'
  have hD : IsLeftRegular (algebraMap A D b') :=
    (Ideal.isRegular_algebraMap_affineBlowup (I := I') (S := Localization.Away b')).left
  let f₀ : C →ₐ[R] D := I.affineBlowupLift b (Localization.Away b)
    (le_of_eq hRD) hD
  let f : B →ₐ[A] D := AlgHom.liftEquiv R A C D f₀
  let c : C →ₐ[R] B := Algebra.TensorProduct.includeRight
  have hcb : c (algebraMap R C b) = algebraMap A B b' := c.commutes b
  have hAB : I'.map (algebraMap A B) ≤ Ideal.span {algebraMap A B b'} := by
    have hmap : I'.map (algebraMap A B) = (I.map (algebraMap R C)).map c.toRingHom := by
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      ext z
      exact (c.commutes z).symm
    rw [hmap, Ideal.map_algebraMap_affineBlowup (S := Localization.Away b) hb,
      Ideal.map_span, Set.image_singleton]
    exact le_of_eq (congrArg (fun z ↦ Ideal.span {z}) hcb)
  have hB : IsLeftRegular (algebraMap A B b') := by
    rw [← hcb]
    exact isLeftRegular_one_tmul_of_flat
      (Ideal.isRegular_algebraMap_affineBlowup (I := I) (S := Localization.Away b)).left
  let g : D →ₐ[A] B := I'.affineBlowupLift b' (Localization.Away b') hAB hB
  have hfg : f.comp g = AlgHom.id A D :=
    Ideal.affineBlowup_algHom_ext hD
  have hgf : g.comp f = AlgHom.id A B := by
    apply (AlgHom.liftEquiv R A C B).symm.injective
    have hcomp : (g.restrictScalars R).comp f₀ = c :=
      Ideal.affineBlowup_algHom_ext (by rw [IsScalarTower.algebraMap_apply R A B]; exact hB)
    ext z
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, f,
      AlgHom.liftEquiv_tmul, one_smul]
    exact AlgHom.congr_fun hcomp z
  exact AlgEquiv.ofAlgHom f g hfg hgf

/-- The flat base-change comparison sends the fraction a/b on the original
chart to the corresponding fraction on the base-changed chart. -/
theorem affineBlowupFlatBaseChangeEquiv_divBy [Module.Flat R A]
    (I : Ideal R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    let C := I.affineBlowup b (Localization.Away b)
    let I' := I.map (algebraMap R A)
    let a' := algebraMap R A a
    let b' := algebraMap R A b
    let D := I'.affineBlowup b' (Localization.Away b')
    affineBlowupFlatBaseChangeEquiv (A := A) I hb
        (1 ⊗ₜ[R] (⟨divBy a b, I.divBy_mem_affineBlowup ha⟩ : C)) =
      (⟨divBy a' b', I'.divBy_mem_affineBlowup (Ideal.mem_map_of_mem _ ha)⟩ : D) := by
  let C := I.affineBlowup b (Localization.Away b)
  let I' := I.map (algebraMap R A)
  let a' := algebraMap R A a
  let b' := algebraMap R A b
  let D := I'.affineBlowup b' (Localization.Away b')
  let B := A ⊗[R] C
  let f := affineBlowupFlatBaseChangeEquiv (A := A) I hb
  let c : C →ₐ[R] B := Algebra.TensorProduct.includeRight
  let v : C := ⟨divBy a b, I.divBy_mem_affineBlowup ha⟩
  let w : D := ⟨divBy a' b', I'.divBy_mem_affineBlowup (Ideal.mem_map_of_mem _ ha)⟩
  have hc (z : R) : c (algebraMap R C z) = algebraMap A B (algebraMap R A z) :=
    c.commutes z
  have hv : algebraMap R C b * v = algebraMap R C a :=
    I.algebraMap_mul_algHom_divBy (AlgHom.id R C) ha
  have hB : algebraMap A B b' * c v = algebraMap A B a' := by
    rw [← hc b, ← hc a, ← map_mul, hv]
  have hw : algebraMap A D b' * w = algebraMap A D a' :=
    I'.algebraMap_mul_algHom_divBy (AlgHom.id A D) (Ideal.mem_map_of_mem _ ha)
  have hreg : IsLeftRegular (algebraMap A D b') :=
    (Ideal.isRegular_algebraMap_affineBlowup (I := I') (S := Localization.Away b')).left
  change f (c v) = w
  apply hreg
  change algebraMap A D b' * f (c v) = algebraMap A D b' * w
  calc
    _ = f (algebraMap A B b' * c v) := by rw [map_mul, f.commutes]
    _ = algebraMap A D a' := hB ▸ f.commutes a'
    _ = _ := hw.symm

end DKInequality