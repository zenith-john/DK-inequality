module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.Algebra.Polynomial.Inductions

/-! The affine coordinate acts injectively on every module pulled back from
the base. Division by the variable is an explicit base-linear left inverse. -/

open CategoryTheory AlgebraicGeometry Polynomial TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.ThreefoldProjChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem regular_on_base_change {R S T M N : Type} [CommRing R] [CommRing S]
    [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [Module T N] [IsScalarTower S T N] (φ : M →ₗ[S] N) (hφ : IsBaseChange T φ)
    (e : T ≃+* R[X]) (h : ∀ r, ∃ c, e (algebraMap S T r) = C c) (t : T) (ht : e t = X) :
    Function.Injective (fun x : N ↦ t • x) := by
  let d : T →ₗ[S] T := {
    toFun := fun x ↦ e.symm (divX (e x))
    map_add' := by intro x y; rw [map_add, divX_add, map_add]
    map_smul' := by
      intro s x
      obtain ⟨c, hc⟩ := h s
      apply e.injective
      simp only [RingHom.id_apply, Algebra.smul_def, RingEquiv.apply_symm_apply,
        map_mul, hc, divX_C_mul] }
  have hd (x : T) : d (t * x) = x := by
    apply e.injective
    change e (e.symm (divX (e (t * x)))) = _
    rw [RingEquiv.apply_symm_apply, map_mul, ht]
    ext
    simp
  have hleft (x : T ⊗[S] M) : d.rTensor M (t • x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
    | tmul x m =>
      change d.rTensor M ((t * x) ⊗ₜ[S] m) = _
      rw [LinearMap.rTensor_tmul, hd]
  intro x y hxy
  apply hφ.equiv.symm.injective
  have he := congrArg hφ.equiv.symm hxy
  change hφ.equiv.symm (t • x) = hφ.equiv.symm (t • y) at he
  rw [_root_.map_smul, _root_.map_smul] at he
  exact (hleft _).symm.trans ((congrArg (d.rTensor M) he).trans (hleft _))

theorem regular_on_chart {R : Type} [CommRing R] (A : (Spec (.of R)).Modules)
    [A.IsQuasicoherent] (U : (projectiveLine R).Opens) (hU : IsAffineOpen U)
    (e : Γ(projectiveLine R, U) ≃+* R[X])
    (he : ∀ r, e ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ U le_top r) =
      C ((Scheme.ΓSpecIso (.of R)).hom r))
    (t : Γ(projectiveLine R, U)) (ht : e t = X) :
    Function.Injective (fun x : Γ((Scheme.Modules.pullback
      (projectiveLine R ↘ Spec (.of R))).obj A, U) ↦ t • x) := by
  let p := projectiveLine R ↘ Spec (.of R)
  let M := (Scheme.Modules.pullback p).obj A
  let S := Γ(Spec (.of R), ⊤)
  let T := Γ(projectiveLine R, U)
  let f := (p.appLE ⊤ U le_top).hom
  let : Algebra S T := f.toAlgebra
  let : Module S Γ(M, U) := Module.compHom _ f
  have : IsScalarTower S T Γ(M, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(A, ⊤) →ₗ[S] Γ(M, U) :=
    { toFun := p.pullbackSectionsLE A ⊤ U le_top
      map_add' := map_add _
      map_smul' := fun r m ↦ (p.pullbackSectionsLE A ⊤ U le_top).map_smulₛₗ r m }
  have hφ : IsBaseChange T φ := p.isBaseChange_pullbackSectionsLE A (isAffineOpen_top _)
    hU le_top (fun _ ↦ rfl) φ (fun _ ↦ rfl)
  exact regular_on_base_change φ hφ e (fun r ↦ ⟨_, he r⟩) t ht

end DKInequality.ThreefoldProjChart