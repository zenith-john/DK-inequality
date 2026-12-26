module

public import DKInequality.VeryGeneralSurface
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finsupp.Encodable

/-! Polynomial exceptional loci in coordinates on the full space of
sections. The surface can have algebraically independent coordinates
over any given countable subfield of the complex numbers. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.VeryGeneral

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type}

theorem polynomial_zero_set (b : W ≃ₗ[ℂ] (ι → ℂ)) (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    Thin {w : W | MvPolynomial.eval (b w) p = 0} := by
  apply thin_of_polynomial
  · by_contra! h
    apply hp
    refine MvPolynomial.funext fun v ↦ ?_
    obtain ⟨w,rfl⟩ := b.surjective v
    rw [map_zero]
    exact h w
  · intro w hw u
    let f (i : ι) := Polynomial.C (b w i) + Polynomial.X * Polynomial.C (b u i)
    let q := MvPolynomial.eval₂Hom Polynomial.C f p
    have h (z : ℂ) : Polynomial.eval z q = MvPolynomial.eval (b (w + z • u)) p := by
      have e : (Polynomial.evalRingHom z).comp (MvPolynomial.eval₂Hom Polynomial.C f) =
          MvPolynomial.eval (b (w + z • u)) := by
        ext <;> simp [f]
        exact mul_comm _ _
      exact DFunLike.congr_fun e p
    refine ⟨q, ?_, fun z hz ↦ (h z).trans hz⟩
    intro hq
    apply hw
    simpa [hq] using (h 0).symm

local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

local notation "V" => Γ(threefoldSurfaceLine.obj, ⊤)
local notation "U" => threefoldSurfaceLine.obj.unitHomEquivTop

theorem section_coordinates : ∃ n : ℕ, Nonempty ((V) ≃ₗ[ℂ] (Fin n → ℂ)) := by
  have : threefoldAbelianBase.toScheme.IsProjectiveOver ℂ := threefoldAbelianBase_projective
  have hd : 0 < topologicalKrullDim threefoldAbelianBase.toScheme :=
    show 0 < threefoldAbelianBase.dim by rw [threefoldAbelianBase_dim]; norm_num
  have := finite_projective_of_positive_dimension ℂ hd threefoldSurfaceLine.obj 0
  have : Module.Finite ℂ (V) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv ℂ _ threefoldSurfaceLine.obj)
  exact ⟨_,⟨(Module.finBasis ℂ (V)).equivFun⟩⟩

theorem exists_surface_avoiding (b : (V) ≃ₗ[ℂ] (ι → ℂ))
    (p : ℕ → MvPolynomial ι ℂ) (hp : ∀ n, p n ≠ 0) :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      HasVariations threefoldSurfaceLine σ ∧ ∀ n, MvPolynomial.eval (b ((U) σ)) (p n) ≠ 0 :=
  exists_surface_with_variations _ (fun n ↦ polynomial_zero_set b (p n) (hp n))

theorem exists_generic_surface [Finite ι] (b : (V) ≃ₗ[ℂ] (ι → ℂ))
    (K : Subfield ℂ) [Countable K] :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      HasVariations threefoldSurfaceLine σ ∧ AlgebraicIndependent K (b ((U) σ)) := by
  let T := {p : MvPolynomial ι K // p ≠ 0}
  have : Nonempty T := ⟨⟨1,one_ne_zero⟩⟩
  have : Countable (MvPolynomial ι K) := by
    unfold MvPolynomial
    exact Function.Injective.countable (f := AddMonoidAlgebra.coeff)
      (fun _ _ h ↦ congrArg AddMonoidAlgebra.ofCoeff h)
  obtain ⟨f,hf⟩ := exists_surjective_nat T
  let g := MvPolynomial.map (σ := ι) (algebraMap K ℂ)
  have hi : Function.Injective g := MvPolynomial.map_injective _ (algebraMap K ℂ).injective
  obtain ⟨σ,hσ,hI,hs,ho,hv,h⟩ := exists_surface_avoiding b (fun n ↦ g (f n).val)
    (fun n he ↦ (f n).property (hi (he.trans (map_zero g).symm)))
  refine ⟨σ,hσ,hI,hs,ho,hv,algebraicIndependent_iff.mpr (fun p hp ↦ ?_)⟩
  by_contra hne
  obtain ⟨n,hn⟩ := hf ⟨p,hne⟩
  apply h n
  rw [hn]
  exact (MvPolynomial.eval_map _ _ _).trans hp

end DKInequality.VeryGeneral
