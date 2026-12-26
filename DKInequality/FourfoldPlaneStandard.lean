module

public import DKInequality.FourfoldPlaneBlowup
public import DKInequality.ThreefoldCanonicalFrame
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Affine standard-smooth refinements of plane models on fourfolds. -/

open AlgebraicGeometry CategoryTheory Polynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem plane_relative_dimension {T : Type} [CommRing T]
    [Algebra ℂ[X][X] T] [Algebra ℂ T] [IsScalarTower ℂ ℂ[X][X] T]
    (hstd : Algebra.IsStandardSmooth ℂ[X][X] T) (he : Nonempty (Spec (.of T)))
    (h4 : SmoothOfRelativeDimension 4 (Spec.algebraMap ℂ T)) :
    Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ[X][X] T := by
  obtain ⟨ι, τ, hτ, hι, ⟨P⟩⟩ := hstd.out
  let n := P.dimension
  have hn : Algebra.IsStandardSmoothOfRelativeDimension n ℂ[X][X] T := ⟨ι, τ, hτ, hι, P, rfl⟩
  have hPlane : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ ℂ[X][X] := by
    have hh := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ (Fin 2)
    rw [Nat.card_fin] at hh
    exact .of_algEquiv 2 (planePolynomialEquiv ℂ)
  have hNT : Algebra.IsStandardSmoothOfRelativeDimension (n + 2) ℂ T :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 2 n ℂ ℂ[X][X] T
  have hN : SmoothOfRelativeDimension (n + 2) (Spec.algebraMap ℂ T) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n + 2))]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n + 2)).mpr hNT)
  have hd4 := @topologicalKrullDim_eq_of_smoothOfRelativeDimension ℂ _ _ (Spec.algebraMap ℂ T) he 4 h4
  have hdN := @topologicalKrullDim_eq_of_smoothOfRelativeDimension ℂ _ _ (Spec.algebraMap ℂ T) he (n + 2) hN
  have hn4 : n + 2 = 4 := by exact_mod_cast hdN.symm.trans hd4
  have hdim : n = 2 := by omega
  exact hdim ▸ hn

/-- On a fourfold, a smooth plane model can be refined to an affine
standard-smooth chart of relative dimension two through the given point. -/
theorem PlaneModelAt.exists_standard_chart {S : Scheme} {s : S ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 4 s] {I : S.IdealSheafData} {x : S} (h : PlaneModelAt s I x) :
    ∃ (T : CommRingCat) (_ : Algebra ℂ[X][X] T) (j : Spec T ⟶ S),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
      Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ[X][X] T ∧
      j ≫ s = Spec.algebraMap ℂ[X][X] T ≫ Spec.algebraMap ℂ ℂ[X][X] ∧
      I.comap j = (planeOrigin ℂ).ker.comap (Spec.algebraMap ℂ[X][X] T) := by
  obtain ⟨Y, m, g, hm, ⟨y, rfl⟩, hg, he, hI⟩ := h
  obtain ⟨V, hV, hyV, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  let R := Γ(Y, V)
  let r := Spec.preimage (hV.fromSpec ≫ g)
  let _ : Algebra ℂ[X][X] R := r.hom.toAlgebra
  have hr : hV.fromSpec ≫ g = Spec.algebraMap ℂ[X][X] R := (Spec.map_preimage _).symm
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : Smooth (Spec.algebraMap ℂ[X][X] R) := hr ▸ inferInstanceAs (Smooth (hV.fromSpec ≫ g))
  have : Algebra.Smooth ℂ[X][X] R := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp ‹Smooth (Spec.algebraMap ℂ[X][X] R)›)
  let q := hV.primeIdealOf ⟨y, hyV⟩
  obtain ⟨u, hu, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ[X][X] q.asIdeal
  let T := Localization.Away u
  let j := Spec.algebraMap R T
  have : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) u
  have hq : q ∈ Set.range j := by
    change q ∈ Set.range (PrimeSpectrum.comap (algebraMap R T))
    rw [PrimeSpectrum.localization_away_comap_range T u]
    exact hu
  obtain ⟨z, hz⟩ := hq
  let ℓ := j ≫ hV.fromSpec ≫ m
  have hcomp : j ≫ hV.fromSpec ≫ g = Spec.algebraMap ℂ[X][X] T := by
    rw [hr]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
  have hs : ℓ ≫ s = Spec.algebraMap ℂ[X][X] T ≫ Spec.algebraMap ℂ ℂ[X][X] := by
    simp only [ℓ, ← hcomp, Category.assoc, he]
  refine ⟨.of T, inferInstance, ℓ, inferInstance, ⟨z, ?_⟩, ?_, hs, ?_⟩
  · change m (hV.fromSpec (j z)) = _
    rw [hz, hV.fromSpec_primeIdealOf]
  · let _ : Algebra ℂ T := ((algebraMap ℂ[X][X] T).comp (algebraMap ℂ ℂ[X][X])).toAlgebra
    have : IsScalarTower ℂ ℂ[X][X] T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    apply plane_relative_dimension (T := T) hstd ⟨z⟩
    have hEq : ℓ ≫ s = Spec.algebraMap ℂ T := by
      rw [hs]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      rfl
    rw [← hEq]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 4) (ℓ ≫ s))
  · simp only [ℓ, ← hcomp, comap_comp, hI]

end DKInequality.ProjectiveFourfold
