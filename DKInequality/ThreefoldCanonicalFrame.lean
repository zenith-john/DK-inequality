module

public import DKInequality.ThreefoldBlowupDifferentials
public import DKInequality.ThreefoldFirstResolutionSmooth
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.RingTheory.RingHom.StandardSmooth

/-! Differential frames for smooth coordinate changes over the plane. -/

@[expose] public section

open Polynomial KaehlerDifferential TauCeti
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace DKInequality

universe u

noncomputable section

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
  [Algebra k[X][X] T] [IsScalarTower k k[X][X] T]

set_option backward.isDefEq.respectTransparency false in
/-- On a standard-smooth chart of relative dimension one over the plane, the
two original plane differentials extend by one exact differential to a basis. -/
theorem exists_planeCoordinate_differentialFrame
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k[X][X] T] :
    ∃ (z : T) (B : Module.Basis (Fin 1 ⊕ Fin 2) T Ω[T⁄k]),
      B (.inl 0) = D k T z ∧
      B (.inr 0) = D k T (algebraMap k[X][X] T X) ∧
      B (.inr 1) = D k T (algebraMap k[X][X] T (C (X : k[X]))) := by
  let R := k[X][X]
  let P := MvPolynomial (Fin 1) R
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 R T
  let _ : Algebra P T := g.toRingHom.toAlgebra
  have : IsScalarTower R P T := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : IsScalarTower k P T := IsScalarTower.to₁₃₄ k R P T
  have : Algebra.Etale P T := (RingHom.etale_algebraMap (R := P) (S := T)).mp hg
  let e : MvPolynomial (Fin 1 ⊕ Fin 2) k ≃ₐ[k] P :=
    (MvPolynomial.sumAlgEquiv k (Fin 1) (Fin 2)).trans (MvPolynomial.mapAlgEquiv (Fin 1) (planePolynomialEquiv k))
  have eL : e (MvPolynomial.X (.inl 0)) = MvPolynomial.X 0 := by
    rw [show e _ = _ from AlgEquiv.trans_apply _ _ _, MvPolynomial.sumAlgEquiv_X_inl]
    change MvPolynomial.map (planePolynomialEquiv k).toRingHom (MvPolynomial.X 0) = _
    exact MvPolynomial.map_X _ _
  have eR (i : Fin 2) : e (MvPolynomial.X (.inr i)) =
      MvPolynomial.C (planePolynomialEquiv k (MvPolynomial.X i)) := by
    rw [show e _ = _ from AlgEquiv.trans_apply _ _ _, MvPolynomial.sumAlgEquiv_X_inr]
    change MvPolynomial.map (planePolynomialEquiv k).toRingHom (MvPolynomial.C (MvPolynomial.X i)) = _
    exact MvPolynomial.map_C _ _
  obtain ⟨B, hB⟩ := exists_basis_D_polynomialCoordinates (k := k) (A := P) e
  refine ⟨g (MvPolynomial.X 0), kaehlerBasisOfFormallyEtale k P T B, ?_, ?_, ?_⟩
  · rw [kaehlerBasisOfFormallyEtale_apply, hB, KaehlerDifferential.map_D, eL]
    rfl
  · rw [kaehlerBasisOfFormallyEtale_apply, hB, KaehlerDifferential.map_D, eR,
      planePolynomialEquiv_X_zero, MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply R P T]
  · rw [kaehlerBasisOfFormallyEtale_apply, hB, KaehlerDifferential.map_D, eR,
      planePolynomialEquiv_X_one, MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply R P T]
section Threefold

variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

theorem SmoothCurveCenter.exists_local_differentialFrame
    {U₀ E₀ : Scheme.{u}} {s₀ : U₀ ⟶ Spec (.of k)} {ι₀ : E₀ ⟶ U₀}
    [IsClosedImmersion ι₀] (H : SmoothCurveCenter s₀ ι₀)
    (y : E₀) :
    ∃ (V : (U₀).affineOpens)
      (hy : ι₀ y ∈ V.val)
      (a b : Γ(U₀, V)),
      (ι₀.ker).ideal V = Ideal.span {a, b} ∧
        ∃ g : Γ(U₀, V),
          g ∉ (V.property.primeIdealOf ⟨ι₀ y, hy⟩).asIdeal ∧
          let R := Γ(U₀, V)
          let T := Localization.Away g
          letI := (affineStructureMap (s₀) V.val).hom.toAlgebra
          letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
          Algebra.IsStandardSmoothOfRelativeDimension 1 k[X][X] T ∧
          ∃ (z : T) (B : Module.Basis (Fin 1 ⊕ Fin 2) T Ω[T⁄k]),
            B (.inl 0) = D k T z ∧
            B (.inr 0) = D k T (algebraMap R T a) ∧
            B (.inr 1) = D k T (algebraMap R T b) := by
  obtain ⟨V, hy, a, b, hab, hs⟩ := H.exists_smoothAffinePair y
  let s := s₀
  let R := Γ(U₀, V)
  let r := affineStructureMap s V.val
  let _ : Algebra k R := r.hom.toAlgebra
  let φ : k[X][X] →ₐ[k] R := planePairMap a b
  let _ : Algebra k[X][X] R := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X][X] R := IsScalarTower.of_algebraMap_eq fun z ↦ (φ.commutes z).symm
  have hV : IsAffineOpen V.val := V.property
  have ho : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have hs₃ : SmoothOfRelativeDimension 3 s := H.smooth
  have hS : Smooth s := SmoothOfRelativeDimension.smooth 3 s
  have hr : hV.fromSpec ≫ s = Spec.map r := hV.fromSpec_comp_eq_SpecMap s
  have hrFT : LocallyOfFiniteType (hV.fromSpec ≫ s) := inferInstance
  have hrf : LocallyOfFiniteType (Spec.map r) := hr ▸ hrFT
  have : Algebra.FiniteType k R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hrf
  have : Algebra.FiniteType k[X][X] R := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X][X] R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let q := V.property.primeIdealOf ⟨ι₀ y, hy⟩
  have hsq : Algebra.IsSmoothAt k[X][X] q.asIdeal := hs
  obtain ⟨g, hg, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k[X][X] q.asIdeal
  let T := Localization.Away g
  let j := Spec.algebraMap R T
  have hOp : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) g
  have h3 : SmoothOfRelativeDimension 3 (Spec.algebraMap k T) := by
    have hEq : j ≫ hV.fromSpec ≫ s = Spec.algebraMap k T := by
      rw [hr]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
    rw [← hEq]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 3)) (j ≫ hV.fromSpec ≫ s))
  obtain ⟨ι, τ, hτ, hι, ⟨P⟩⟩ := hstd.out
  let n := P.dimension
  have hn : Algebra.IsStandardSmoothOfRelativeDimension n k[X][X] T := ⟨ι, τ, hτ, hι, P, rfl⟩
  have hPlane : Algebra.IsStandardSmoothOfRelativeDimension 2 k k[X][X] := by
    have hh := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k (Fin 2)
    rw [Nat.card_fin] at hh
    exact .of_algEquiv 2 (planePolynomialEquiv k)
  have hNT : Algebra.IsStandardSmoothOfRelativeDimension (n + 2) k T :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 2 n k k[X][X] T
  have hN : SmoothOfRelativeDimension (n + 2) (Spec.algebraMap k T) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n + 2))]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n + 2)).mpr hNT)
  have he : Nonempty (Spec (.of T)) := by
    have hq : q ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) := by
      rw [PrimeSpectrum.localization_away_comap_range T g]
      exact hg
    obtain ⟨z, _⟩ := hq
    exact ⟨z⟩
  have hd3 := @topologicalKrullDim_eq_of_smoothOfRelativeDimension k _ _ (Spec.algebraMap k T) he 3 h3
  have hdN := @topologicalKrullDim_eq_of_smoothOfRelativeDimension k _ _ (Spec.algebraMap k T) he (n + 2) hN
  have hn3 : n + 2 = 3 := by exact_mod_cast hdN.symm.trans hd3
  have hdim : n = 1 := by omega
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 k[X][X] T := hdim ▸ hn
  obtain ⟨z, B, hz, ha, hb⟩ := exists_planeCoordinate_differentialFrame (k := k) (T := T)
  refine ⟨V, hy, a, b, hab, g, hg, h1, z, B, hz, ?_, ?_⟩
  · rw [ha, IsScalarTower.algebraMap_apply k[X][X] R T]
    exact congrArg (fun z ↦ D k T (algebraMap R T z)) (planePairMap_X a b)
  · rw [hb, IsScalarTower.algebraMap_apply k[X][X] R T]
    exact congrArg (fun z ↦ D k T (algebraMap R T z)) (planePairMap_C_X a b)

/-- At each point of the actual center, one principal refinement of an affine
neighborhood gives three coordinate differentials forming a basis. Two of
them are the equations of the center. -/
theorem threefoldCenterIdeal_exists_local_differentialFrame [SmoothOfRelativeDimension 2 p]
    (y : threefoldExceptional o) :
    ∃ (V : (threefoldIntermediate o).affineOpens)
      (hy : threefoldCenterι o σ₁ σ₂ hσ y ∈ V.val)
      (a b : Γ(threefoldIntermediate o, V)),
      (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V = Ideal.span {a, b} ∧
        ∃ g : Γ(threefoldIntermediate o, V),
          g ∉ (V.property.primeIdealOf ⟨threefoldCenterι o σ₁ σ₂ hσ y, hy⟩).asIdeal ∧
          let R := Γ(threefoldIntermediate o, V)
          let T := Localization.Away g
          letI := (affineStructureMap (threefoldIntermediateToField o) V.val).hom.toAlgebra
          letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
          Algebra.IsStandardSmoothOfRelativeDimension 1 k[X][X] T ∧
          ∃ (z : T) (B : Module.Basis (Fin 1 ⊕ Fin 2) T Ω[T⁄k]),
            B (.inl 0) = D k T z ∧
            B (.inr 0) = D k T (algebraMap R T a) ∧
            B (.inr 1) = D k T (algebraMap R T b) := by
  exact (threefoldCenter_smoothCurveCenter o σ₁ σ₂ hσ).exists_local_differentialFrame y

end Threefold
end

end DKInequality
