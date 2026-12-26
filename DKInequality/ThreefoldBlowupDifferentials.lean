module

public import DKInequality.ThreefoldCenterRegular
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.Kaehler.FormallyEtale

/-! The canonical differential factors on the two plane blowup charts. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti
open KaehlerDifferential

namespace DKInequality

universe u

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- In coordinates (a,v) with the second original coordinate equal to a*v,
the pullback of the ordered wedge of the original coordinates has factor a. -/
theorem wedge_D_mul (a v : A) :
    exteriorPower.ιMulti A 2 ![D k A a, D k A (a * v)] =
      a • exteriorPower.ιMulti A 2 ![D k A a, D k A v] := by
  let F := exteriorPower.ιMulti A 2 (M := Ω[A⁄k])
  let m : Fin 2 → Ω[A⁄k] := ![D k A a, 0]
  have hu (z : Ω[A⁄k]) : Function.update m 1 z = ![D k A a, z] := by
    funext i
    fin_cases i <;> simp [m]
  have hz : F ![D k A a, D k A a] = 0 :=
    F.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) Fin.zero_ne_one
  rw [(D k A).leibniz, ← hu,
    F.map_update_add m 1, F.map_update_smul m 1, F.map_update_smul m 1,
    hu, hu, hz, smul_zero, add_zero]

/-- If A is a polynomial algebra over k via e, the differential of each
coordinate is a member of its Kähler differential basis. -/
theorem exists_basis_D_polynomialCoordinates {ι : Type*}
    (e : MvPolynomial ι k ≃ₐ[k] A) :
    ∃ basis : Module.Basis ι A Ω[A⁄k],
      ∀ i, basis i = D k A (e (MvPolynomial.X i)) := by
  let P := MvPolynomial ι k
  let _ : Algebra P A := e.toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Algebra.FormallyEtale P A := by
    let e' : P ≃ₐ[P] A := AlgEquiv.ofBijective (Algebra.ofId P A) e.bijective
    exact .of_equiv e'
  refine ⟨kaehlerBasisOfFormallyEtale k P A (mvPolynomialBasis k ι), ?_⟩
  intro i
  rw [kaehlerBasisOfFormallyEtale_apply]
  have hi : mvPolynomialBasis k ι i = D k P (MvPolynomial.X i) := by
    apply (mvPolynomialBasis k ι).repr.injective
    rw [Module.Basis.repr_self]
    exact (mvPolynomialBasis_repr_D_X k ι i).symm
  rw [hi, KaehlerDifferential.map_D]
  rfl
section Plane
variable (k : Type u) [Field k]

noncomputable local instance : Algebra k (NodeAlgebra k[X] (X : k[X])) := planeNodeAlgebra k

/-- The differentials of the exceptional coordinate and the slope on the
t-chart are a basis of its absolute Kähler differentials over the field. -/
theorem exists_planeBlowup_tChart_differentialBasis :
    ∃ basis : Module.Basis (Fin 2) k[X][X] Ω[k[X][X]⁄k],
      basis 0 = D k k[X][X] (C (X : k[X])) ∧ basis 1 = D k k[X][X] X := by
  obtain ⟨basis, hb⟩ := exists_basis_D_polynomialCoordinates (planePolynomialEquiv k)
  refine ⟨basis.reindex (Equiv.swap 0 1), ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left, hb,
      planePolynomialEquiv_X_one]
  · rw [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right, hb,
      planePolynomialEquiv_X_zero]
/-- The differentials of the exceptional coordinate and the slope on the
x-chart are a basis of its absolute Kähler differentials over the field. -/
theorem exists_planeBlowup_xChart_differentialBasis :
    let t : k[X] := X
    let B := NodeAlgebra k[X] t
    ∃ basis : Module.Basis (Fin 2) B Ω[B⁄k],
      ∀ i, basis i = D k B (NodeAlgebra.coord t i) := by
  obtain ⟨basis, hb⟩ := exists_basis_D_polynomialCoordinates (planeNodeEquiv k).symm
  exact ⟨basis, fun i ↦ (hb i).trans (congrArg (D k _) (planeNodeEquiv_symm_X k i))⟩
/-- On the x-chart of the actual plane Rees blowup, the differential factor
and the generator of the exceptional ideal are both the x-coordinate. -/
theorem planeBlowup_xChart_discrepancy :
    let t : k[X] := X
    let B := NodeAlgebra k[X] t
    let φ : k[X][X] →ₐ[k[X]] B := aeval (NodeAlgebra.coord t 0)
    let x := NodeAlgebra.coord t 0
    let v := NodeAlgebra.coord t 1
    (elementaryCenter t).map φ.toRingHom = Ideal.span {x} ∧
    exteriorPower.ιMulti B 2 ![D k B (φ X), D k B (φ (C t))] =
      x • exteriorPower.ιMulti B 2 ![D k B x, D k B v] := by
  dsimp only
  constructor
  · rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, aeval_C]
    exact Ideal.span_pair_eq_span_left_iff_dvd.mpr
      ⟨_, (NodeAlgebra.coord_zero_mul_coord_one _).symm⟩
  · rw [aeval_X, aeval_C, ← NodeAlgebra.coord_zero_mul_coord_one]
    exact wedge_D_mul _ _

/-- On the t-chart of the actual plane Rees blowup, with the t-coordinate
listed first in each wedge, the differential and exceptional factors are t. -/
theorem planeBlowup_tChart_discrepancy :
    let t : k[X] := X
    let φ : k[X][X] →ₐ[k[X]] k[X][X] := aeval (C t * X)
    (elementaryCenter t).map φ.toRingHom = Ideal.span {C t} ∧
    exteriorPower.ιMulti k[X][X] 2 ![D k k[X][X] (φ (C t)), D k k[X][X] (φ X)] =
      C t • exteriorPower.ιMulti k[X][X] 2 ![D k k[X][X] (C t), D k k[X][X] X] := by
  dsimp only
  constructor
  · rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, aeval_C, algebraMap_eq]
    exact Ideal.span_pair_eq_span_right_iff_dvd.mpr ⟨_, rfl⟩
  · rw [aeval_X, aeval_C, algebraMap_eq]
    exact wedge_D_mul _ _

/-- On the x-chart the inverse image of t=0 has equation xv=0. As ideals it
is the product of the exceptional factor x and the transform factor v. -/
theorem planeBlowup_xChart_totalTransform :
    let t : k[X] := X
    let B := NodeAlgebra k[X] t
    let φ : k[X][X] →ₐ[k[X]] B := aeval (NodeAlgebra.coord t 0)
    (Ideal.span {C t} : Ideal k[X][X]).map φ.toRingHom =
      Ideal.span {NodeAlgebra.coord t 0} * Ideal.span {NodeAlgebra.coord t 1} := by
  dsimp only
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
    NodeAlgebra.coord_zero_mul_coord_one]

/-- On the t-chart the inverse image of t=0 is cut out by the exceptional
coordinate. -/
theorem planeBlowup_tChart_totalTransform :
    let t : k[X] := X
    let φ : k[X][X] →ₐ[k[X]] k[X][X] := aeval (C t * X)
    (Ideal.span {C t} : Ideal k[X][X]).map φ.toRingHom = Ideal.span {C t} := by
  dsimp only
  rw [Ideal.map_span, Set.image_singleton]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq]

end Plane

open TauCeti.Localization

/-- On the b-chart of the blowup of (a,b), the extended ideal (a) is
the exceptional ideal times the principal ideal generated by a/b. -/
theorem affineBlowup_map_span_factor {R : Type u} [CommRing R] (I : Ideal R)
    {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    let S := Localization.Away b
    let B := I.affineBlowup b S
    let ratio : B := ⟨divBy a b, I.divBy_mem_affineBlowup ha⟩
    (Ideal.span {a}).map (algebraMap R B) =
      I.map (algebraMap R B) * Ideal.span {ratio} := by
  dsimp only
  rw [Ideal.map_algebraMap_affineBlowup (S := Localization.Away b) hb,
    Ideal.span_singleton_mul_span_singleton, Ideal.map_span, Set.image_singleton]
  congr 2
  exact (I.algebraMap_mul_algHom_divBy
    (AlgHom.id R (I.affineBlowup b (Localization.Away b))) ha).symm

section Resolution
open TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- At every center point of the actual first resolution, the total-transform
ideal factors on the b-chart as the center-extension ideal times (a/b). -/
theorem threefoldCenterIdeal_exists_affine_totalTransform (y : threefoldExceptional o) :
    ∃ (V : (threefoldIntermediate o).affineOpens)
      (a b : Γ(threefoldIntermediate o, V)),
      threefoldCenterι o σ₁ σ₂ hσ y ∈ V.val ∧
      let J := (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V
      let D := (threefoldExceptionalProductι o).ker.ideal V
      J = Ideal.span {a, b} ∧ D = Ideal.span {a} ∧
        ∃ v : J.affineBlowup b (Localization.Away b),
          (v : Localization.Away b) = divBy a b ∧
          D.map (algebraMap _ (J.affineBlowup b (Localization.Away b))) =
            J.map (algebraMap _ (J.affineBlowup b (Localization.Away b))) * Ideal.span {v} := by
  obtain ⟨V, hy, a, b, hD, hJ, _⟩ :=
    threefoldCenterIdeal_affine_regularPair o σ₁ σ₂ hσ y
  let J := (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V
  have ha : a ∈ J := by dsimp only [J]; rw [hJ]; exact Ideal.subset_span (by simp)
  have hb : b ∈ J := by dsimp only [J]; rw [hJ]; exact Ideal.subset_span (by simp)
  refine ⟨V, a, b, hy, hJ, hD, ⟨divBy a b, J.divBy_mem_affineBlowup ha⟩, rfl, ?_⟩
  rw [hD]
  exact affineBlowup_map_span_factor J ha hb

end Resolution

end DKInequality