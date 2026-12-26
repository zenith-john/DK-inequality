module

public import DKInequality.ProjectiveCoordinateCharts
public import DKInequality.PolynomialProjectiveLine
public import Mathlib.AlgebraicGeometry.AffineSpace
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-! Smoothness of all the projective spaces used in the complex product family. -/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial

public section
noncomputable section
namespace DKInequality

variable (R : Type) [CommRing R] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

private theorem dehomogenize_isUnit_pivot (i : Fin (n + 1)) :
    IsUnit (TauCeti.dehomogenize (R := R) i (MvPolynomial.X i)) := by simp

private def chartDehomogenize (i : Fin (n + 1)) :
    polynomialProjectiveChartRing R i →ₐ[R] MvPolynomial (Fin n) R where
  toRingHom := Away.lift 𝒜 (TauCeti.dehomogenize i).toRingHom (dehomogenize_isUnit_pivot R i)
  commutes' r := by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
    let a : 𝒜 0 := (algebraMap R (𝒜 0)) r
    exact (Away.lift_algebraMap (TauCeti.dehomogenize i).toRingHom
      (dehomogenize_isUnit_pivot R i) a).trans ((TauCeti.dehomogenize i).commutes r)

private theorem chartDehomogenize_ratio (i : Fin (n + 1)) (j : Fin n) :
    chartDehomogenize R i (polynomialProjectiveRatio R i (i.succAbove j)) = MvPolynomial.X j := by
  let hu := dehomogenize_isUnit_pivot R i
  have hunit : hu.unit = 1 := Units.ext (hu.unit_spec.trans (by simp))
  change Away.lift 𝒜 (TauCeti.dehomogenize i).toRingHom hu
    (polynomialProjectiveRatio R i (i.succAbove j)) = _
  rw [polynomialProjectiveRatio, Away.lift_mk, hunit]
  simp

/-- In the chart where (x_i) is the homogenizing coordinate, the remaining (n)
coordinate ratios freely generate the affine chart ring. -/
def polynomialProjectiveChartEquiv (i : Fin (n + 1)) :
    MvPolynomial (Fin n) R ≃ₐ[R] polynomialProjectiveChartRing R i := by
  let g : MvPolynomial (Fin n) R →ₐ[R] polynomialProjectiveChartRing R i :=
    aeval (fun j => polynomialProjectiveRatio R i (i.succAbove j))
  have gsurj : Function.Surjective g := by
    have h (j : Fin (n + 1)) : ∃ p, g p = polynomialProjectiveRatio R i j := by
      by_cases hj : j = i
      · subst j
        exact ⟨1, by simp⟩
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨MvPolynomial.X z, aeval_X _ _⟩
    choose p hp using h
    have hcomp : g.comp (aeval p) = aeval (polynomialProjectiveRatio R i) := by
      apply MvPolynomial.algHom_ext
      intro j
      simpa only [AlgHom.comp_apply, aeval_X] using hp j
    have hsurj : Function.Surjective (g.comp (aeval p)) :=
      hcomp.symm ▸ polynomialProjectiveRatio_surjective R i
    exact Function.Surjective.of_comp hsurj
  have hinv : (chartDehomogenize R i).comp g = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [g, AlgHom.comp_apply, aeval_X, AlgHom.id_apply] using chartDehomogenize_ratio R i j
  exact AlgEquiv.ofBijective g ⟨(fun p q hpq => by
    have h := congrArg (chartDehomogenize R i) hpq
    change ((chartDehomogenize R i).comp g) p = ((chartDehomogenize R i).comp g) q at h
    rwa [hinv] at h), gsurj⟩

theorem polynomialProjectiveChartEquiv_X (i : Fin (n + 1)) (j : Fin n) :
    polynomialProjectiveChartEquiv R i (MvPolynomial.X j) =
      polynomialProjectiveRatio R i (i.succAbove j) :=
  aeval_X _ _

/-- The polynomial projective scheme of (n+1) variables is smooth of relative
dimension (n) over its coefficient ring. -/
theorem polynomialProjectiveSpace_smoothOfRelativeDimension (n : ℕ) :
    SmoothOfRelativeDimension n
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  have hcover (x : polynomialProjective R (Fin (n + 1))) :
      ∃ i : Fin (n + 1), x ∈ (polynomialProjectiveChartι R i).opensRange := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((polynomialProjectiveChart_cover R).ge (Set.mem_univ x))
    refine ⟨i, ?_⟩
    exact (Proj.opensRange_awayι _ _ (projectiveCoordinate_mem_one R i) one_pos).symm ▸ hi
  let 𝒰 : (polynomialProjective R (Fin (n + 1))).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin (n + 1)) _ (polynomialProjectiveChartι R) hcover inferInstance
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension n) 𝒰
    fun i => (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp ?_
  change SmoothOfRelativeDimension n (polynomialProjectiveChartι R i ≫ Proj.toSpecCoeff _)
  rw [polynomialProjectiveChartι_over, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  have h := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin n)
  rw [Nat.card_fin] at h
  have : Algebra.IsStandardSmoothOfRelativeDimension n R (polynomialProjectiveChartRing R i) :=
    .of_algEquiv n (polynomialProjectiveChartEquiv R i)
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr inferInstance)

/-- The symmetric-algebra projective space of dimension (n) is smooth over the base. -/
theorem symmetricProjectiveSpace_smoothOfRelativeDimension (n : ℕ) :
    SmoothOfRelativeDimension n
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R)) := by
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension n) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n)
    (polynomialProjectiveSpaceIso R (n + 1)).hom _).mp
    ((polynomialProjectiveSpaceIso_over R (n + 1)).symm ▸
      polynomialProjectiveSpace_smoothOfRelativeDimension R n)

end DKInequality
end
