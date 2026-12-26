module

public import DKInequality.PicardAlgebraizationDeterminant
public import DKInequality.ThreefoldNegativePowers
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! The ambient threefold has factorial stalks, including at its closed points. -/

open AlgebraicGeometry TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

/-- Local factoriality on the actual ambient abelian threefold. -/
theorem threefoldAbelianBase_factorial (x : threefoldAbelianBase.toScheme) :
    UniqueFactorizationMonoid (threefoldAbelianBase.toScheme.presheaf.stalk x) := by
  let a := threefoldAbelianBase.toOver.hom
  have : IsRegularLocalRing (threefoldAbelianBase.toScheme.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth a x
  apply PicardAlgebraization.factorial_of_dim_le_three
  rw [ringKrullDim_stalk_eq_coheight]
  exact (TauCeti.coheight_le_topologicalKrullDim x).trans threefoldAbelianBase_dim.le

/-- Every prime divisor on E³ is Cartier, including at closed points of E³. -/
theorem threefoldAbelianBase_prime_cartier
    {x : threefoldAbelianBase.toScheme} (hx : Order.coheight x = 1) :
    (Scheme.IdealSheafData.vanishingIdeal (X := threefoldAbelianBase.toScheme) ⟨closure {x}, isClosed_closure⟩).IsEffectiveCartier := by
  have : ∀ y : threefoldAbelianBase.toScheme,
      UniqueFactorizationMonoid (threefoldAbelianBase.toScheme.presheaf.stalk y) :=
    threefoldAbelianBase_factorial
  exact Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton hx

end DKInequality
