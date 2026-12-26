module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
import Mathlib.Tactic.NormNum

/-! Concrete abelian bases over ℂ for the threefold and fourfold constructions.
Both are powers of the smooth projective Weierstrass curve `y² = x³ - x`. -/

open AlgebraicGeometry TauCeti.AlgebraicGeometry

@[expose] public section

namespace DKInequality

noncomputable section

/-- The Weierstrass equation `y² = x³ - x`. -/
def baseWeierstrassCurve : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -1, 0⟩

theorem baseWeierstrassCurve_discriminant : baseWeierstrassCurve.Δ = (64 : ℂ) := by
  norm_num [baseWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : baseWeierstrassCurve.IsElliptic where
  isUnit := by rw [baseWeierstrassCurve_discriminant]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The elliptic curve as a group scheme over ℂ. -/
def baseEllipticCurve : AbelianVariety ℂ := baseWeierstrassCurve.toAbelianVariety

theorem baseEllipticCurve_dim : baseEllipticCurve.dim = 1 :=
  baseWeierstrassCurve.dim_toAbelianVariety

/-- The abelian threefold for the construction in dimension three. -/
def threefoldAbelianBase : AbelianVariety ℂ :=
  (baseEllipticCurve.prod baseEllipticCurve).prod baseEllipticCurve

/-- The abelian sixfold for the construction in dimension four. -/
def fourfoldAbelianBase : AbelianVariety ℂ := threefoldAbelianBase.prod threefoldAbelianBase

theorem threefoldAbelianBase_dim : threefoldAbelianBase.dim = 3 := by
  simp only [threefoldAbelianBase, AbelianVariety.dim_prod, baseEllipticCurve_dim]
  norm_num

theorem fourfoldAbelianBase_dim : fourfoldAbelianBase.dim = 6 := by
  simp only [fourfoldAbelianBase, AbelianVariety.dim_prod, threefoldAbelianBase_dim]
  norm_num

instance : SmoothOfRelativeDimension 3 threefoldAbelianBase.toOver.hom :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq _ threefoldAbelianBase_dim

instance : SmoothOfRelativeDimension 6 fourfoldAbelianBase.toOver.hom :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq _ fourfoldAbelianBase_dim

end
end DKInequality
