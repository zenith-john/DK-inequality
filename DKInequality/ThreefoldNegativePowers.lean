module

public import DKInequality.ThreefoldNegativePowersShift
public import DKInequality.ThreefoldNegative
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import all DKInequality.AbelianPolarizations

/-! Vanishing in degrees zero, one and two for negative powers of the
product polarization on E³ and for positive powers of the surface ideal. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open DKInequality.ProjectiveFourfold

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace ThreefoldNegativePowers

local notation "E" => baseEllipticCurve
local notation "B" => baseEllipticCurve.prod baseEllipticCurve
local notation "H" => baseEllipticHyperplane
local notation "M" => prodHyperplane E E (H) (H)

theorem elliptic_no_sections (n : ℕ) (hn : 0 < n) :
    Subsingleton Γ(((H).tensorPow n).dual.obj, ⊤) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : SmoothOfRelativeDimension 1 (E).toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ baseEllipticCurve_dim
  have : (E).toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from (E).toOver.hom]; infer_instance⟩
  exact InfinitesimalTwist.negative_no_sections (n := 1) (E).toOver.hom (by decide)
    (baseEllipticHyperplane_hasAffineNonvanishingCover.tensorPow_succ m)

private theorem product_square (A : AbelianVariety ℂ) :
    IsPullback (prodSectionSnd A E) (prodSectionFst A E) (E).toOver.hom A.toOver.hom := by
  let e := eqToIso (AbelianVariety.prod_toScheme A E)
  apply IsPullback.flip
  exact IsPullback.of_iso_pullback ⟨by
    simp only [prodSectionFst, prodSectionSnd, Category.assoc, pullback.condition]⟩ e rfl rfl

private theorem product_iso (A : AbelianVariety ℂ) (L : InvertibleSheaf A.toScheme) (n : ℕ) :
    Nonempty (((prodHyperplane A E L (H)).tensorPow n).dual.obj ≅
      (prodHyperplane A E (L.tensorPow n).dual ((H).tensorPow n).dual).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff]
  unfold prodHyperplane
  simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_pow, mul_pow, mul_inv]

/-- Passing from A to A × E preserves the vanishing below the first possible
cohomological degree and raises that degree by one. -/
theorem product_step (A : AbelianVariety ℂ) (L : InvertibleSheaf A.toScheme)
    (n : ℕ) (hn : 0 < n) (j : ℕ)
    (hL : Subsingleton (Cohomology (L.tensorPow n).dual.obj j)) :
    Subsingleton (Cohomology ((prodHyperplane A E L (H)).tensorPow n).dual.obj (j+1)) := by
  let _ : (E).toScheme.Over (Spec (.of ℂ)) := ⟨(E).toOver.hom⟩
  have : SmoothOfRelativeDimension 1 ((E).toScheme ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (E).toOver.hom baseEllipticCurve_dim
  have : IsProper ((E).toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (E).toOver.hom)
  have : A.toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from A.toOver.hom]; infer_instance⟩
  have : CompactSpace A.toScheme := compactSpace_of_universallyClosed A.toOver.hom
  have hz : Subsingleton (Cohomology
      (prodHyperplane A E (L.tensorPow n).dual ((H).tensorPow n).dual).obj (j+1)) :=
    NegativeProduct.vanishing_succ (product_square A) _ _ j hL (elliptic_no_sections n hn)
  obtain ⟨e⟩ := product_iso A L n
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor _ (j+1)).mapIso e).addCommGroupIsoToAddEquiv.injective hz

theorem square_one (n : ℕ) (hn : 0 < n) :
    Subsingleton (Cohomology ((M).tensorPow n).dual.obj 1) := by
  have := elliptic_no_sections n hn
  exact product_step E (H) n hn 0 (cohomologyZeroEquiv _).injective.subsingleton

theorem square_zero (n : ℕ) (hn : 0 < n) :
    Subsingleton (Cohomology ((M).tensorPow n).dual.obj 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd : (B).dim = 2 := by rw [AbelianVariety.dim_prod, baseEllipticCurve_dim]; norm_num
  have : SmoothOfRelativeDimension 2 (B).toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ hd
  have : (B).toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from (B).toOver.hom]; infer_instance⟩
  have := InfinitesimalTwist.negative_no_sections (n := 2) (B).toOver.hom (by decide)
    ((prodHyperplane_hasAffineNonvanishingCover E E baseEllipticHyperplane_hasAffineNonvanishingCover
      baseEllipticHyperplane_hasAffineNonvanishingCover).tensorPow_succ m)
  exact (cohomologyZeroEquiv _).injective.subsingleton

end ThreefoldNegativePowers

open ThreefoldNegativePowers

/-- All negative powers of the actual product polarization have vanishing
cohomology below the dimension of the abelian threefold. -/
theorem threefoldNegativePower_vanishing (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j < 3) :
    Subsingleton (Cohomology (threefoldHyperplane.tensorPow n).dual.obj j) := by
  let E := baseEllipticCurve
  let L := prodHyperplane E E baseEllipticHyperplane baseEllipticHyperplane
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have : threefoldAbelianBase.toScheme.IsSeparated :=
      ⟨by rw [← terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
    have := InfinitesimalTwist.negative_no_sections (n := 3) threefoldAbelianBase.toOver.hom
      (by decide) (threefoldHyperplane_hasAffineNonvanishingCover.tensorPow_succ m)
    exact (cohomologyZeroEquiv _).injective.subsingleton
  · exact product_step (E.prod E) L n hn 0 (square_zero n hn)
  · exact product_step (E.prod E) L n hn 1 (square_one n hn)

/-- Vanishing for any representative of the indicated negative class. -/
theorem threefoldNegativeClass_vanishing (L : InvertibleSheaf threefoldAbelianBase.toScheme)
    (n : ℕ) (hn : 0 < n)
    (hL : LineBundleClass.mk L = (LineBundleClass.mk threefoldHyperplane ^ n)⁻¹)
    (j : ℕ) (hj : j < 3) : Subsingleton (Cohomology L.obj j) := by
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.inv_mk] at hL
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor _ j).mapIso e).addCommGroupIsoToAddEquiv.injective
    (threefoldNegativePower_vanishing n hn j hj)

/-- All positive powers of the ideal of a nonzero member of |3H| have
vanishing cohomology in degrees zero through two. -/
theorem threefoldSurface_ideal_power_vanishing
    (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
    (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j < 3) :
    Subsingleton (Cohomology ((threefoldSurfaceInclusion σ).ker ^ n).sheaf j) := by
  obtain ⟨hI, hc⟩ := threefoldSurface_cartier σ hσ
  rw [threefoldSurfaceInclusion, Scheme.IdealSheafData.ker_subschemeι,
    ← (TauCeti.isEffectiveCartier_pow hI n).toInvertibleSheaf_obj]
  refine threefoldNegativeClass_vanishing _ (3*n) (by omega) ?_ j hj
  rw [LineBundleClass.mk_toInvertibleSheaf_pow hI, hc, inv_pow, pow_mul]

end DKInequality
