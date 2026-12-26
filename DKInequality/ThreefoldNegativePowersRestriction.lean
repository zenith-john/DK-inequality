module

public import DKInequality.ThreefoldNegativePowers
public import DKInequality.ThreefoldDerivedResolution
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic

/-! Negative twists restricted to a divisor and its infinitesimal neighborhoods. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

local notation "A" => threefoldAbelianBase.toScheme
local notation "H" => LineBundleClass.mk threefoldHyperplane

/-- The restriction of a negative class to a divisor of class dH has
vanishing zeroth and first cohomology. No smoothness of the divisor is needed. -/
theorem threefoldNegativeClass_restrict_vanishing {D : Scheme.{0}}
    (i : D ⟶ A) [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier)
    (d : ℕ) (hd : LineBundleClass.mk hi.toInvertibleSheaf = ((H) ^ d)⁻¹)
    (L : InvertibleSheaf (A)) (n : ℕ) (hn : 0 < n)
    (hL : LineBundleClass.mk L = ((H) ^ n)⁻¹) (j : ℕ) (hj : j < 2) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj L.obj) j) := by
  let F := (InvertibleSheaf.toFiniteLocallyFree (A)).obj L
  let S := (CoherentDerived.closedSequence i).map (tensorLeft F.obj)
  have hs : S.ShortExact := shortExact_map_tensorLeft F.obj
    (CoherentDerived.closedSequence_shortExact i)
  have h₁ : Subsingleton (Cohomology S.X₁ (j+1)) := by
    let K := L.tensorProduct hi.toInvertibleSheaf
    have hK : LineBundleClass.mk K = ((H) ^ (n+d))⁻¹ := by
      rw [LineBundleClass.mk_tensorProduct, hL, hd, pow_add, mul_inv]
    let e : K.obj ≅ S.X₁ := L.tensorProductObjIso hi.toInvertibleSheaf ≪≫
      (tensorLeft L.obj).mapIso (eqToIso hi.toInvertibleSheaf_obj)
    exact @Function.Injective.subsingleton _ _ _
      ((cohomologyFunctor _ (j+1)).mapIso e).symm.addCommGroupIsoToAddEquiv.injective
      (threefoldNegativeClass_vanishing K (n+d) (by omega) hK (j+1) (by omega))
  have h₂ : Subsingleton (Cohomology S.X₂ j) :=
    @Function.Injective.subsingleton _ _ _
      ((cohomologyFunctor _ j).mapIso (ρ_ L.obj)).addCommGroupIsoToAddEquiv.injective
      (threefoldNegativeClass_vanishing L n hn hL j (by omega))
  let e := (cohomologyFunctor _ j).mapIso (CoherentDerived.tensorClosedIso i F) ≪≫
    cohomologyPushforwardIso i _ j
  exact @Function.Injective.subsingleton _ _ _ e.symm.addCommGroupIsoToAddEquiv.injective
    (subsingleton_cohomology_X₃ hs j (j+1) rfl h₂ h₁)

variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)

include hσ in
/-- Cohomology of the conormal powers needed to compare successive thickenings. -/
theorem threefoldSurface_ideal_power_restrict_vanishing
    (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j < 2) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (threefoldSurfaceInclusion σ)).obj
      ((threefoldSurfaceInclusion σ).ker ^ n).sheaf) j) := by
  have he : ∃ hi : (threefoldSurfaceInclusion σ).ker.IsEffectiveCartier,
      LineBundleClass.mk hi.toInvertibleSheaf = ((H) ^ 3)⁻¹ := by
    rw [threefoldSurfaceInclusion, Scheme.IdealSheafData.ker_subschemeι]
    exact threefoldSurface_cartier σ hσ
  obtain ⟨hi, hd⟩ := he
  rw [← (TauCeti.isEffectiveCartier_pow hi n).toInvertibleSheaf_obj]
  refine threefoldNegativeClass_restrict_vanishing _ hi 3 hd _ (3*n) (by omega) ?_ j hj
  rw [LineBundleClass.mk_toInvertibleSheaf_pow hi, hd, inv_pow, pow_mul]

include hσ in
/-- Negative twists have no cohomology below degree two on every thickening. -/
theorem threefoldSurface_thickening_negative_vanishing
    (d n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j < 2) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((threefoldSurfaceInclusion σ).ker ^ d).subschemeι).obj
      (threefoldHyperplane.tensorPow n).dual.obj) j) := by
  obtain ⟨hi, hd⟩ := threefoldSurface_cartier σ hσ
  rw [threefoldSurfaceInclusion, Scheme.IdealSheafData.ker_subschemeι]
  let J := sectionZeroIdeal threefoldSurfaceLine σ ^ d
  have he : ∃ hJ : J.subschemeι.ker.IsEffectiveCartier,
      LineBundleClass.mk hJ.toInvertibleSheaf = ((H) ^ (3*d))⁻¹ := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine ⟨TauCeti.isEffectiveCartier_pow hi d, ?_⟩
    rw [LineBundleClass.mk_toInvertibleSheaf_pow hi, hd, inv_pow, pow_mul]
  obtain ⟨hJ, heJ⟩ := he
  refine threefoldNegativeClass_restrict_vanishing _ hJ _ heJ _ n hn ?_ j hj
  rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow]

private theorem restrict_injective {D : Scheme.{0}} (i : D ⟶ A)
    [IsClosedImmersion i] (j : ℕ) (hz : Subsingleton (Cohomology i.ker.sheaf j)) :
    Function.Injective (cohomologyMap (CoherentDerived.closedSequence i).g j) := by
  let S := CoherentDerived.closedSequence i
  have hs := CoherentDerived.closedSequence_shortExact i
  intro a b h
  have hd : cohomologyMap S.g j (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
  obtain ⟨u, hu⟩ := (exact_cohomologyMap_cohomologyMap hs j _).mp hd
  have : Subsingleton (Cohomology S.X₁ j) := hz
  exact sub_eq_zero.mp (hu.symm.trans ((congrArg (cohomologyMap S.f j)
    (Subsingleton.elim u 0)).trans (map_zero _)))

include hσ in
/-- Restriction of structure-sheaf cohomology to the d-th thickening is
injective through degree two. The target is written using the direct image. -/
theorem threefoldSurface_thickening_restrict_injective
    (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : j < 3) :
    Function.Injective (cohomologyMap (CoherentDerived.closedSequence
      ((threefoldSurfaceInclusion σ).ker ^ d).subschemeι).g j) := by
  apply restrict_injective
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact threefoldSurface_ideal_power_vanishing σ hσ d hd j hj

include hσ in
/-- Restriction of structure-sheaf cohomology to every positive thickening
is bijective in degrees zero and one. -/
theorem threefoldSurface_thickening_restrict_bijective
    (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : j < 2) :
    Function.Bijective (cohomologyMap (CoherentDerived.closedSequence
      ((threefoldSurfaceInclusion σ).ker ^ d).subschemeι).g j) := by
  let i := ((threefoldSurfaceInclusion σ).ker ^ d).subschemeι
  refine ⟨threefoldSurface_thickening_restrict_injective σ hσ d hd j (by omega),
    cohomologyMap_surjective (CoherentDerived.closedSequence_shortExact i) j (j+1) rfl ?_⟩
  change Subsingleton (Cohomology i.ker.sheaf (j+1))
  unfold i
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact threefoldSurface_ideal_power_vanishing σ hσ d hd (j+1) (by omega)

end DKInequality
