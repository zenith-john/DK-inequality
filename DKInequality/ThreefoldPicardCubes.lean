module

public import DKInequality.ThreefoldPicardObstruction
import Mathlib.Tactic.Ring

/-! Restriction modulo cubes suffices. This also gives an unconditional
intersection calculation for classes coming from the ambient abelian
threefold on every smooth integral surface in the given linear system. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false
local notation "𝔽" => ZMod 3

namespace SurfaceEuler

theorem euler_cube (Y : SmoothProjectiveComplex 2) (x y : LineBundleClass Y.scheme) :
    (LineBundleClass.eulerCharBelow ℂ (x ^ 3 * y) 3 : 𝔽) =
      (LineBundleClass.eulerCharBelow ℂ y 3 : 𝔽) := by
  obtain ⟨H,rfl⟩ := LineBundleClass.mk_surjective x
  obtain ⟨I,hI⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk H ^ 3)
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective y
  rw [← hI, ← LineBundleClass.mk_tensorProduct, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk]
  exact (congrArg Int.cast (eulerCharBelow_congr ℂ (I.tensorProductObjIso L) _)).trans
    (Ambient.cube_invariant Y H I L hI)

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]

local instance : (threefoldSurface σ).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩

local notation "S" => surface σ
local notation "i" => threefoldSurfaceInclusion σ
local notation "A" => threefoldAbelianBase.toScheme
local notation "ρ" => LineBundleClass.pullback (i)

/-- All ambient lines have the same Euler value on the surface modulo three. -/
theorem euler_restriction (hσ : σ ≠ 0) (x : LineBundleClass (A)) :
    (LineBundleClass.eulerCharBelow ℂ ((ρ) x : LineBundleClass (S).scheme) 3 : 𝔽) =
      (LineBundleClass.eulerCharBelow ℂ (1 : LineBundleClass (S).scheme) 3 : 𝔽) := by
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective x
  obtain ⟨hI,h3⟩ := threefoldSurface_cartier σ hσ
  have e : hI.toInvertibleSheaf.obj ≅ (i).ker.sheaf := by
    rw [hI.toInvertibleSheaf_obj, threefoldSurfaceInclusion, Scheme.IdealSheafData.ker_subschemeι]
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_one, InvertibleSheaf.pullback_obj_obj]
  refine Eq.trans ?_ (congrArg Int.cast (eulerCharBelow_congr ℂ
    (InvertibleSheaf.trivialObjIsoUnit (S).scheme).symm 3))
  refine Ambient.restricted_constant abelian (S) (i) rfl hI.toInvertibleSheaf e
    threefoldHyperplane.dual ?_ L
  rw [← LineBundleClass.inv_mk, inv_pow]
  exact h3

/-- No Picard surjectivity is needed to compute intersections of restrictions. -/
theorem intersection_restrictions (hσ : σ ≠ 0) (x y : LineBundleClass (A)) :
    3 ∣ Chow.classIntersectionNumber ℂ (S).scheme ((ρ) x) ((ρ) y) := by
  have h : (Chow.classIntersectionNumber ℂ (S).scheme ((ρ) x) ((ρ) y) : 𝔽) = 0 := by
    rw [Chow.classIntersectionNumber_eq, ← LineBundleClass.pullback_inv,
      ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul,
      Int.cast_add, Int.cast_sub, Int.cast_sub, euler_restriction σ hσ,
      euler_restriction σ hσ, euler_restriction σ hσ]
    ring
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h

theorem lineTest_of_restriction_mod_cubes (hσ : σ ≠ 0)
    (h : ∀ z : LineBundleClass (threefoldSurface σ),
      ∃ (x : LineBundleClass (A)) (y : LineBundleClass (threefoldSurface σ)),
        z = y ^ 3 * (ρ) x) : LineTest (S) := by
  apply lineTest_of_constant_value
  intro L
  obtain ⟨x,y,hz⟩ := h (LineBundleClass.mk L)
  have hx := (euler_cube (S) y ((ρ) x)).trans (euler_restriction σ hσ x)
  rw [← hz, LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_one] at hx
  exact hx.trans (congrArg Int.cast (eulerCharBelow_congr ℂ (InvertibleSheaf.trivialObjIsoUnit _) 3))

end SurfaceEuler

/-- It is enough that Picard restriction be surjective modulo cubes. -/
theorem ThreefoldModular.paperThreefold_of_restriction_mod_cubes
    (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] (hσ : σ ≠ 0)
    (h : ∀ z : LineBundleClass (threefoldSurface σ),
      ∃ (x : LineBundleClass threefoldAbelianBase.toScheme) (y : LineBundleClass (threefoldSurface σ)),
        z = y ^ 3 * LineBundleClass.pullback (threefoldSurfaceInclusion σ) x) :
    PaperThreefold :=
  ThreefoldModular.paperThreefold_of_lineTest σ hσ
    (SurfaceEuler.lineTest_of_restriction_mod_cubes σ hσ h)

end DKInequality
