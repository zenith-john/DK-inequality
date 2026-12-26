module

public import DKInequality.FourfoldCenterConormal
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Normal lines of the flag T ⊂ D ⊂ Y and divisibility of their alternating class. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData
open scoped MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (B : AbelianFourfoldModel)

abbrev surfaceInDivisor : B.vertexSurface ⟶ B.D.subscheme :=
  pullback.fst (exceptionalProjection B.I) B.centerLine

theorem surfaceInDivisor_cartesian :
    IsPullback B.surfaceInDivisor B.ruling (exceptionalProjection B.I) B.centerLine :=
  IsPullback.of_hasPullback _ _

instance : IsClosedImmersion B.surfaceInDivisor :=
  MorphismProperty.of_isPullback B.surfaceInDivisor_cartesian.flip B.centerLine_closedImmersion

theorem surfaceInDivisor_effective : B.surfaceInDivisor.ker.IsEffectiveCartier := by
  have : SmoothOfRelativeDimension 1 (exceptionalProjection B.I) :=
    (B.general.component_image_geometry fourfoldAbelianBase.toOver.hom B.V).2.1
  have := SmoothOfRelativeDimension.smooth 1 (exceptionalProjection B.I)
  rw [ker_eq_comap_of_isPullback _ B.surfaceInDivisor_cartesian]
  exact B.centerLine_effective.comap _

abbrev surfaceConormal : InvertibleSheaf B.vertexSurface :=
  (InvertibleSheaf.pullback B.surfaceInDivisor).obj
    B.surfaceInDivisor_effective.toInvertibleSheaf

def surfaceConormalIso : B.surfaceInDivisor.conormal.obj ≅ B.surfaceConormal.obj :=
  B.surfaceInDivisor.conormalObjIsoPullbackKer ≪≫
    (Scheme.Modules.pullback B.surfaceInDivisor).mapIso
      (eqToIso B.surfaceInDivisor_effective.toInvertibleSheaf_obj).symm ≪≫
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)).symm

/-- The other conormal factor is the restriction of the exceptional ideal. -/
def divisorConormalIso :
    (Scheme.Modules.pullback B.surfaceInDivisor).obj B.D.subschemeι.conormal.obj ≅
      (Scheme.Modules.pullback B.vertexSurfaceι).obj B.D.sheaf :=
  (Scheme.Modules.pullback B.surfaceInDivisor).mapIso
    (B.D.subschemeι.conormalObjIsoPullbackKer ≪≫
      (Scheme.Modules.pullback B.D.subschemeι).mapIso
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf B.D.ker_subschemeι))) ≪≫
    (Scheme.Modules.pullbackComp B.surfaceInDivisor B.D.subschemeι).app B.D.sheaf

theorem surfaceConormal_class :
    LineBundleClass.mk B.surfaceConormal = LineBundleClass.mk (rulingLine B.ruling) ^ 2 := by
  have : SmoothOfRelativeDimension 1 (exceptionalProjection B.I) :=
    (B.general.component_image_geometry fourfoldAbelianBase.toOver.hom B.V).2.1
  have := SmoothOfRelativeDimension.smooth 1 (exceptionalProjection B.I)
  have h := B.centerLine_effective.comap (exceptionalProjection B.I)
  have he := LineBundleClass.mk_toInvertibleSheaf_congr B.surfaceInDivisor_effective h
    (ker_eq_comap_of_isPullback _ B.surfaceInDivisor_cartesian)
  rw [surfaceConormal, ← LineBundleClass.pullback_mk, he,
    ← B.centerLine_effective.pullback_mk_toInvertibleSheaf h, LineBundleClass.pullback_comp,
    B.surfaceInDivisor_cartesian.w, ← LineBundleClass.pullback_comp, B.centerLine_conormal_class,
    pow_two, LineBundleClass.pullback_mul, rulingLine, LineBundleClass.pullback_mk, pow_two]

abbrev surfaceNormal : FiniteLocallyFreeSheaf B.vertexSurface :=
  (InvertibleSheaf.toFiniteLocallyFree B.vertexSurface).obj B.surfaceConormal.dual

/-- The normal line inside the exceptional divisor is pulled back from 𝒪(-2). -/
def surfaceNormalIso :
    B.surfaceNormal ≅ rulingNegative B.ruling ⊗ rulingNegative B.ruling := by
  let L := (rulingLine B.ruling).dual
  have he : LineBundleClass.mk B.surfaceConormal.dual =
      LineBundleClass.mk (L.tensorProduct L) := by
    rw [← LineBundleClass.inv_mk, B.surfaceConormal_class, LineBundleClass.mk_tensorProduct,
      show L = (rulingLine B.ruling).dual from rfl, ← LineBundleClass.inv_mk, ← inv_pow, pow_two]
  let e := (LineBundleClass.mk_eq_mk_iff.mp he).some
  exact ObjectProperty.isoMk _ (e ≪≫ L.tensorProductObjIso L)

/-- Alternating expression for the two actual normal lines of the flag. -/
def flagEulerClass : BundleK₀ B.vertexSurface :=
  bundleClass (𝟙_ (FiniteLocallyFreeSheaf B.vertexSurface)) -
    bundleClass B.surfaceNormal - bundleClass B.exceptionalNormalFactor +
      bundleClass (B.exceptionalNormalFactor ⊗ B.surfaceNormal)

theorem flagEulerClass_even : ∃ v : BundleK₀ B.vertexSurface, B.flagEulerClass = 2 • v := by
  have he {E F : FiniteLocallyFreeSheaf B.vertexSurface} (e : E ≅ F) :
      bundleClass E = bundleClass F := TauCeti.PresentedK0.of_congr e
  have hd : bundleClass (B.exceptionalNormalFactor ⊗ B.surfaceNormal) =
      bundleClass (B.exceptionalNormalFactor ⊗ (rulingNegative B.ruling ⊗ rulingNegative B.ruling)) :=
    he ((MonoidalCategory.tensorLeft B.exceptionalNormalFactor).mapIso B.surfaceNormalIso)
  rw [flagEulerClass, hd, he B.surfaceNormalIso]
  exact B.vertexSurface_flag_even

theorem flagEuler_divisible (χ : BundleK₀ B.vertexSurface →+ ℤ) :
    (2 : ℤ) ∣ χ B.flagEulerClass := by
  obtain ⟨v, hv⟩ := B.flagEulerClass_even
  exact ⟨χ v, by rw [hv, map_nsmul, two_nsmul, two_mul]⟩

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
