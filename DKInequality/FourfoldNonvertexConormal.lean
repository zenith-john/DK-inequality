module

public import DKInequality.FourfoldPointConormal
public import DKInequality.FourfoldNonvertexProduct
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Conormal factors of the nonvertex flags, including their products. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (B : AbelianFourfoldModel) (m : ℕ) {K : Type} [Field K]
local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "πm" => projectiveSpaceMap ℂ m

variable (y : Spec (.of K) ⟶ B.Y.scheme) [IsClosedImmersion y]

abbrev pointProductι := projectiveSpaceProductMap B.Y.toBase y m

instance pointProduct_closed : IsClosedImmersion (B.pointProductι m y) :=
  MorphismProperty.of_isPullback (projectiveSpaceProductMap_cartesian B.Y.toBase y m).flip
    inferInstance

/-- A point fibre has four trivial conormal directions. -/
def pointProductConormalIso :
    (B.pointProductι m y).conormal.obj ≅
      (FiniteLocallyFreeSheaf.free (projectiveSpaceProduct (y ≫ B.Y.toBase) m) (Fin 4)).obj := by
  have := B.Y.smoothDimension
  have : SmoothOfRelativeDimension m πm := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth m πm
  exact conormalFlatFreeIso (projectiveSpaceProductMap_cartesian B.Y.toBase y m) 4
    (pointConormalIso B.Y.toBase 4 y)

variable (c : Spec (.of K) ⟶ B.I.subscheme) [IsClosedImmersion c]

/-- Inside the exceptional divisor the curve is a smooth inverse image of
the point of the centre. This supplies the two trivial directions of the flag. -/
def curveConormalIso : (B.curveInDivisor c).conormal.obj ≅
    (FiniteLocallyFreeSheaf.free (B.exceptionalCurve c) (Fin 2)).obj := by
  have := B.I_smoothDimension
  have : SmoothOfRelativeDimension 1 (exceptionalProjection B.I) :=
    (B.general.component_image_geometry a₆ B.V).2.1
  have := SmoothOfRelativeDimension.smooth 1 (exceptionalProjection B.I)
  exact conormalFlatFreeIso (B.curveInDivisor_cartesian c) 2
    (pointConormalIso (B.I.subschemeι ≫ B.Z.toBase) 2 c)

abbrev divisorProductι := projectiveSpaceProductMap B.Y.toBase B.D.subschemeι m
abbrev divisorProduct := projectiveSpaceProduct (B.D.subschemeι ≫ B.Y.toBase) m
abbrev curveProductι := projectiveSpaceProductMap B.Y.toBase (B.exceptionalCurveι c) m
abbrev curveProduct := projectiveSpaceProduct (B.exceptionalCurveι c ≫ B.Y.toBase) m

instance divisorProduct_closed : IsClosedImmersion (B.divisorProductι m) :=
  MorphismProperty.of_isPullback
    (projectiveSpaceProductMap_cartesian B.Y.toBase B.D.subschemeι m).flip inferInstance

theorem divisorProduct_effective : (B.divisorProductι m).ker.IsEffectiveCartier := by
  have : SmoothOfRelativeDimension m πm := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth m πm
  rw [ker_eq_comap_of_isPullback _
    (projectiveSpaceProductMap_cartesian B.Y.toBase B.D.subschemeι m), ker_subschemeι]
  exact B.D_effective.comap _

def curveInDivisorProduct : B.curveProduct m c ⟶ B.divisorProduct m :=
  (projectiveSpaceProductMap_cartesian B.Y.toBase B.D.subschemeι m).lift
    (B.curveProductι m c)
    (pullback.fst (B.exceptionalCurveι c ≫ B.Y.toBase) πm ≫ B.curveInDivisor c)
    (by
      rw [Category.assoc]
      exact (projectiveSpaceProductMap_cartesian B.Y.toBase (B.exceptionalCurveι c) m).w)

omit [IsClosedImmersion c] in
theorem curveProduct_factor :
    B.curveInDivisorProduct m c ≫ B.divisorProductι m = B.curveProductι m c :=
  (projectiveSpaceProductMap_cartesian B.Y.toBase B.D.subschemeι m).lift_fst _ _ _

omit [IsClosedImmersion c] in
theorem curveInDivisorProduct_cartesian :
    IsPullback (B.curveInDivisorProduct m c)
      (pullback.fst (B.exceptionalCurveι c ≫ B.Y.toBase) πm)
      (pullback.fst (B.D.subschemeι ≫ B.Y.toBase) πm) (B.curveInDivisor c) := by
  have h := projectiveSpaceProductMap_cartesian B.Y.toBase B.D.subschemeι m
  refine IsPullback.of_right ?_ (h.lift_snd _ _ _) h
  rw [show B.curveInDivisorProduct m c ≫ projectiveSpaceProductMap B.Y.toBase B.D.subschemeι m = _
    from B.curveProduct_factor m c]
  exact projectiveSpaceProductMap_cartesian B.Y.toBase (B.exceptionalCurveι c) m

instance curveInDivisorProduct_closed : IsClosedImmersion (B.curveInDivisorProduct m c) :=
  MorphismProperty.of_isPullback (B.curveInDivisorProduct_cartesian m c).flip inferInstance

instance curveProduct_closed : IsClosedImmersion (B.curveProductι m c) := by
  rw [← B.curveProduct_factor m c]
  infer_instance

/-- The inner conormal is trivial of rank two on the whole product fibre. -/
def curveProductConormalIso : (B.curveInDivisorProduct m c).conormal.obj ≅
    (FiniteLocallyFreeSheaf.free (B.curveProduct m c) (Fin 2)).obj := by
  have : SmoothOfRelativeDimension m πm := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth m πm
  exact conormalFlatFreeIso (B.curveInDivisorProduct_cartesian m c) 2 (B.curveConormalIso c)

/-- The other conormal is the restriction of the actual exceptional ideal line. -/
def curveProductDivisorConormalIso :
    (Scheme.Modules.pullback (B.curveInDivisorProduct m c)).obj
        (B.divisorProductι m).conormal.obj ≅
      (Scheme.Modules.pullback (B.curveProductι m c)).obj (B.divisorProductι m).ker.sheaf :=
  (Scheme.Modules.pullback (B.curveInDivisorProduct m c)).mapIso
      (B.divisorProductι m).conormalObjIsoPullbackKer ≪≫
    (Scheme.Modules.pullbackComp (B.curveInDivisorProduct m c) (B.divisorProductι m)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (B.curveProduct_factor m c)).app _

def pointProductNormalIso :
    normalOfFreeConormal (B.pointProductConormalIso m y) ≅
      FiniteLocallyFreeSheaf.free (projectiveSpaceProduct (y ≫ B.Y.toBase) m) (Fin 4) :=
  normalOfFreeConormalIso _

def curveProductNormalIso :
    normalOfFreeConormal (B.curveProductConormalIso m c) ≅
      FiniteLocallyFreeSheaf.free (B.curveProduct m c) (Fin 2) :=
  normalOfFreeConormalIso _

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
