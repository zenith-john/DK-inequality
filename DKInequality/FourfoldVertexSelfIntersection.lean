module

public import DKInequality.FourfoldProductFlag
public import DKInequality.CartierSelfIntersection
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! The numerical self-intersection formula for the actual vertex products. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "Dm" => B.divisorProductVariety m
local notation "Tm" => B.surfaceProductVariety m
local notation "i" => B.divisorProductMap m
local notation "j" => B.surfaceInDivisorProduct m
local notation "p" => B.surfaceProjection m
local notation "q" => B.divisorProjection m

abbrev exceptionalIdealBundle : FiniteLocallyFreeSheaf B.Y.scheme :=
  (InvertibleSheaf.toFiniteLocallyFree _).obj B.D_effective.toInvertibleSheaf

abbrev productOuterConormal : FiniteLocallyFreeSheaf (B.divisorProduct m) :=
  (FiniteLocallyFreeSheaf.pullback (q ≫ B.D.subschemeι)).obj B.exceptionalIdealBundle

abbrev productInnerConormal : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m) :=
  (FiniteLocallyFreeSheaf.pullback p).obj
    ((InvertibleSheaf.toFiniteLocallyFree _).obj B.surfaceConormal)

theorem divisorProduct_restriction :
    EulerRestriction (Ym) (Dm) i (B.productOuterConormal m) := by
  have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth m (projectiveSpaceMap ℂ m)
  apply cartier_self_intersection (Ym) (Dm) i (by omega) (by omega)
    (B.divisorProductMap_over m) (B.divisorProduct_effective m)
  let a : B.D.subschemeι.conormal.obj ≅
      (Scheme.Modules.pullback B.D.subschemeι).obj B.exceptionalIdealBundle.obj :=
    B.D.subschemeι.conormalObjIsoPullbackKer ≪≫
      (Scheme.Modules.pullback B.D.subschemeι).mapIso
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf B.D.ker_subschemeι) ≪≫
          (eqToIso B.D_effective.toInvertibleSheaf_obj).symm)
  exact conormalFlatIso (B.divisorProductMap_cartesian m) ≪≫
    (Scheme.Modules.pullback q).mapIso a ≪≫
    (pullbackComp q B.D.subschemeι).app B.exceptionalIdealBundle.obj ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).symm

theorem surfaceInDivisorProduct_restriction :
    EulerRestriction (Dm) (Tm) j (B.productInnerConormal m) := by
  have hc : (j).ker.IsEffectiveCartier := by
    rw [ker_eq_comap_of_isPullback _ (B.surfaceInDivisorProduct_cartesian m)]
    exact B.surfaceInDivisor_effective.comap _
  apply cartier_self_intersection (Dm) (Tm) j (by omega) (by omega)
    (B.surfaceInDivisorProduct_over m) hc
  exact conormalFlatIso (B.surfaceInDivisorProduct_cartesian m) ≪≫
    (Scheme.Modules.pullback p).mapIso B.surfaceConormalIso ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p
      ((InvertibleSheaf.toFiniteLocallyFree _).obj B.surfaceConormal))).symm

private def outerNormalIso :
    ((FiniteLocallyFreeSheaf.pullback j).obj (B.productOuterConormal m)).dual ≅
      (FiniteLocallyFreeSheaf.pullback p).obj B.exceptionalNormalFactor := by
  let H := B.exceptionalIdealBundle
  have h : j ≫ q ≫ B.D.subschemeι = p ≫ B.vertexSurfaceι :=
    (B.surfaceInDivisorProduct_cartesian m).w_assoc B.D.subschemeι
  let a : (FiniteLocallyFreeSheaf.pullback B.vertexSurfaceι).obj H.dual ≅ B.exceptionalNormalFactor :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullback B.vertexSurfaceι).mapIso
        (eqToIso (InvertibleSheaf.dual_obj B.D_effective.toInvertibleSheaf)).symm)
  exact (FiniteLocallyFreeSheaf.pullbackDualIso j (B.productOuterConormal m)).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback j).mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso (q ≫ B.D.subschemeι) H).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp j (q ≫ B.D.subschemeι)).app H.dual ≪≫
    eqToIso (congrArg (fun f ↦ (FiniteLocallyFreeSheaf.pullback f).obj H.dual) h) ≪≫
    ((FiniteLocallyFreeSheaf.pullbackComp p B.vertexSurfaceι).app H.dual).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback p).mapIso a

private def innerNormalIso :
    (B.productInnerConormal m).dual ≅ (FiniteLocallyFreeSheaf.pullback p).obj B.surfaceNormal :=
  (FiniteLocallyFreeSheaf.pullbackDualIso p
    ((InvertibleSheaf.toFiniteLocallyFree _).obj B.surfaceConormal)).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback p).mapIso (ObjectProperty.isoMk _
      (eqToIso (InvertibleSheaf.dual_obj B.surfaceConormal)).symm)

theorem productFlagClass :
    let A := (FiniteLocallyFreeSheaf.pullback j).obj (B.productOuterConormal m)
    let M := B.productInnerConormal m
    bundleClass (𝟙_ (FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m))) - bundleClass M.dual -
      bundleClass A.dual + bundleClass (A.dual ⊗ M.dual) =
      bundlePullback p B.flagEulerClass := by
  let P := FiniteLocallyFreeSheaf.pullback p
  have hu : P.obj (𝟙_ _) ≅ 𝟙_ _ := ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _) ≪≫ pullbackObjUnitIso p)
  have ht : P.obj (B.exceptionalNormalFactor ⊗ B.surfaceNormal) ≅
      P.obj B.exceptionalNormalFactor ⊗ P.obj B.surfaceNormal :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _) ≪≫
      (pullbackTensorLeftIso p B.exceptionalNormalFactor.obj).app B.surfaceNormal.obj ≪≫
      ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _)).symm ⊗ᵢ
       (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p _)).symm))
  have he {A C : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m)} (e : A ≅ C) :
      bundleClass A = bundleClass C := TauCeti.PresentedK0.of_congr e
  simp only [flagEulerClass, map_add, map_sub, bundlePullback_class]
  rw [he hu, he ht, he (B.outerNormalIso m), he (B.innerNormalIso m)]
  exact congrArg (fun x ↦ _ + x) (he (B.outerNormalIso m ⊗ᵢ B.innerNormalIso m))

theorem vertex_ambientEuler (E F : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m)) :
    ambientEuler (Ym) (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m) E.obj F.obj =
      B.surfaceProductEuler m
        (bundleProduct _ (bundleClass (E.dual ⊗ F)) (bundlePullback p B.flagEulerClass)) := by
  rw [← B.surfaceInDivisorProduct_comp m, ← B.productFlagClass m]
  exact EulerRestriction.flag (Tm) (B.surfaceProductEuler m) (B.surfaceProductEuler_class m)
    (Ym) (Dm) i j _ _ (B.divisorProduct_restriction m) (B.surfaceInDivisorProduct_restriction m) E F

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
