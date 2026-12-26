module

public import DKInequality.FourfoldCurveComparison
public import DKInequality.FourfoldCurveProductChart
public import DKInequality.AmbientEulerExcision
public import DKInequality.FourfoldBundleObstruction

/-! The vanishing at the curve products, and the resulting Euler obstruction
on every fiber of the projective target. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "Xm" => projectiveProductVariety B.X m (projectiveProductGeometry B.X m)
local notation "Dm" => B.divisorProductVariety m

section
variable (c : Spec (.of ℂ) ⟶ B.I.subscheme) [IsClosedImmersion c]
    (hc : c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _)

include hc in
theorem curveInDivisor_ambientEuler (E F : FiniteLocallyFreeSheaf (B.curveProduct m c)) :
    ambientEuler (Dm) (B.curveInDivisorProduct m c) E.obj F.obj = 0 := by
  let a := B.I.subschemeι ≫ B.Z.toBase
  let t := B.curveProductι m c ≫ (Ym).toBase
  let Z := B.curveComparisonVariety m c hc
  obtain ⟨U, u, v, k, hu, hv, hk, hku, hfst, hsnd, hover⟩ :=
    B.curveProduct_excision_chart m c hc
  have : B.I.subscheme.IsSeparated := by
    have : B.Z.scheme.IsProjectiveOver ℂ := B.Z.projective
    have : IsProper B.Z.toBase := Scheme.IsProjectiveOver.isProper ℂ
    exact ⟨by rw [← terminal.comp_from a]; infer_instance⟩
  have : IsClosedImmersion (k ≫ v) :=
    (k ≫ v).isClosedImmersion_of_comp_eq_id hsnd
  have := B.curveProduct_dimension m c hc
  have : Smooth t := SmoothOfRelativeDimension.smooth (1+m) t
  refine (ambientEuler_excision (Dm) Z _ (k ≫ v) u v k hku rfl hover E.obj F.obj).trans ?_
  exact ambientEuler_point_product B.centerVariety t Z (pullback.fst a t) (pullback.snd a t)
    (.of_hasPullback _ _) rfl (by omega) (by decide) c hc _ hfst hsnd E F

include hc in
theorem curve_ambientEuler (E F : FiniteLocallyFreeSheaf (B.curveProduct m c)) :
    ambientEuler (Ym) (B.curveProductι m c) E.obj F.obj = 0 := by
  let L := (FiniteLocallyFreeSheaf.pullback (B.curveInDivisorProduct m c)).obj
    (B.productOuterConormal m)
  rw [← B.curveProduct_factor m c]
  refine ((B.divisorProduct_restriction m).comp (Ym) (Dm) (B.divisorProductι m)
    (B.curveInDivisorProduct m c) E.obj F.obj).trans ?_
  exact (congrArg₂ (· - ·) (B.curveInDivisor_ambientEuler m c hc E F)
    (B.curveInDivisor_ambientEuler m c hc (L ⊗ E) F)).trans (sub_zero _)

end

theorem bundleSelfIntersection : B.BundleSelfIntersection m where
  curve c _ hc E F := by
    rw [B.curveProduct_exteriorEuler, EulerValues_zero, B.curve_ambientEuler m c hc E F]
    exact Set.mem_singleton _
  surface z hz E F := (B.markVertex z hz).vertex_ambientEuler m E F

theorem productSelfIntersection : B.ProductSelfIntersection m :=
  B.selfIntersection_of_bundles m (B.bundleSelfIntersection m)

theorem product_no_embedding_of_support
    (hl : ExceptionalFiberSupport (Ym) (B.productTargetToBase m)) :
    ¬ HasComplexDerivedEmbedding (Xm) (Ym) :=
  B.product_no_embedding_of_bundle_formula m hl (B.bundleSelfIntersection m)

theorem products_of_support
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m)) :
    PaperFourfoldProducts :=
  B.products_of_bundle_formula hl B.bundleSelfIntersection

theorem higher_of_support
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m)) :
    PaperHigherDimensional :=
  B.higher_of_bundle_formula hl B.bundleSelfIntersection

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
