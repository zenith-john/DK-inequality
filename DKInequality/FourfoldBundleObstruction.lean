module

public import DKInequality.PointProductEuler
public import DKInequality.FourfoldPrimeDiscrepancy

/-! On every product of the fourfold model, only the vector-bundle case
of the numerical self-intersection identity remains to be checked. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "Xm" => projectiveProductVariety B.X m (projectiveProductGeometry B.X m)

private theorem on_product_of_bundles {T : Scheme.{0}} [IsIntegral T]
    (j : T ⟶ B.Y.scheme) [IsClosedImmersion j] (d : ℕ)
    (hd : SmoothOfRelativeDimension d (j ≫ B.Y.toBase)) (s : Set ℤ)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ s)
    (he : ∀ E F : FiniteLocallyFreeSheaf (projectiveSpaceProduct (j ≫ B.Y.toBase) m),
      ambientEuler (Ym) (projectiveSpaceProductMap B.Y.toBase j m) E.obj F.obj ∈ s) :
    PushforwardEulerIn (Ym) (projectiveSpaceProductMap B.Y.toBase j m) s := by
  let i := projectiveSpaceProductMap B.Y.toBase j m
  have h := projectiveSpaceProductMap_cartesian B.Y.toBase j m
  have : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  obtain ⟨hu,ht⟩ := B.targetProduct_geometry m j (j ≫ B.Y.toBase) (n := d)
  have hi : SmoothOfRelativeDimension (d + m) (i ≫ (Ym).toBase) := by
    change SmoothOfRelativeDimension _ (projectiveSpaceProductMap B.Y.toBase j m ≫
      pullback.fst B.Y.toBase (projectiveSpaceMap ℂ m) ≫ B.Y.toBase)
    rw [← Category.assoc, h.w, Category.assoc]
    exact hu
  exact pushforwardEulerIn_of_bundles (Ym) i (by omega) (d+m) hi s hs he

private theorem eulerValues_sub {T : Scheme.{0}} (v : BundleK₀ T) :
    ∀ a ∈ EulerValues v, ∀ b ∈ EulerValues v, a - b ∈ EulerValues v := by
  rintro _ ⟨χ,rfl⟩ _ ⟨ψ,rfl⟩
  exact ⟨χ-ψ, rfl⟩

/-- The point case is proved by moving the fiber. The curve normal factor is zero. For a marked surface
the class paired with the flag factor is explicitly E dual tensor F. -/
structure BundleSelfIntersection : Prop where
  curve : ∀ (c : Spec (.of ℂ) ⟶ B.I.subscheme) [IsClosedImmersion c],
    c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _ →
    ∀ E F : FiniteLocallyFreeSheaf (B.curveProduct m c),
      ambientEuler (Ym) (B.curveProductι m c) E.obj F.obj ∈
        EulerValues (exteriorEuler 2 (normalOfFreeConormal (B.curveProductConormalIso m c)))
  surface : ∀ (z : (vertexIdeal B.f).subscheme) (hz : (vertexIdeal B.f).subschemeι z ∈ B.V),
    let C := B.markVertex z hz
    ∀ E F : FiniteLocallyFreeSheaf (C.vertexSurfaceProduct m),
      ambientEuler (Ym) (projectiveSpaceProductMap B.Y.toBase C.vertexSurfaceι m) E.obj F.obj =
        C.surfaceProductEuler m
          (bundleProduct _ (bundleClass (E.dual ⊗ F)) (bundlePullback (C.surfaceProjection m) C.flagEulerClass))

theorem selfIntersection_of_bundles (h : B.BundleSelfIntersection m) :
    B.ProductSelfIntersection m where
  point y _ hy := by
    rw [B.pointProduct_exteriorEuler, EulerValues_zero]
    exact point_times_projectiveSpace B.Y m (by decide) y hy
  curve c _ hc := by
    have he : B.exceptionalCurveι c ≫ B.Y.toBase = B.exceptionalCurveToPoint c := by
      change B.exceptionalCurveι c ≫ B.π ≫ B.Z.toBase = _
      rw [← Category.assoc, (B.exceptionalCurve_cartesian c).w, Category.assoc,
        Category.assoc, hc, Category.comp_id]
    have hd : SmoothOfRelativeDimension 1 (B.exceptionalCurveι c ≫ B.Y.toBase) := by
      rw [he]
      exact B.exceptionalCurve_smooth c
    exact B.on_product_of_bundles m _ 1 hd _ (eulerValues_sub _) (h.curve c hc)
  surface z hz := by
    let C := B.markVertex z hz
    apply B.on_product_of_bundles m C.vertexSurfaceι 2 C.surfaceToComplex_dimension
    · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
      refine ⟨u-v, ?_⟩
      simp only [map_sub, AddMonoidHom.sub_apply]
    · intro E F
      exact ⟨bundleClass (E.dual ⊗ F), (h.surface z hz E F).symm⟩

theorem product_no_embedding_of_bundle_formula
    (hl : ExceptionalFiberSupport (Ym) (B.productTargetToBase m))
    (hi : B.BundleSelfIntersection m) :
    ¬ HasComplexDerivedEmbedding (Xm) (Ym) :=
  B.product_no_embedding_of_self_intersection m hl (B.selfIntersection_of_bundles m hi)


theorem products_of_bundle_formula
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m))
    (hi : ∀ m, B.BundleSelfIntersection m) : PaperFourfoldProducts :=
  B.products_of_support_and_intersection hl (fun m ↦ B.selfIntersection_of_bundles m (hi m))

theorem higher_of_bundle_formula
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m))
    (hi : ∀ m, B.BundleSelfIntersection m) : PaperHigherDimensional :=
  B.higher_of_support_and_intersection hl (fun m ↦ B.selfIntersection_of_bundles m (hi m))

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
