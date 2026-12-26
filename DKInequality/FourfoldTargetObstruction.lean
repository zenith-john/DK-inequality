module

public import DKInequality.SupportedDevissage
public import DKInequality.FourfoldNonvertexEuler
public import DKInequality.FourfoldProductExceptional

/-! The target obstruction on the actual fourfold products. The two
inputs are support over the abelian base and self-intersection on coherent
sheaves of each smooth fiber. The reduction includes all infinitesimal
thickenings of the support. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n : ℕ} (Y : SmoothProjectiveComplex n)

/-- The possible Euler values for sheaves on a specified fiber, with both Hom
arguments computed on the ambient variety. -/
def PushforwardEulerIn {T : Scheme.{0}} (j : T ⟶ Y.scheme) (s : Set ℤ) : Prop :=
  ∀ E F : T.Modules, E.IsFinitePresentation → F.IsFinitePresentation →
    let push := Scheme.Modules.pushforward j ⋙ singleFunctor Y.scheme.Modules 0
    HomFinite ℂ (push.obj E) (push.obj F) ∧ homEuler ℂ (push.obj E) (push.obj F) ∈ s

/-- Support in one closed fiber, stated on the actual homology stalks. -/
def ExceptionalFiberSupport {A : Scheme.{0}} (g : Y.scheme ⟶ A) : Prop :=
  ∀ Q : CoherentDerived Y.scheme, IsExceptional ℂ Q →
    ∃ x ∈ Set.range g, IsClosed {x} ∧
      ∀ n y, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk y) → g y = x

theorem no_exceptional_of_pushforward_euler {A : Scheme.{0}} (g : Y.scheme ⟶ A)
    (hl : ExceptionalFiberSupport Y g)
    (hf : ∀ x ∈ Set.range g, IsClosed {x} →
      ∃ (T : Scheme.{0}) (j : T ⟶ Y.scheme), IsClosedImmersion j ∧
        Set.range j = g ⁻¹' {x} ∧ PushforwardEulerIn Y j {v | (2 : ℤ) ∣ v}) :
    ¬ HasComplexExceptional Y := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.toBase
  rintro ⟨Q, hQ⟩
  obtain ⟨x, hx, hc, hs⟩ := hl Q hQ
  obtain ⟨T, j, hj, hr, hp⟩ := hf x hx hc
  refine not_exceptional_of_supported j ℂ (fun E F hE hF ↦ hp E F hE hF) Q ?_ hQ
  intro n y hy
  rw [hr]
  exact hs n y hy

namespace ProjectiveFourfold.AbelianFourfoldModel

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "Xm" => projectiveProductVariety B.X m (projectiveProductGeometry B.X m)

/-- For a fixed pair of sheaves the remaining tensor factors, followed by
Euler characteristic, give an additive functional on the exterior factor. -/
def EulerValues {T : Scheme.{0}} (v : BundleK₀ T) : Set ℤ :=
  {a | ∃ χ : BundleK₀ T →+ ℤ, χ v = a}

theorem EulerValues_zero {T : Scheme.{0}} : EulerValues (0 : BundleK₀ T) = {0} := by
  ext a
  constructor
  · rintro ⟨χ, rfl⟩
    exact χ.map_zero
  · rintro (rfl : a = 0)
    exact ⟨0, rfl⟩

/-- The numerical consequences of the regular immersion formula
on the three types of smooth product fibers. -/
structure ProductSelfIntersection : Prop where
  point : ∀ (y : Spec (.of ℂ) ⟶ B.Y.scheme) [IsClosedImmersion y],
    y ≫ B.Y.toBase = 𝟙 _ →
    PushforwardEulerIn (Ym) (B.pointProductι m y)
      (EulerValues (exteriorEuler 4 (normalOfFreeConormal (B.pointProductConormalIso m y))))
  curve : ∀ (c : Spec (.of ℂ) ⟶ B.I.subscheme) [IsClosedImmersion c],
    c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _ →
    PushforwardEulerIn (Ym) (B.curveProductι m c)
      (EulerValues (exteriorEuler 2 (normalOfFreeConormal (B.curveProductConormalIso m c))))
  surface : ∀ (z : (vertexIdeal B.f).subscheme) (hz : (vertexIdeal B.f).subschemeι z ∈ B.V),
    let C := B.markVertex z hz
    PushforwardEulerIn (Ym) (projectiveSpaceProductMap B.Y.toBase C.vertexSurfaceι m)
      (Set.range fun w : BundleK₀ (C.vertexSurfaceProduct m) ↦
        C.surfaceProductEuler m
          (bundleProduct _ w (bundlePullback (C.surfaceProjection m) C.flagEulerClass)))

private theorem even_of_zero {T : Scheme.{0}} {j : T ⟶ (Ym).scheme}
    (h : PushforwardEulerIn (Ym) j {0}) :
    PushforwardEulerIn (Ym) j {v | (2 : ℤ) ∣ v} := by
  intro E F hE hF
  obtain ⟨hf, he⟩ := h E F hE hF
  exact ⟨hf, (Set.mem_singleton_iff.mp he).symm ▸ dvd_zero _⟩

theorem even_fiber_of_self_intersection (hi : B.ProductSelfIntersection m) :
    ∀ x ∈ Set.range (B.productTargetToBase m), IsClosed {x} →
      ∃ (T : Scheme.{0}) (j : T ⟶ (Ym).scheme), IsClosedImmersion j ∧
        Set.range j = B.productTargetToBase m ⁻¹' {x} ∧
        PushforwardEulerIn (Ym) j {v | (2 : ℤ) ∣ v} := by
  intro x hx hc
  by_cases hv : x ∈ (vertexIdeal B.f).support
  · obtain ⟨z, hz, _, hr, _, _, he⟩ := B.all_vertex_products m x hv hx
    let C := B.markVertex z hz
    have hj : IsClosedImmersion (projectiveSpaceProductMap B.Y.toBase C.vertexSurfaceι m) :=
      MorphismProperty.of_isPullback
        (projectiveSpaceProductMap_cartesian B.Y.toBase C.vertexSurfaceι m).flip inferInstance
    refine ⟨_, _, hj, hr, ?_⟩
    intro E F hE hF
    obtain ⟨hf, w, hw⟩ := hi.surface z hz E F hE hF
    exact ⟨hf, hw ▸ he w⟩
  · rcases B.nonvertex_closed_fiber m x hc hv hx with ⟨y, hy, _, hr⟩ | ⟨c, hc', _, hr⟩
    · have : B.Y.scheme.IsProjectiveOver ℂ := B.Y.projective
      have : IsProper B.Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
      have : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id B.Y.toBase y hy
      exact ⟨_, B.pointProductι m y, B.pointProduct_closed m y, hr,
        B.even_of_zero m (by
          simpa only [B.pointProduct_exteriorEuler, EulerValues_zero] using hi.point y hy)⟩
    · have : B.Z.scheme.IsProjectiveOver ℂ := B.Z.projective
      have : IsProper B.Z.toBase := Scheme.IsProjectiveOver.isProper ℂ
      have : IsClosedImmersion c :=
        isClosedImmersion_of_comp_eq_id (B.I.subschemeι ≫ B.Z.toBase) c hc'
      exact ⟨_, B.curveProductι m c, B.curveProduct_closed m c, hr,
        B.even_of_zero m (by
          simpa only [B.curveProduct_exteriorEuler, EulerValues_zero] using hi.curve c hc')⟩

theorem product_target_no_exceptional
    (hl : ExceptionalFiberSupport (Ym) (B.productTargetToBase m))
    (hi : B.ProductSelfIntersection m) : ¬ HasComplexExceptional (Ym) := by
  exact no_exceptional_of_pushforward_euler _ _ hl (B.even_fiber_of_self_intersection m hi)

theorem product_no_embedding_of_self_intersection
    (hl : ExceptionalFiberSupport (Ym) (B.productTargetToBase m))
    (hi : B.ProductSelfIntersection m) :
    ¬ HasComplexDerivedEmbedding (Xm) (Ym) :=
  B.product_no_embedding m (B.product_target_no_exceptional m hl hi)

/-- All products use the same abelian model and its fixed roof. The center
condition ensures that the discrepancy divisor is prime. -/
theorem products_of_self_intersection
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme]
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m))
    (hi : ∀ m, B.ProductSelfIntersection m) :
    PaperFourfoldProducts :=
  B.products_of_target_no_exceptional fun m ↦ B.product_target_no_exceptional m (hl m) (hi m)

theorem higher_of_self_intersection
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme]
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m))
    (hi : ∀ m, B.ProductSelfIntersection m) :
    PaperHigherDimensional :=
  paperHigherDimensional_of_product_family (B.products_of_self_intersection hl hi)

end ProjectiveFourfold.AbelianFourfoldModel
end DKInequality
