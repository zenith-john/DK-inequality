module

public import DKInequality.FourfoldVertexEuler
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! Varying the vertex without changing the example or its target contraction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (B : AbelianFourfoldModel) (m : ℕ)

abbrev productTargetToBase :=
  pullback.fst B.Y.toBase (projectiveSpaceMap ℂ m) ≫ B.targetToBase

theorem productTarget_image : Set.range (B.productTargetToBase m) ⊆ B.V := by
  rintro _ ⟨y, rfl⟩
  exact (B.π (pullback.fst B.Y.toBase (projectiveSpaceMap ℂ m) y)).property

theorem surfaceProduct_range :
    Set.range (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m) =
      B.productTargetToBase m ⁻¹' {B.vertexBasePoint} := by
  have hv : Set.range B.vertexPoint = {B.vertexBasePoint} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact B.vertexPoint_apply y
    · rintro (rfl : x = B.vertexBasePoint)
      obtain ⟨y⟩ := (inferInstance : Nonempty (Spec (.of ℂ)))
      exact ⟨y, B.vertexPoint_apply y⟩
  rw [Scheme.Pullback.range_fst_of_isPullback (B.vertexSurfaceProduct_fiber m), hv]

/-- Only the marking of a vertex varies. The matrix and the open specifying
the chosen components remain fixed. -/
def markVertex (z : (vertexIdeal B.f).subscheme) (hz : (vertexIdeal B.f).subschemeι z ∈ B.V) :
    AbelianFourfoldModel := { B with z, mem := hz }

theorem all_vertex_products (x : fourfoldAbelianBase.toScheme)
    (hx : x ∈ (vertexIdeal B.f).support) (hy : x ∈ Set.range (B.productTargetToBase m)) :
    ∃ (z : (vertexIdeal B.f).subscheme) (hz : (vertexIdeal B.f).subschemeι z ∈ B.V),
      let C := B.markVertex z hz
      C.vertexBasePoint = x ∧
      Set.range (projectiveSpaceProductMap B.Y.toBase C.vertexSurfaceι m) =
        B.productTargetToBase m ⁻¹' {x} ∧
      SmoothOfRelativeDimension (2 + m) (C.surfaceProductToComplex m) ∧
      IsIntegral (C.vertexSurfaceProduct m) ∧
      ∀ w : BundleK₀ (C.vertexSurfaceProduct m),
        (2 : ℤ) ∣ C.surfaceProductEuler m
          (bundleProduct _ w (bundlePullback (C.surfaceProjection m) C.flagEulerClass)) := by
  have h : x ∈ Set.range (vertexIdeal B.f).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, rfl⟩ := h
  let C := B.markVertex z (B.productTarget_image m hy)
  exact ⟨z, B.productTarget_image m hy, rfl, C.surfaceProduct_range m,
    C.surfaceProduct_dimension m, C.vertexSurfaceProduct_integral m, C.vertexProduct_chi_even m⟩

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
