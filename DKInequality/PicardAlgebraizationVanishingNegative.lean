module

public import DKInequality.PicardAlgebraizationVanishingExt

/-! Negative-twist vanishing by a presentation of the dual. This uses
only vanishing for the powers of H, without surface Serre duality. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Abelian TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFiniteness
open DKInequality.CoherentDerived

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option quotPrecheck false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
local notation "S" => threefoldSurface σ
local notation "H" => surfaceHyperplane σ

include hσ in
/-- Vanishing in low degrees for the negative tail of any line bundle. -/
theorem negative_tail (L : InvertibleSheaf (S)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : InvertibleSheaf (S),
      LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk (H) ^ n)⁻¹ →
        ∀ j : ℕ, j < 2 → Subsingleton (Cohomology M.obj j) := by
  let _ : (S).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩
  let _ : HasExt.{1} (S).Modules := HasExt.standard (S).Modules
  have : IsLocallyNoetherian (S) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  have : (S).IsSeparated := Scheme.IsSeparated.of_isSeparated (threefoldSurfaceToComplex σ)
  obtain ⟨N,hN⟩ := eventually_negative_ext (H) (surfaceHyperplane_ample σ)
    (surface_negative σ hσ) L.dual.obj
  refine ⟨N, fun n hn M hM j hj ↦ ?_⟩
  let K := ((H).tensorPow n).dual
  have hk : LineBundleClass.mk K = (LineBundleClass.mk (H) ^ n)⁻¹ := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow]
  have he : LineBundleClass.mk M = LineBundleClass.mk (L.tensorProduct K) := by
    rw [LineBundleClass.mk_tensorProduct, hk, hM]
  exact vanish_class he j (vanish_iso (L.tensorProductObjIso K) j
    ((ext_line_iff L K.obj j).mp (hN n hn K hk j hj)))

end DKInequality.PicardAlgebraization
