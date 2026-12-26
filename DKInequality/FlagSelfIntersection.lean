module

public import DKInequality.DivisorEuler

/-! The two successive divisor contributions to the Euler form on a flag. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {n d r : ℕ} (T : SmoothProjectiveComplex r)
  (χ : BundleK₀ T.scheme →+ ℤ)
  (hχ : ∀ E : FiniteLocallyFreeSheaf T.scheme, χ (bundleClass E) =
    eulerCharBelow ℂ T.scheme E.obj (r + 1))

private def dualTwist {X : Scheme.{0}} (E F L : FiniteLocallyFreeSheaf X) :
    (L ⊗ E).dual ⊗ F ≅ (E.dual ⊗ F) ⊗ L.dual :=
  (tensorRight F).mapIso (leftDualTensorIso L E) ≪≫
    α_ E.dual L.dual F ≪≫ (tensorLeft E.dual).mapIso (β_ L.dual F) ≪≫
      (α_ E.dual F L.dual).symm

include hχ in
private theorem sheafEuler_twist (E F L : FiniteLocallyFreeSheaf T.scheme) :
    sheafEuler T (L.obj ⊗ E.obj) F.obj =
      χ (bundleClass ((E.dual ⊗ F) ⊗ L.dual)) := by
  have h := bundle_sheafEuler T (L ⊗ E) F.obj
  rw [← show χ (bundleClass ((L ⊗ E).dual ⊗ F)) =
      eulerCharBelow ℂ T.scheme ((L ⊗ E).dual.obj ⊗ F.obj) (r+1) from hχ _] at h
  rw [show bundleClass ((L ⊗ E).dual ⊗ F) = bundleClass ((E.dual ⊗ F) ⊗ L.dual) from
    TauCeti.PresentedK0.of_congr (dualTwist E F L)] at h
  exact h

variable (Y : SmoothProjectiveComplex n) (D : SmoothProjectiveComplex d)
  (i : D.scheme ⟶ Y.scheme) (j : T.scheme ⟶ D.scheme) [IsClosedImmersion j]

include hχ in
theorem EulerRestriction.flag (L : FiniteLocallyFreeSheaf D.scheme)
    (M : FiniteLocallyFreeSheaf T.scheme)
    (hi : EulerRestriction Y D i L) (hj : EulerRestriction D T j M)
    (E F : FiniteLocallyFreeSheaf T.scheme) :
    let A := (FiniteLocallyFreeSheaf.pullback j).obj L
    ambientEuler Y (j ≫ i) E.obj F.obj =
      χ (bundleProduct _ (bundleClass (E.dual ⊗ F))
        (bundleClass (𝟙_ (FiniteLocallyFreeSheaf T.scheme)) - bundleClass M.dual -
          bundleClass A.dual + bundleClass (A.dual ⊗ M.dual))) := by
  let A := (FiniteLocallyFreeSheaf.pullback j).obj L
  let P := E.dual ⊗ F
  have hu : bundleClass (P ⊗ 𝟙_ (FiniteLocallyFreeSheaf T.scheme)) = bundleClass P :=
    TauCeti.PresentedK0.of_congr (ρ_ P)
  have h₀ : sheafEuler T E.obj F.obj = χ (bundleClass P) := by
    rw [hχ, bundle_sheafEuler]; rfl
  have he : bundleClass (((A ⊗ E).dual ⊗ F) ⊗ M.dual) =
      bundleClass (P ⊗ (A.dual ⊗ M.dual)) :=
    TauCeti.PresentedK0.of_congr
      ((tensorRight M.dual).mapIso (dualTwist E F A) ≪≫ α_ P A.dual M.dual)
  have h₁ : ambientEuler D j (A.obj ⊗ E.obj) F.obj =
      χ (bundleClass (P ⊗ A.dual)) - χ (bundleClass (P ⊗ (A.dual ⊗ M.dual))) := by
    refine (hj (A ⊗ E).obj F.obj).trans ?_
    rw [sheafEuler_twist T χ hχ (A ⊗ E) F M, he]
    exact congrArg (· - _) (sheafEuler_twist T χ hχ E F A)
  dsimp only
  rw [hi.comp Y D i j E.obj F.obj, h₁, hj E.obj F.obj, h₀, sheafEuler_twist T χ hχ E F M]
  simp only [map_add, map_sub, bundleProduct_class, hu, P, A]
  abel

end DKInequality
