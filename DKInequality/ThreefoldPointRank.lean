module

public import DKInequality.SheafEuler
public import DKInequality.ThreefoldBundleSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! The Euler pairing of a vector bundle with a rational point computes the rank at
the generic point. More generally, a finite closed subscheme contributes its length
times this rank, by the projection formula. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n : ℕ} (Y : SmoothProjectiveComplex n)

/-- Reduction to the Euler characteristic on the finite support. -/
theorem sheafEuler_bundle_finite_pushforward (E : FiniteLocallyFreeSheaf Y.scheme)
    {T : Scheme.{0}} (i : T ⟶ Y.scheme) [IsClosedImmersion i] [IsFinite (i ≫ Y.toBase)]
    (F : T.Modules) [F.IsFinitePresentation] :
    sheafEuler Y E.obj ((pushforward i).obj F) =
      (E.rank (genericPoint Y.scheme) : ℤ) *
        eulerCharBelow ℂ Y.scheme ((pushforward i).obj F) (n+1) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : IsAffine T := isAffine_of_isAffineHom (i ≫ Y.toBase)
  have := (i ≫ Y.toBase).finite_maximalSpectrum_appTop
  let r := E.rank (genericPoint Y.scheme)
  let D : FiniteLocallyFreeSheaf.FixedRank Y.scheme r :=
    ⟨E.dual, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x ↦
      (finiteLocallyFree_rank_dual E x).trans (E.rank.apply_eq_of_preconnectedSpace _ _)⟩
  rw [bundle_sheafEuler]
  exact i.eulerCharBelow_tensor_pushforward ℂ D F (n+1)

/-- A finite closed subscheme pairs with a bundle as its length times the bundle rank. -/
theorem sheafEuler_bundle_finite (E : FiniteLocallyFreeSheaf Y.scheme)
    {T : Scheme.{0}} (i : T ⟶ Y.scheme) [IsClosedImmersion i] [IsFinite (i ≫ Y.toBase)] :
    sheafEuler Y E.obj ((pushforward i).obj (𝟙_ T.Modules)) =
      (E.rank (genericPoint Y.scheme) : ℤ) *
        ((i ≫ Y.toBase).finrank (IsLocalRing.closedPoint ℂ) : ℤ) := by
  let _ : T.Over (Spec (.of ℂ)) := ⟨i ≫ Y.toBase⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : IsFinite (T ↘ Spec (.of ℂ)) := inferInstanceAs (IsFinite (i ≫ Y.toBase))
  rw [sheafEuler_bundle_finite_pushforward]
  exact congrArg (fun a : ℤ ↦ (E.rank (genericPoint Y.scheme) : ℤ) * a)
    (i.eulerCharBelow_pushforward_structureSheaf ℂ (IsLocalRing.closedPoint ℂ) n)

/-- The Euler pairing of a vector bundle with the skyscraper at a rational point. -/
theorem sheafEuler_bundle_point (E : FiniteLocallyFreeSheaf Y.scheme)
    (i : Spec (.of ℂ) ⟶ Y.scheme) (hi : i ≫ Y.toBase = 𝟙 _) :
    sheafEuler Y E.obj ((pushforward i).obj (𝟙_ (Spec (.of ℂ)).Modules)) =
      (E.rank (genericPoint Y.scheme) : ℤ) := by
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : IsIso (i ≫ Y.toBase) := by rw [hi]; infer_instance
  rw [sheafEuler_bundle_finite Y E i, Scheme.Hom.finrank_eq_one_of_isIso]
  simp

end DKInequality