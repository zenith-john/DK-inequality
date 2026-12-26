module

public import DKInequality.ThreefoldSurfaceEulerGeneration
public import DKInequality.ThreefoldPointRank
public import DKInequality.PointEuler
public import DKInequality.EulerDevissage
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A linear test on both Euler arguments is triangulated. On a smooth
surface this reduces numerical congruences to line bundles and points. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DerivedCategory
open scoped ZeroObject

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "𝔽" => ZMod 3

section LinearTest

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (A B R : C) (a b c d : 𝔽)

/-- Linear relations involving the two Euler functionals attached to a fixed
object, the Euler characteristic and the numerical rank. -/
def test : ObjectProperty C := fun X ↦
  HomFinite k A X ∧ HomFinite k X A ∧ HomFinite k B X ∧ HomFinite k X R ∧
  a * (homEuler k A X : 𝔽) + b * (homEuler k X A : 𝔽) +
    c * (homEuler k B X : 𝔽) + d * (homEuler k X R : 𝔽) = 0

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
private theorem test_reindex {X Y : C} (h : test k A B R a b c d X) (n : ℤ)
    (e : ∀ (T : C) (i : ℤ), (T ⟶ X⟦i+n⟧) ≃ₗ[k] (T ⟶ Y⟦i⟧))
    (f : ∀ (T : C) (i : ℤ), (X ⟶ T⟦i + -n⟧) ≃ₗ[k] (Y ⟶ T⟦i⟧)) :
    test k A B R a b c d Y := by
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := h
  obtain ⟨h₁',e₁⟩ := h₁.reindex n (e A)
  obtain ⟨h₂',e₂⟩ := h₂.reindex (-n) (f A)
  obtain ⟨h₃',e₃⟩ := h₃.reindex n (e B)
  obtain ⟨h₄',e₄⟩ := h₄.reindex (-n) (f R)
  refine ⟨h₁', h₂', h₃', h₄', ?_⟩
  rw [e₁,e₂,e₃,e₄,Int.negOnePow_neg]
  simp only [Int.cast_mul]
  linear_combination ((n.negOnePow : ℤ) : 𝔽) * he

instance : (test k A B R a b c d).IsClosedUnderIsomorphisms where
  of_iso e h := test_reindex k A B R a b c d h 0
    (fun _ i ↦ Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd C i 0).app _ ≪≫
      (shiftFunctorZero C ℤ).app _ ≪≫ (shiftFunctor C i).mapIso e))
    (fun T i ↦ by
      rw [neg_zero]
      exact Linear.homCongr k e ((shiftFunctorAdd' C 0 i (i+0) (add_comm _ _)).app T ≪≫
        (shiftFunctor C i).mapIso ((shiftFunctorZero C ℤ).app T)))

variable [HasZeroObject C] [Pretriangulated C]

instance : (test k A B R a b c d).IsTriangulated where
  exists_zero := by
    have hz (T : C) : DivisiblePair k 1 T 0 := DivisiblePair.of_vanish fun i ↦
      ⟨fun x y ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt x y⟩
    have hz' (T : C) : DivisiblePair k 1 0 T := DivisiblePair.of_vanish fun _ ↦
      ⟨fun x y ↦ (isZero_zero C).eq_of_src x y⟩
    refine ⟨0, isZero_zero _, (hz A).1, (hz' A).1, (hz B).1, (hz' R).1, ?_⟩
    have ht (T : C) (i : ℤ) : Subsingleton (T ⟶ (0 : C)⟦i⟧) :=
      ⟨fun x y ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt x y⟩
    simp [homEuler, Module.finrank_zero_of_subsingleton]
  isStableUnderShiftBy n := ⟨fun X h ↦ test_reindex k A B R a b c d h n
    (fun _ i ↦ Linear.homCongr k (Iso.refl _)
      ((shiftFunctorAdd' C n i (i+n) (add_comm _ _)).app X))
    (fun T i ↦ (shiftBoth k X _ n).trans (Linear.homCongr k (Iso.refl _)
      ((shiftFunctorAdd' C (i + -n) n i (by omega)).symm.app T)))⟩
  toIsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    obtain ⟨f₁,f₂,f₃,f₄,e⟩ := h₁
    obtain ⟨g₁,g₂,g₃,g₄,e'⟩ := h₃
    obtain ⟨h₁,e₁⟩ := homEuler_triangle_right k T hT A f₁ g₁
    obtain ⟨h₂,e₂⟩ := homEuler_triangle_left k T hT A f₂ g₂
    obtain ⟨h₃,e₃⟩ := homEuler_triangle_right k T hT B f₃ g₃
    obtain ⟨h₄,e₄⟩ := homEuler_triangle_left k T hT R f₄ g₄
    refine ⟨h₁,h₂,h₃,h₄,?_⟩
    rw [e₁,e₂,e₃,e₄]
    simp only [Int.cast_add]
    linear_combination e + e')

end LinearTest

variable (Y : SmoothProjectiveComplex 2)

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

local notation "S" => singleFunctor Y.scheme.Modules 0
local notation "O" => 𝟙_ Y.scheme.Modules

abbrev sky (j : Spec (.of ℂ) ⟶ Y.scheme) :=
  (pushforward j).obj (𝟙_ (Spec (.of ℂ)).Modules)

/-- Euler testing against a single skyscraper computes the generic rank even for
a sheaf with torsion. -/
theorem rank_at_point (j : Spec (.of ℂ) ⟶ Y.scheme) (hj : j ≫ Y.toBase = 𝟙 _)
    (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y M (sky Y j) = (rank M : ℤ) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 2 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
  have h (E : FiniteLocallyFreeSheaf Y.scheme) :
      sheafEuler Y E.obj (sky Y j) = (rank E.obj : ℤ) := by
    rw [rank_bundle]
    exact sheafEuler_bundle_point Y E j hj
  refine bundle_resolution_induction ℂ (fun A ↦ sheafEuler Y A (sky Y j) = (rank A : ℤ))
    h ?_ 2 M (smooth_localProjectiveBound ℂ 2 M)
  intro A hA E p hp ih
  have hK : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := E.obj) p
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have he : sheafEuler Y E.obj (sky Y j) =
      sheafEuler Y (kernel p) (sky Y j) + sheafEuler Y A (sky Y j) :=
    sheafEuler_add_left Y (by decide) hs _
  have hr : rank E.obj = rank (kernel p) + rank A :=
    @rank_add Y.scheme _ (ShortComplex.mk _ _ (kernel.condition p)) hs hK E.property.2 hA
  rw [h E, hr, Nat.cast_add, ih] at he
  exact (add_left_cancel he).symm

/-- The rank and self-pairing of a rational skyscraper vanish. -/
theorem rank_sky (j : Spec (.of ℂ) ⟶ Y.scheme) (hj : j ≫ Y.toBase = 𝟙 _) :
    rank (sky Y j) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
  have hd : SmoothOfRelativeDimension 0 (j ≫ Y.toBase) := by rw [hj]; infer_instance
  have he : sheafEuler Y (sky Y j) (sky Y j) = 0 :=
    point_ambientEuler_zero Y j (by decide) hd _ _
  rw [rank_at_point Y j hj] at he
  exact_mod_cast he

/-- A linear congruence in Euler pairings with a fixed sheaf, Euler characteristic
and rank is determined by its line and point tests. -/
theorem linear_test (M : Y.scheme.Modules) [M.IsFinitePresentation] (a b c d : 𝔽)
    (hL : ∀ L : InvertibleSheaf Y.scheme,
      a * (sheafEuler Y M L.obj : 𝔽) + b * (sheafEuler Y L.obj M : 𝔽) +
      c * (sheafEuler Y (O) L.obj : 𝔽) + d * (rank L.obj : 𝔽) = 0)
    (hpt : ∀ j : Spec (.of ℂ) ⟶ Y.scheme, j ≫ Y.toBase = 𝟙 _ →
      a * (sheafEuler Y M (sky Y j) : 𝔽) + b * (sheafEuler Y (sky Y j) M : 𝔽) +
      c * (sheafEuler Y (O) (sky Y j) : 𝔽) + d * (rank (sky Y j) : 𝔽) = 0)
    (N : Y.scheme.Modules) [N.IsFinitePresentation] :
    a * (sheafEuler Y M N : 𝔽) + b * (sheafEuler Y N M : 𝔽) +
    c * (sheafEuler Y (O) N : 𝔽) + d * (rank N : 𝔽) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 2 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : JacobsonSpace Y.scheme := LocallyOfFiniteType.jacobsonSpace Y.toBase
  obtain ⟨x,_,hc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Y.scheme))
    isOpen_univ.isLocallyClosed
  let i := pointOfClosedPoint Y.toBase x hc
  have hi : i ≫ Y.toBase = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let P := test ℂ ((S).obj M) ((S).obj (O)) ((S).obj (sky Y i)) a b c d
  have hiff (F : Y.scheme.Modules) [F.IsFinitePresentation] :
      P ((S).obj F) ↔
      a * (sheafEuler Y M F : 𝔽) + b * (sheafEuler Y F M : 𝔽) +
      c * (sheafEuler Y (O) F : 𝔽) + d * (rank F : 𝔽) = 0 := by
    rw [← Int.cast_natCast, ← rank_at_point Y i hi]
    exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨single_homFinite ℂ 2 (by decide) M F,
      single_homFinite ℂ 2 (by decide) F M, single_homFinite ℂ 2 (by decide) (O) F,
      single_homFinite ℂ 2 (by decide) F (sky Y i), h⟩⟩
  apply (hiff N).mp
  refine of_lines_and_points Y P ?_ ?_ N
  · intro L
    have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
    exact (hiff _).mpr (hL L)
  · intro j hj
    have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
    exact (hiff _).mpr (hpt j hj)

end DKInequality.SurfaceEuler
