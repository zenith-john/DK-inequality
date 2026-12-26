module

public import DKInequality.ThreefoldSurfaceEulerTest
public import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import all DKInequality.ThreefoldSurfaceEulerGeneration
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The integral Euler pairing of a smooth projective curve. -/

open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DerivedCategory
open scoped ZeroObject

@[expose] public section
noncomputable section
namespace DKInequality.CurveEuler
open DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Scheme.{0}}

section Curve

variable (Y : SmoothProjectiveComplex 1) [HasDerivedCategory Y.scheme.Modules]
    (P : ObjectProperty (DerivedCategory Y.scheme.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
local notation "S" => singleFunctor Y.scheme.Modules 0

private theorem curve_divisor (hL : ∀ L : InvertibleSheaf Y.scheme, P ((S).obj L.obj))
    (i : X ⟶ Y.scheme) [IsClosedImmersion i] (hi : i.ker.IsEffectiveCartier)
    (L : InvertibleSheaf Y.scheme) :
    P ((S).obj ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  let A := (CoherentDerived.closedSequence i).map (tensorLeft E.obj)
  have hA : A.ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft E.obj (CoherentDerived.closedSequence_shortExact i)
  have h₁ : P ((S).obj A.X₁) := by
    change P ((S).obj (L.obj ⊗ i.ker.sheaf))
    rw [← hi.toInvertibleSheaf_obj]
    exact P.prop_of_iso ((S).mapIso (L.tensorProductObjIso hi.toInvertibleSheaf))
      (hL (L.tensorProduct hi.toInvertibleSheaf))
  have h₂ : P ((S).obj A.X₂) := P.prop_of_iso ((S).mapIso (ρ_ L.obj).symm) (hL L)
  exact P.prop_of_iso ((S).mapIso (CoherentDerived.tensorClosedIso i E))
    (P.ext_of_isTriangulatedClosed₃ _ hA.singleTriangle_distinguished h₁ h₂)

/-- A triangulated property on a smooth projective complex curve holds on
all coherent sheaves if it holds on line bundles. -/
theorem of_lines (hL : ∀ L : InvertibleSheaf Y.scheme, P ((S).obj L.obj))
    (M : Y.scheme.Modules) [M.IsFinitePresentation] : P ((S).obj M) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension 1 Y.toBase := Y.smoothDimension
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have := SmoothOfRelativeDimension.smooth 1 Y.toBase
  have : TauCeti.AlgebraicGeometry.IsRegular Y.scheme :=
    ⟨isRegularLocalRing_stalk_of_smooth Y.toBase⟩
  have hdim := coheight_le_of_relativeDimensionLE_of_field (d := 1) Y.toBase
  refine of_integral_subschemes P ?_ M
  intro x L
  let i := (pointIdeal x).subschemeι
  have hr : Set.range i = closure {x} := (pointIdeal x).range_subschemeι
  rcases lt_trichotomy (Order.coheight x) 1 with hx | hx | hx
  · have hx' : x = genericPoint Y.scheme :=
      TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
        (Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hx))
    have : Surjective i := by
      rw [surjective_iff, ← Set.range_eq_univ, hr, hx']
      exact (genericPoint_spec _).def
    have : IsIso i := isIso_of_isClosedImmersion_of_surjective _
    obtain ⟨e⟩ := iso_restrict i L.obj
    exact P.prop_of_iso ((S).mapIso e) (hL L)
  · have hi : i.ker.IsEffectiveCartier := by
      dsimp only [i]
      rw [ker_subschemeι]
      exact isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
        (fun y ↦ (hdim y).trans (by decide)) hx
    exact curve_divisor Y P hL i hi L
  · exact (hx.not_ge (by simpa using hdim x)).elim

end Curve

section LinearTest

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (A B R : C) (a b c d : ℤ)

/-- Linear relations involving the two Euler functionals attached to a fixed
object, the Euler characteristic and the numerical rank. -/
def test : ObjectProperty C := fun X ↦
  HomFinite k A X ∧ HomFinite k X A ∧ HomFinite k B X ∧ HomFinite k X R ∧
  a * homEuler k A X + b * homEuler k X A +
    c * homEuler k B X + d * homEuler k X R = 0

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
  linear_combination (n.negOnePow : ℤ) * he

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
    linear_combination e + e')

end LinearTest

variable (Y : SmoothProjectiveComplex 1)

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

local notation "S" => singleFunctor Y.scheme.Modules 0
local notation "O" => 𝟙_ Y.scheme.Modules

abbrev curveSky (j : Spec (.of ℂ) ⟶ Y.scheme) :=
  (pushforward j).obj (𝟙_ (Spec (.of ℂ)).Modules)

/-- Euler testing against a single skyscraper computes the generic rank even for
a sheaf with torsion. -/
theorem curve_rank_at_point (j : Spec (.of ℂ) ⟶ Y.scheme) (hj : j ≫ Y.toBase = 𝟙 _)
    (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y M (curveSky Y j) = (rank M : ℤ) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 1 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
  have h (E : FiniteLocallyFreeSheaf Y.scheme) :
      sheafEuler Y E.obj (curveSky Y j) = (rank E.obj : ℤ) := by
    rw [rank_bundle]
    exact sheafEuler_bundle_point Y E j hj
  refine bundle_resolution_induction ℂ (fun A ↦ sheafEuler Y A (curveSky Y j) = (rank A : ℤ))
    h ?_ 1 M (smooth_localProjectiveBound ℂ 1 M)
  intro A hA E p hp ih
  have hK : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := E.obj) p
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have he : sheafEuler Y E.obj (curveSky Y j) =
      sheafEuler Y (kernel p) (curveSky Y j) + sheafEuler Y A (curveSky Y j) :=
    sheafEuler_add_left Y (by decide) hs _
  have hr : rank E.obj = rank (kernel p) + rank A :=
    @rank_add Y.scheme _ (ShortComplex.mk _ _ (kernel.condition p)) hs hK E.property.2 hA
  rw [h E, hr, Nat.cast_add, ih] at he
  exact (add_left_cancel he).symm

/-- Integral relations among Euler pairings, characteristic and rank can be tested on lines. -/
theorem linear_test (M : Y.scheme.Modules) [M.IsFinitePresentation] (a b c d : ℤ)
    (hL : ∀ L : InvertibleSheaf Y.scheme,
      a * sheafEuler Y M L.obj + b * sheafEuler Y L.obj M +
      c * sheafEuler Y (O) L.obj + d * (rank L.obj : ℤ) = 0)
    (N : Y.scheme.Modules) [N.IsFinitePresentation] :
    a * sheafEuler Y M N + b * sheafEuler Y N M +
    c * sheafEuler Y (O) N + d * (rank N : ℤ) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 1 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : JacobsonSpace Y.scheme := LocallyOfFiniteType.jacobsonSpace Y.toBase
  obtain ⟨x,_,hc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Y.scheme))
    isOpen_univ.isLocallyClosed
  let i := pointOfClosedPoint Y.toBase x hc
  have hi : i ≫ Y.toBase = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let P := test ℂ ((S).obj M) ((S).obj (O)) ((S).obj (curveSky Y i)) a b c d
  have hiff (F : Y.scheme.Modules) [F.IsFinitePresentation] :
      P ((S).obj F) ↔
      a * sheafEuler Y M F + b * sheafEuler Y F M +
      c * sheafEuler Y (O) F + d * (rank F : ℤ) = 0 := by
    rw [← curve_rank_at_point Y i hi]
    exact ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨single_homFinite ℂ 1 (by decide) M F,
      single_homFinite ℂ 1 (by decide) F M, single_homFinite ℂ 1 (by decide) (O) F,
      single_homFinite ℂ 1 (by decide) F (curveSky Y i), h⟩⟩
  apply (hiff N).mp
  refine of_lines Y P ?_ N
  · intro L
    have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
    exact (hiff _).mpr (hL L)

/-- For the unit source the derived pairing equals the cohomological
Euler characteristic through degree one. -/
theorem unit_value (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y (O) M = eulerCharBelow ℂ Y.scheme M 2 := by
  let L : InvertibleSheaf Y.scheme := ⟨(O), inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  have e : E.dual.obj ≅ (O) := (λ_ E.dual.obj).symm ≪≫ L.evaluationDualIsoSheaf
  exact (bundle_sheafEuler Y E M).trans
    (eulerCharBelow_congr ℂ ((tensorRight M).mapIso e ≪≫ λ_ M) _)

theorem lines (L K : InvertibleSheaf Y.scheme) :
    sheafEuler Y L.obj K.obj = sheafEuler Y (O) K.obj -
      sheafEuler Y (O) L.obj + sheafEuler Y (O) (O) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension 1 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : SheafOfModules.isInvertible Y.scheme K.obj := K.property
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  have hE : E.dual.obj = L.dual.obj := by
    rw [InvertibleSheaf.dual_obj, FiniteLocallyFreeSheaf.dual_obj]
    rfl
  have h : sheafEuler Y L.obj K.obj =
      eulerCharBelow ℂ Y.scheme (L.dual.tensorProduct K).obj 2 := by
    refine (bundle_sheafEuler Y E K.obj).trans ?_
    rw [hE]
    exact eulerCharBelow_congr ℂ (L.dual.tensorProductObjIso K).symm 2
  have he := LineBundleClass.eulerDegree_mul_of_smooth ℂ (LineBundleClass.mk L)
    (LineBundleClass.mk (L.dual.tensorProduct K))
  have heq : LineBundleClass.mk L * LineBundleClass.mk (L.dual.tensorProduct K) =
      LineBundleClass.mk K := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, ← mul_assoc,
      mul_inv_cancel, one_mul]
  rw [heq, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def,
    eulerCharBelow_congr ℂ (InvertibleSheaf.trivialObjIsoUnit _)] at he
  rw [h, unit_value, unit_value, unit_value]
  omega

theorem pairing_line (M : Y.scheme.Modules) [M.IsFinitePresentation]
    (K : InvertibleSheaf Y.scheme) :
    sheafEuler Y M K.obj = (rank M : ℤ) * sheafEuler Y (O) K.obj -
      sheafEuler Y (O) M + (rank M : ℤ) * sheafEuler Y (O) (O) := by
  have : SheafOfModules.isInvertible Y.scheme K.obj := K.property
  suffices he : (0 : ℤ) * sheafEuler Y K.obj M + 1 * sheafEuler Y M K.obj +
      1 * sheafEuler Y (O) M +
      (-(sheafEuler Y (O) (O) + sheafEuler Y (O) K.obj)) * (rank M : ℤ) = 0 by
    linear_combination he
  refine linear_test Y K.obj _ _ _ _ ?_ M
  intro L
  rw [rank_line, Nat.cast_one, lines Y L K]
  ring

/-- The integral formula for all coherent sheaves on the curve. -/
theorem pairing (M N : Y.scheme.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    sheafEuler Y M N =
      (rank M : ℤ) * sheafEuler Y (O) N -
      sheafEuler Y (O) M * (rank N : ℤ) +
      (rank M : ℤ) * (rank N : ℤ) * sheafEuler Y (O) (O) := by
  suffices he : (1 : ℤ) * sheafEuler Y M N + 0 * sheafEuler Y N M +
      (-(rank M : ℤ)) * sheafEuler Y (O) N +
      (sheafEuler Y (O) M - (rank M : ℤ) * sheafEuler Y (O) (O)) * (rank N : ℤ) = 0 by
    linear_combination he
  refine linear_test Y M _ _ _ _ ?_ N
  intro K
  rw [rank_line, Nat.cast_one, pairing_line Y M K]
  ring

theorem pairing_bundle (E F : FiniteLocallyFreeSheaf Y.scheme) :
    let r := (E.rank (genericPoint Y.scheme) : ℤ)
    let s := (F.rank (genericPoint Y.scheme) : ℤ)
    sheafEuler Y E.obj F.obj =
      r * eulerCharBelow ℂ Y.scheme F.obj 2 - eulerCharBelow ℂ Y.scheme E.obj 2 * s +
      r * s * eulerCharBelow ℂ Y.scheme (O) 2 := by
  have h := pairing Y E.obj F.obj
  rw [rank_bundle, rank_bundle, unit_value, unit_value, unit_value] at h
  exact h

end DKInequality.CurveEuler
