module

public import DKInequality.ThreefoldCrossEulerCurve
public import DKInequality.ThreefoldCrossEulerSurface
public import DKInequality.ThreefoldProjEulerTwist
import all DKInequality.ThreefoldTarget
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import Mathlib.Tactic.Ring

/-! The off-diagonal Euler block of the projective bundle in the threefold example. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "B" => threefoldBlownUpBase o
local notation "D" => threefoldExceptional o
local notation "X" => SurfaceEuler.blownUp σ o
local notation "C" => SurfaceEuler.exceptional σ o
local notation "i" => threefoldExceptionalι o
local notation "P" => Scheme.Modules.pullback (i)
local notation "Q" => FiniteLocallyFreeSheaf.pullback (i)
local notation "I" => threefoldExceptionalIdealLine o
local notation "O" => 𝟙_ (B).Modules
local notation "V₀" => (⟨_, hV⟩ : FiniteLocallyFreeSheaf (B))

namespace CrossEuler

omit [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
private theorem restriction_iso :
    Nonempty ((P).obj ((I).tensorPow m).obj ≅ (threefoldExceptionalTwist o m).obj) := by
  rw [← InvertibleSheaf.pullback_obj_obj, ← LineBundleClass.mk_eq_mk_iff,
    ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_mk, threefoldExceptionalTwist_def, LineBundleClass.mk_tensorPow]
  rfl

/-- The structure sheaf of the exceptional line has Euler characteristic one. -/
private theorem unit_curve :
    letI : (D).Over (Spec (.of ℂ)) := ⟨threefoldExceptionalProjection o⟩
    eulerCharBelow ℂ (D) (𝟙_ (D).Modules) 2 = 1 := by
  let _ : (D).Over (Spec (.of ℂ)) := ⟨threefoldExceptionalProjection o⟩
  have h := threefoldExceptionalTwist_euler o 0
  rw [threefoldExceptionalTwist_def, InvertibleSheaf.tensorPow_zero, Nat.cast_zero, zero_add,
    eulerCharBelow_congr ℂ (InvertibleSheaf.trivialObjIsoUnit _)] at h
  exact h

/-- The first-argument Euler test against the actual quotient in the elementary transform. -/
theorem quotient (M : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    sheafEuler (X) (threefoldExceptionalQuotient o (threefoldExceptionalTwist o m)) M.obj =
      threefoldExceptionalCoefficient o M +
        (m : ℤ) * (M.rank (genericPoint (B)) : ℤ) := by
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  have : IsIntegral (D) := (C).integral
  let _ : (D).Over (Spec (.of ℂ)) := ⟨threefoldExceptionalProjection o⟩
  have hI : (I).obj ≅ (i).ker.sheaf := by
    rw [threefoldExceptionalι, Scheme.IdealSheafData.ker_subschemeι, threefoldExceptionalIdealLine,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  obtain ⟨e⟩ := restriction_iso σ o m
  have hL : ((I).tensorPow m).tensorProduct (I) = (I).tensorPow (m + 1) := by
    rw [InvertibleSheaf.tensorPow_succ]
  obtain ⟨e'⟩ := restriction_iso σ o (m + 1)
  have h : sheafEuler (X) (threefoldExceptionalQuotient o (threefoldExceptionalTwist o m)) M.obj =
      -sheafEuler (C) (threefoldExceptionalTwist o (m+1)).obj ((P).obj M.obj) := by
    refine (sheafEuler_iso_left (X) ((pushforward (i)).mapIso e.symm) _).trans ?_
    rw [divisor_left (X) (C) (i) (threefoldExceptionalToField_eq_projection o)
      (I) hI ((I).tensorPow m) M, hL, sheafEuler_iso_left (C) e']
  have : SheafOfModules.isInvertible (D) (threefoldExceptionalTwist o (m+1)).obj :=
    (threefoldExceptionalTwist o (m+1)).property
  have h' := CurveEuler.pairing (C) (threefoldExceptionalTwist o (m+1)).obj ((Q).obj M).obj
  rw [SurfaceEuler.rank_line, Nat.cast_one, SurfaceEuler.rank_bundle,
    FiniteLocallyFreeSheaf.rank_pullback_apply, M.rank.apply_eq_of_preconnectedSpace _
      (genericPoint (B)), CurveEuler.unit_value, CurveEuler.unit_value,
    CurveEuler.unit_value, FiniteLocallyFreeSheaf.pullback_obj_obj] at h'
  rw [threefoldExceptionalTwist_euler, unit_curve σ o] at h'
  rw [h, h', threefoldExceptionalCoefficient, Nat.cast_add, Nat.cast_one]
  ring

include hab in
/-- Pairing with the defining elementary transformation reduces to a single
integer coefficient of the restricted bundle. -/
theorem elementary (M : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    threefoldBaseEuler o (M.obj ⊗ (FiniteLocallyFreeSheaf.dual (V₀)).obj) =
      2 * threefoldBaseEuler o M.obj - threefoldExceptionalCoefficient o M -
        (m : ℤ) * (M.rank (genericPoint (B)) : ℤ) := by
  let _ : (B).Over (Spec (.of ℂ)) := ⟨(X).toBase⟩
  have : (B).IsProjectiveOver ℂ := (X).projective
  have : IsProper (X).toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian (X).toBase
  have : SheafOfModules.isInvertible (D) (threefoldExceptionalTwist o m).obj :=
    (threefoldExceptionalTwist o m).property
  let V : FiniteLocallyFreeSheaf (B) := ⟨_, hV⟩
  have : (kernel (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)).IsFinitePresentation :=
    threefoldElementaryKernel_isFinitePresentation o (threefoldExceptionalTwist o m) a b
  have h : sheafEuler (X) ((O) ⊞ (O)) M.obj =
      sheafEuler (X) V.obj M.obj +
      sheafEuler (X) (threefoldExceptionalQuotient o (threefoldExceptionalTwist o m)) M.obj :=
    sheafEuler_add_left (X) (by decide)
      (threefoldElementaryKernel_shortExact o (threefoldExceptionalTwist o m) a b hab) M.obj
  rw [free_pair (X), SurfaceEuler.unit_value, bundle_sheafEuler (X) V,
    eulerCharBelow_congr ℂ (β_ V.dual.obj M.obj), quotient σ o m] at h
  change 2 * threefoldBaseEuler o M.obj =
    threefoldBaseEuler o (M.obj ⊗ V.dual.obj) + _ at h
  change threefoldBaseEuler o (M.obj ⊗ V.dual.obj) = _
  omega

/-- The exceptional coefficient of the internal Hom of two bundles. -/
theorem coefficient_hom (E F : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    threefoldExceptionalCoefficient o (E.dual ⊗ F) =
      (E.rank (genericPoint (B)) : ℤ) * threefoldExceptionalCoefficient o F -
      threefoldExceptionalCoefficient o E * (F.rank (genericPoint (B)) : ℤ) := by
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  let _ : (D).Over (Spec (.of ℂ)) := ⟨threefoldExceptionalProjection o⟩
  have : E.dual.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (B)).obj E.dual).property
  let d : (P).obj E.dual.obj ≅ ((Q).obj E).dual.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (i) E.dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (D)).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (i) E)
  let e : (P).obj (E.dual ⊗ F).obj ≅ ((Q).obj E).dual.obj ⊗ ((Q).obj F).obj :=
    (pullbackTensorLeftIso (i) E.dual.obj).app F.obj ≪≫ (tensorRight _).mapIso d ≪≫
      (tensorLeft _).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (i) F).symm)
  have h := CurveEuler.pairing_bundle (C) ((Q).obj E) ((Q).obj F)
  dsimp only at h
  rw [bundle_sheafEuler, ← eulerCharBelow_congr ℂ e, unit_curve σ o,
    FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_pullback_apply,
    E.rank.apply_eq_of_preconnectedSpace _ (genericPoint (B)),
    F.rank.apply_eq_of_preconnectedSpace _ (genericPoint (B)),
    FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  unfold threefoldExceptionalCoefficient
  rw [FiniteLocallyFreeSheaf.rank_tensor_apply, finiteLocallyFree_rank_dual, Nat.cast_mul, h]
  ring

end CrossEuler

include hab in
/-- The off-diagonal Euler block on the actual base of the threefold projective bundle. -/
theorem threefoldCrossEuler (E F : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    let r := (E.rank (genericPoint (B)) : ℤ)
    let s := (F.rank (genericPoint (B)) : ℤ)
    threefoldBaseEuler o ((E.dual ⊗ F).obj ⊗ (FiniteLocallyFreeSheaf.dual (V₀)).obj) =
      2 * threefoldBaseEuler o (E.dual ⊗ F).obj + threefoldExceptionalCoefficient o E * s -
        r * threefoldExceptionalCoefficient o F - (m : ℤ) * r * s := by
  dsimp only
  rw [CrossEuler.elementary σ o m a b hV hab, CrossEuler.coefficient_hom σ o,
    FiniteLocallyFreeSheaf.rank_tensor_apply, finiteLocallyFree_rank_dual, Nat.cast_mul]
  ring

include hab in
/-- Reduction of the off-diagonal formula in the coefficient ring of the obstruction. -/
theorem threefoldCrossEuler_mod_three (E F : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    let r := (E.rank (genericPoint (B)) : ZMod 3)
    let s := (F.rank (genericPoint (B)) : ZMod 3)
    (threefoldBaseEuler o ((E.dual ⊗ F).obj ⊗ (FiniteLocallyFreeSheaf.dual (V₀)).obj) : ZMod 3) =
      2 * (threefoldBaseEuler o (E.dual ⊗ F).obj : ZMod 3) +
        (threefoldExceptionalCoefficient o E : ZMod 3) * s -
        r * (threefoldExceptionalCoefficient o F : ZMod 3) - (m : ZMod 3) * r * s := by
  dsimp only
  rw [threefoldCrossEuler σ o m a b hV hab]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

end DKInequality
