module

public import DKInequality.ThreefoldSurfaceEulerDifference
public import DKInequality.ThreefoldSurfaceEulerPoint
public import DKInequality.ThreefoldProjective
import Mathlib.Tactic.Ring

/-! The Euler criterion for a smooth member of the system |3H|. For a line
on the ambient variety, restriction is calculated by subtracting its twist
by the ideal. This is a third finite difference modulo three, so the
restriction index is independent of the line bundle. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "𝔽" => ZMod 3

namespace Ambient

variable (Y : SmoothProjectiveComplex 3) (S : SmoothProjectiveComplex 2)
    (i : S.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hi : i ≫ Y.toBase = S.toBase)

local notation "O" => 𝟙_ Y.scheme.Modules
local notation "P" => 𝟙_ S.scheme.Modules

theorem unit_euler (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y (O) M = eulerCharBelow ℂ Y.scheme M 4 := by
  let L : Line Y := ⟨(O), inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  have e : E.dual.obj ≅ (O) := (λ_ E.dual.obj).symm ≪≫ L.evaluationDualIsoSheaf
  exact (bundle_sheafEuler Y E M).trans
    (eulerCharBelow_congr ℂ ((tensorRight M).mapIso e ≪≫ λ_ M) _)

include hi in
theorem push_value (M : S.scheme.Modules) [M.IsFinitePresentation] :
    value₀ Y (values Y ((pushforward i).obj M)) =
      (eulerCharBelow ℂ S.scheme M 3 : 𝔽) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  let L : Line Y := ⟨(O), inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  rw [value₀_eq, ← unit_euler, ← unit_value]
  exact congrArg Int.cast ((sheafEuler_restrict Y S i hi E M).trans
    (sheafEuler_iso_left S (pullbackObjUnitIso i) M))

variable (I : Line Y) (hI : I.obj ≅ i.ker.sheaf)

include hI in
private theorem restrict_sequence (L : Line Y) :
    CartierRestriction.Extension (I.obj ⊗ L.obj) L.obj
      ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj)) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  let A := (CoherentDerived.closedSequence i).map (tensorLeft E.obj)
  have hA : A.ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft E.obj (CoherentDerived.closedSequence_shortExact i)
  have h : CartierRestriction.Extension A.X₁ A.X₂ A.X₃ := ⟨A.f, A.g, A.zero, hA⟩
  exact h.transport ((tensorLeft L.obj).mapIso hI.symm ≪≫ β_ L.obj I.obj)
    (ρ_ L.obj) (CoherentDerived.tensorClosedIso i E)

include hi hI in
/-- The index of a restricted line is the difference of the two ambient
indices in its ideal sequence. -/
theorem restrict_value (L : Line Y) :
    (eulerCharBelow ℂ S.scheme ((Scheme.Modules.pullback i).obj L.obj) 3 : 𝔽) =
      (eulerCharBelow ℂ Y.scheme L.obj 4 : 𝔽) -
      (eulerCharBelow ℂ Y.scheme (I.obj ⊗ L.obj) 4 : 𝔽) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : SheafOfModules.isInvertible Y.scheme I.obj := I.property
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  have : (I.obj ⊗ L.obj).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := Y.scheme.sheaf)
      (M := I.obj) (N := L.obj)
  have h := congrArg (value₀ Y) (values_add Y (restrict_sequence Y S i I hI L))
  rw [map_add, value₀_eq Y L.obj, value₀_eq Y (I.obj ⊗ L.obj), push_value Y S i hi] at h
  rw [h, add_sub_cancel_left]

variable (H : Line Y) (h3 : LineBundleClass.mk I = LineBundleClass.mk H ^ 3)

include hi hI h3 in
theorem restricted_constant (L : Line Y) :
    (eulerCharBelow ℂ S.scheme ((Scheme.Modules.pullback i).obj L.obj) 3 : 𝔽) =
      (eulerCharBelow ℂ S.scheme (P) 3 : 𝔽) := by
  let K : Line Y := ⟨(O), inferInstance⟩
  rw [restrict_value Y S i hi I hI L, cubic_index Y H I h3 L K,
    ← restrict_value Y S i hi I hI K]
  exact congrArg Int.cast (eulerCharBelow_congr ℂ (pullbackObjUnitIso i) 3)

include hi hI h3 in
/-- Surjectivity on Picard groups makes the line index constant on a smooth
surface whose ideal line bundle is a cube. -/
theorem constant_of_restriction
    (hNL : Function.Surjective (LineBundleClass.pullback i))
    (L : InvertibleSheaf S.scheme) :
    (eulerCharBelow ℂ S.scheme L.obj 3 : 𝔽) = (eulerCharBelow ℂ S.scheme (P) 3 : 𝔽) := by
  obtain ⟨a,ha⟩ := hNL (LineBundleClass.mk L)
  obtain ⟨K,rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk] at ha
  rw [← InvertibleSheaf.eulerCharBelow_eq_of_mk_eq ℂ ha, InvertibleSheaf.pullback_obj_obj]
  exact restricted_constant Y S i hi I hI H h3 K

end Ambient

/-- The explicit ambient abelian threefold. -/
def abelian : SmoothProjectiveComplex 3 where
  scheme := threefoldAbelianBase.toScheme
  toBase := threefoldAbelianBase.toOver.hom
  integral := inferInstance
  smoothDimension := inferInstance
  projective := threefoldAbelianBase_projective

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]

/-- The surface occurring in the threefold construction. -/
def surface : SmoothProjectiveComplex 2 where
  scheme := threefoldSurface σ
  toBase := threefoldSurfaceToComplex σ
  integral := inferInstance
  smoothDimension := inferInstance
  projective := threefoldSurface_projective σ

/-- The only Picard input is the Noether–Lefschetz restriction assertion. -/
theorem constant_of_noetherLefschetz (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ))) :
    ∀ L : InvertibleSheaf (surface σ).scheme,
      (eulerCharBelow ℂ (surface σ).scheme L.obj 3 : 𝔽) =
        (eulerCharBelow ℂ (surface σ).scheme (𝟙_ (surface σ).scheme.Modules) 3 : 𝔽) := by
  obtain ⟨hI,h3⟩ := threefoldSurface_cartier σ hσ
  have e : hI.toInvertibleSheaf.obj ≅ (threefoldSurfaceInclusion σ).ker.sheaf := by
    rw [hI.toInvertibleSheaf_obj, threefoldSurfaceInclusion,
      Scheme.IdealSheafData.ker_subschemeι]
  refine Ambient.constant_of_restriction abelian (surface σ) (threefoldSurfaceInclusion σ)
    rfl hI.toInvertibleSheaf e threefoldHyperplane.dual ?_ hNL
  rw [← LineBundleClass.inv_mk, inv_pow]
  exact h3

local notation "S" => surface σ
local notation "O" => 𝟙_ (Scheme.Modules (threefoldSurface σ))

theorem lineTest_of_noetherLefschetz (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ))) :
    LineTest (S) :=
  lineTest_of_constant_value (S) (constant_of_noetherLefschetz σ hσ hNL)

/-- The integral intersection divisibility in the explicit example, with
the intersection form on Picard classes from TauCeti. -/
theorem intersection_of_noetherLefschetz (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)))
    (a b : LineBundleClass (threefoldSurface σ)) :
    3 ∣ Chow.classIntersectionNumber ℂ (surface σ).scheme a b := by
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨K,rfl⟩ := LineBundleClass.mk_surjective b
  rw [Chow.classIntersectionNumber_mk_mk]
  have h := constant_of_noetherLefschetz σ hσ hNL
  have hz : (Chow.intersectionNumber ℂ (surface σ).scheme L K : 𝔽) = 0 := by
    rw [Chow.intersectionNumber_def, Int.cast_add, Int.cast_sub, Int.cast_sub,
      h, h L.dual, h K.dual, h (L.dual.tensorProduct K.dual)]
    ring
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz

/-- The surface Euler formula modulo three for the actual example,
including torsion sheaves. -/
theorem pairing_of_noetherLefschetz (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)))
    (M N : (threefoldSurface σ).Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (sheafEuler (S) M N : 𝔽) =
      (rank M : 𝔽) * (sheafEuler (S) (O) N : 𝔽) +
      (sheafEuler (S) (O) M : 𝔽) * (rank N : 𝔽) -
      (rank M : 𝔽) * (rank N : 𝔽) * (sheafEuler (S) (O) (O) : 𝔽) :=
  pairing_of_lines (S) (lineTest_of_noetherLefschetz σ hσ hNL) M N

/-- The same formula in the rank notation for vector bundles. -/
theorem pairing_bundle_of_noetherLefschetz (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)))
    (E F : FiniteLocallyFreeSheaf (threefoldSurface σ)) :
    let r := (E.rank (genericPoint (threefoldSurface σ)) : 𝔽)
    let s := (F.rank (genericPoint (threefoldSurface σ)) : 𝔽)
    (sheafEuler (S) E.obj F.obj : 𝔽) =
      r * (sheafEuler (S) (O) F.obj : 𝔽) + (sheafEuler (S) (O) E.obj : 𝔽) * s -
      r * s * (sheafEuler (S) (O) (O) : 𝔽) :=
  pairing_bundle (S) (lineTest_of_noetherLefschetz σ hσ hNL) (pointTest (S)) E F

end DKInequality.SurfaceEuler
