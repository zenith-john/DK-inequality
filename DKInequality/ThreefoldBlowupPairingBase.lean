module

public import DKInequality.ThreefoldSurfaceEulerRestriction
public import DKInequality.ThreefoldBlowupEuler
public import DKInequality.ThreefoldFirstResolutionGeometry
import all DKInequality.ThreefoldTarget

/-! Geometry and numerical coordinates for the point blowup in the threefold example. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

section Coefficient
variable {S : Scheme.{0}} {p : S ⟶ Spec (.of ℂ)} (o : ThreefoldRationalPoint p)
    [IsIntegral S] [SmoothOfRelativeDimension 2 p]

local notation "B" => threefoldBlownUpBase o
local notation "D" => threefoldExceptional o
local notation "j" => threefoldExceptionalι o

/-- The coefficient of the exceptional divisor, equal to minus the degree
of the restricted vector bundle on the exceptional projective line. -/
def threefoldExceptionalCoefficient (E : FiniteLocallyFreeSheaf (B)) : ℤ :=
  letI : IsIntegral (B) := threefoldBlownUpBase_integral o
  letI : (D).Over (Spec (.of ℂ)) := ⟨threefoldExceptionalProjection o⟩
  (E.rank (genericPoint (B)) : ℤ) -
    eulerCharBelow ℂ (D) ((Scheme.Modules.pullback (j)).obj E.obj) 2

omit [IsIntegral S] [SmoothOfRelativeDimension 2 p] in
theorem threefoldExceptional_over_point :
    (j) ≫ threefoldBaseBlowupMap o = threefoldExceptionalProjection o ≫ o.left := by
  rw [← threefoldExceptionalFiberIso_hom_fst, Category.assoc, pullback.condition]
  exact (Category.assoc _ _ _).symm

omit [IsIntegral S] [SmoothOfRelativeDimension 2 p] in
theorem threefoldExceptionalToField_eq_projection :
    threefoldExceptionalToField o = threefoldExceptionalProjection o := by
  change (j) ≫ threefoldBaseBlowupMap o ≫ p = _
  rw [← Category.assoc, threefoldExceptional_over_point, Category.assoc,
    show o.left ≫ p = 𝟙 (Spec (.of ℂ)) from o.w, Category.comp_id]

end Coefficient

namespace SurfaceEuler

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "B" => threefoldBlownUpBase o
local notation "D" => threefoldExceptional o
local notation "j" => threefoldExceptionalι o
local notation "g" => threefoldBaseBlowupMap o
local notation "π" => threefoldExceptionalProjection o

/-- The smooth projective surface obtained by blowing up the point o. -/
abbrev blownUp : SmoothProjectiveComplex 2 where
  scheme := B
  toBase := g ≫ threefoldSurfaceToComplex σ
  integral := threefoldBlownUpBase_integral o
  smoothDimension := threefoldBaseBlowup_smooth o
  projective := blowup_projective (threefoldSurfaceToComplex σ)
    (threefoldSurface_projective σ) (threefoldPointIdeal o)

/-- The exceptional curve with its actual projection to the chosen point. -/
abbrev exceptional : SmoothProjectiveComplex 1 where
  scheme := D
  toBase := π
  integral := by
    obtain ⟨e,_,_⟩ := threefoldExceptional_projectiveLine_conormal o
    exact IsIntegral.of_isIso e.hom
  smoothDimension := by
    rw [← threefoldExceptionalToField_eq_projection]
    exact threefoldExceptional_smooth o
  projective := by
    let _ : (B).Over (Spec (.of ℂ)) := ⟨g ≫ threefoldSurfaceToComplex σ⟩
    let _ : (D).Over (Spec (.of ℂ)) := ⟨π⟩
    have : (B).IsProjectiveOver ℂ := (blownUp σ o).projective
    have : (j).IsOver (Spec (.of ℂ)) := ⟨threefoldExceptionalToField_eq_projection o⟩
    exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ (j)

namespace Blowup

/-- Euler characteristic of bundles pulled back from the surface. -/
theorem pull_value (E : FiniteLocallyFreeSheaf (threefoldSurface σ)) :
    sheafEuler (blownUp σ o) (𝟙_ (B).Modules) ((Scheme.Modules.pullback (g)).obj E.obj) =
    sheafEuler (surface σ) (𝟙_ (threefoldSurface σ).Modules) E.obj := by
  exact (unit_value (blownUp σ o) _).trans ((threefoldSurface_blownUp_euler σ o E).trans
    (unit_value (surface σ) _).symm)

/-- The full base pairing is preserved under pullback of bundles. -/
theorem pull_pair (E F : FiniteLocallyFreeSheaf (threefoldSurface σ)) :
    sheafEuler (blownUp σ o) ((Scheme.Modules.pullback (g)).obj E.obj)
      ((Scheme.Modules.pullback (g)).obj F.obj) = sheafEuler (surface σ) E.obj F.obj := by
  let _ : (threefoldSurface σ).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩
  let _ : (B).Over (Spec (.of ℂ)) := ⟨g ≫ threefoldSurfaceToComplex σ⟩
  have : (g).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : (threefoldSurface σ).IsSeparated :=
    ⟨by rw [← terminal.comp_from (threefoldSurfaceToComplex σ)]; infer_instance⟩
  have : CompactSpace (threefoldSurface σ) :=
    QuasiCompact.compactSpace_of_compactSpace (threefoldSurfaceToComplex σ)
  rw [bundle_sheafEuler (surface σ) E]
  exact (threefoldBaseBlowupMap_acyclic o).sheafEuler_pullback (blownUp σ o) (g) E F

theorem pull_rank (E : FiniteLocallyFreeSheaf (threefoldSurface σ)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    rank ((Scheme.Modules.pullback (g)).obj E.obj) = rank E.obj := by
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj, rank_bundle, rank_bundle,
    FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact E.rank.apply_eq_of_preconnectedSpace _ _

theorem pull_dual_value (E : FiniteLocallyFreeSheaf (threefoldSurface σ)) :
    sheafEuler (blownUp σ o) ((Scheme.Modules.pullback (g)).obj E.obj) (𝟙_ (B).Modules) =
    sheafEuler (surface σ) E.obj (𝟙_ (threefoldSurface σ).Modules) := by
  let L : InvertibleSheaf (threefoldSurface σ) := ⟨𝟙_ (threefoldSurface σ).Modules, inferInstance⟩
  let F := (InvertibleSheaf.toFiniteLocallyFree _).obj L
  exact (sheafEuler_iso_right (blownUp σ o) _ (pullbackObjUnitIso (g)).symm).trans
    (pull_pair σ o E F)

theorem unit_unit :
    sheafEuler (blownUp σ o) (𝟙_ (B).Modules) (𝟙_ (B).Modules) =
    sheafEuler (surface σ) (𝟙_ (threefoldSurface σ).Modules) (𝟙_ (threefoldSurface σ).Modules) := by
  let L : InvertibleSheaf (threefoldSurface σ) := ⟨𝟙_ (threefoldSurface σ).Modules, inferInstance⟩
  let F := (InvertibleSheaf.toFiniteLocallyFree _).obj L
  exact (sheafEuler_iso_right (blownUp σ o) _ (pullbackObjUnitIso (g)).symm).trans
    (pull_value σ o F)

end Blowup
end SurfaceEuler
end DKInequality
