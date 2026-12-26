module

public import DKInequality.ThreefoldSurfaceEulerTest
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reduction of the surface Euler congruence to the line pairing and a
single local calculation at each rational point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DerivedCategory CategoryTheory.Abelian

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "𝔽" => ZMod 3
variable (Y : SmoothProjectiveComplex 2)
local notation "O" => 𝟙_ Y.scheme.Modules

theorem rank_unit : rank (O) = 1 :=
  ((fiber Y.scheme).mapIso (InvertibleSheaf.trivialObjIsoUnit _)).toLinearEquiv.finrank_eq.symm.trans
    (rank_line _)

section Excision

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

local notation "S" => singleFunctor Y.scheme.Modules 0

private theorem negative_single (M N : Y.scheme.Modules) (d : ℤ) (hd : d < 0) :
    Subsingleton ((S).obj M ⟶ ((S).obj N)⟦d⟧) := by
  have : (((S).obj N)⟦d⟧).IsGE (-d) :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 d (-d) (by omega)
  exact subsingleton_of_forall_eq 0 fun f ↦ DerivedCategory.TStructure.t.zero f 0 (-d) (by omega)

/-- One may replace a line bundle by the structure sheaf when pairing it
against a skyscraper on the left. -/
theorem point_line (i : Spec (.of ℂ) ⟶ Y.scheme) (hi : i ≫ Y.toBase = 𝟙 _)
    (L : InvertibleSheaf Y.scheme) :
    sheafEuler Y (sky Y i) L.obj = sheafEuler Y (sky Y i) (O) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  obtain ⟨U,e,hU⟩ := L.obj.exists_mem_trivialization (i (IsLocalRing.closedPoint ℂ))
  have hs : Set.range i ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hU
  let j := IsOpenImmersion.lift U.ι i hs
  have hj : j ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  let u : L.obj.restrict U.ι ≅ (O).restrict U.ι :=
    L.obj.restrictIsoFreeOfOverIsoFree U e.symm ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit U.toScheme.ringCatSheaf ≪≫ (restrictUnitIso U.ι).symm
  let _ := schemeGroundFieldLinear (U.ι ≫ Y.toBase)
  have h (n : ℕ) : Nonempty (Ext.{1} (sky Y i) L.obj n ≃ₗ[ℂ] Ext.{1} (sky Y i) (O) n) := by
    obtain ⟨f⟩ := CoherentDerived.ext_closed_excision U.ι Y.toBase i j hj L.obj n
    obtain ⟨g⟩ := CoherentDerived.ext_closed_excision U.ι Y.toBase i j hj (O) n
    exact ⟨f.trans (((linearExtFunctorObj ℂ ((pushforward j).obj (𝟙_ (Spec (.of ℂ)).Modules)) n).mapIso u).toLinearEquiv.trans g.symm)⟩
  unfold sheafEuler homEuler
  congr 1
  funext d
  by_cases hd : d < 0
  · have := negative_single Y (sky Y i) L.obj d hd
    have := negative_single Y (sky Y i) (O) d hd
    simp [Module.finrank_zero_of_subsingleton]
  lift d to ℕ using le_of_not_gt hd
  let f := (Ext.homLinearEquiv (R := ℂ) (X := sky Y i) (Y := L.obj) (n := d)).symm.trans
    ((h d).some.trans (Ext.homLinearEquiv (R := ℂ) (X := sky Y i) (Y := (O)) (n := d)))
  rw [f.finrank_eq]

end Excision

/-- The line test combines the intersection congruence with the equality
of the Euler characteristics of a line bundle and its dual modulo three. -/
def LineTest : Prop := ∀ L K : InvertibleSheaf Y.scheme,
  (sheafEuler Y L.obj K.obj : 𝔽) =
    (sheafEuler Y (O) K.obj : 𝔽) + (sheafEuler Y (O) L.obj : 𝔽) -
      (sheafEuler Y (O) (O) : 𝔽)

/-- The local surface test is the Euler value of the dual of a rational point. -/
def PointTest : Prop := ∀ j : Spec (.of ℂ) ⟶ Y.scheme, j ≫ Y.toBase = 𝟙 _ →
  (sheafEuler Y (sky Y j) (O) : 𝔽) = 1

private theorem pairing_line (hL : LineTest Y) (hpt : PointTest Y)
    (M : Y.scheme.Modules) [M.IsFinitePresentation] (K : InvertibleSheaf Y.scheme) :
    (sheafEuler Y M K.obj : 𝔽) = (rank M : 𝔽) * (sheafEuler Y (O) K.obj : 𝔽) +
      (sheafEuler Y (O) M : 𝔽) - (rank M : 𝔽) * (sheafEuler Y (O) (O) : 𝔽) := by
  have : SheafOfModules.isInvertible Y.scheme K.obj := K.property
  suffices he : (0 : 𝔽) * (sheafEuler Y K.obj M : 𝔽) + 1 * (sheafEuler Y M K.obj : 𝔽) +
      (-1) * (sheafEuler Y (O) M : 𝔽) +
      ((sheafEuler Y (O) (O) : 𝔽) - (sheafEuler Y (O) K.obj : 𝔽)) * (rank M : 𝔽) = 0 by
    linear_combination he
  refine linear_test Y K.obj _ _ _ _ ?_ ?_ M
  · intro L
    rw [rank_line, Nat.cast_one, hL L K]
    ring
  · intro i hi
    rw [rank_sky Y i hi, point_line Y i hi K, hpt i hi, rank_at_point Y i hi (O), rank_unit]
    simp

/-- The base Euler formula modulo three follows for arbitrary coherent
sheaves by applying the generation theorem to both arguments. -/
theorem pairing (hL : LineTest Y) (hpt : PointTest Y)
    (M N : Y.scheme.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (sheafEuler Y M N : 𝔽) =
      (rank M : 𝔽) * (sheafEuler Y (O) N : 𝔽) +
      (sheafEuler Y (O) M : 𝔽) * (rank N : 𝔽) -
      (rank M : 𝔽) * (rank N : 𝔽) * (sheafEuler Y (O) (O) : 𝔽) := by
  suffices he : (1 : 𝔽) * (sheafEuler Y M N : 𝔽) + 0 * (sheafEuler Y N M : 𝔽) +
      (-(rank M : 𝔽)) * (sheafEuler Y (O) N : 𝔽) +
      ((rank M : 𝔽) * (sheafEuler Y (O) (O) : 𝔽) - (sheafEuler Y (O) M : 𝔽)) *
        (rank N : 𝔽) = 0 by
    linear_combination he
  refine linear_test Y M _ _ _ _ ?_ ?_ N
  · intro K
    rw [rank_line, Nat.cast_one, pairing_line Y hL hpt M K]
    ring
  · intro j hj
    rw [rank_at_point Y j hj, rank_at_point Y j hj, rank_unit, rank_sky Y j hj]
    simp

/-- The corresponding formula in the bundle rank notation used by the projective
bundle calculation. -/
theorem pairing_bundle (hL : LineTest Y) (hpt : PointTest Y)
    (E F : FiniteLocallyFreeSheaf Y.scheme) :
    let r := (E.rank (genericPoint Y.scheme) : 𝔽)
    let s := (F.rank (genericPoint Y.scheme) : 𝔽)
    (sheafEuler Y E.obj F.obj : 𝔽) =
      r * (sheafEuler Y (O) F.obj : 𝔽) + (sheafEuler Y (O) E.obj : 𝔽) * s -
      r * s * (sheafEuler Y (O) (O) : 𝔽) := by
  have h := pairing Y hL hpt E.obj F.obj
  rw [rank_bundle,rank_bundle] at h
  exact h


/-- For the unit source the derived pairing equals the cohomological
Euler characteristic through degree two. -/
theorem unit_value (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    sheafEuler Y (O) M = eulerCharBelow ℂ Y.scheme M 3 := by
  let L : InvertibleSheaf Y.scheme := ⟨(O), inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  have e : E.dual.obj ≅ (O) := (λ_ E.dual.obj).symm ≪≫ L.evaluationDualIsoSheaf
  exact (bundle_sheafEuler Y E M).trans
    (eulerCharBelow_congr ℂ ((tensorRight M).mapIso e ≪≫ λ_ M) _)

/-- The surface intersection number of a line and the inverse of another
line is the second difference of the derived Euler pairing. -/
theorem line_intersection (L K : InvertibleSheaf Y.scheme) :
    Chow.intersectionNumber ℂ Y.scheme L K.dual =
      sheafEuler Y (O) (O) - sheafEuler Y (O) L.dual.obj -
        sheafEuler Y (O) K.obj + sheafEuler Y L.obj K.obj := by
  have : SheafOfModules.isInvertible Y.scheme K.obj := K.property
  have : SheafOfModules.isInvertible Y.scheme L.dual.obj := L.dual.property
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L
  have hK : LineBundleClass.mk K.dual.dual = LineBundleClass.mk K := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hK
  have hE : E.dual.obj = L.dual.obj := by
    rw [InvertibleSheaf.dual_obj, FiniteLocallyFreeSheaf.dual_obj]
    rfl
  have h : sheafEuler Y L.obj K.obj =
      eulerCharBelow ℂ Y.scheme (L.dual.tensorProduct K.dual.dual).obj 3 := by
    refine (bundle_sheafEuler Y E K.obj).trans ?_
    rw [hE]
    exact eulerCharBelow_congr ℂ
      ((tensorLeft L.dual.obj).mapIso e.symm ≪≫
        (L.dual.tensorProductObjIso K.dual.dual).symm) 3
  rw [Chow.intersectionNumber_def, unit_value, unit_value, unit_value, h,
    eulerCharBelow_congr ℂ (InvertibleSheaf.trivialObjIsoUnit _),
    eulerCharBelow_congr ℂ e]

/-- Polarization reduces the line test to divisibility of surface intersections
and congruence of the Euler characteristics of dual lines. -/
theorem lineTest_of_intersection
    (hI : ∀ L K : InvertibleSheaf Y.scheme, 3 ∣ Chow.intersectionNumber ℂ Y.scheme L K)
    (hd : ∀ L : InvertibleSheaf Y.scheme,
      (eulerCharBelow ℂ Y.scheme L.dual.obj 3 : 𝔽) =
        (eulerCharBelow ℂ Y.scheme L.obj 3 : 𝔽)) : LineTest Y := by
  intro L K
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  have : SheafOfModules.isInvertible Y.scheme L.dual.obj := L.dual.property
  have h : (Chow.intersectionNumber ℂ Y.scheme L K.dual : 𝔽) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by simpa using hI L K.dual)
  rw [line_intersection, Int.cast_add, Int.cast_sub, Int.cast_sub,
    unit_value Y L.dual.obj, hd L, ← unit_value Y L.obj] at h
  linear_combination h

end DKInequality.SurfaceEuler
