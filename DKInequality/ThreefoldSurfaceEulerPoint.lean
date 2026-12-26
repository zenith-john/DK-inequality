module

public import DKInequality.ThreefoldSurfaceEulerCongruence
public import DKInequality.ThreefoldDerivedMixedChart
public import DKInequality.ThreefoldPointBlowupSmooth
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.LineBundle.Hom
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! The dual of a rational point on a smooth surface has Euler characteristic
one. An affine étale chart isolates the point and makes its resolution the
flat pullback of the Koszul complex on the two plane coordinates. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DerivedCategory CategoryTheory.Abelian
open scoped Polynomial

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler
open ThreefoldKoszul CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable (Y : SmoothProjectiveComplex 2) (i : Spec (.of ℂ) ⟶ Y.scheme)
    (hi : i ≫ Y.toBase = 𝟙 _)
local notation "O" => 𝟙_ Y.scheme.Modules

include hi in
private theorem point_chart :
    ∃ (U : Scheme.{0}) (j : U ⟶ Y.scheme) (t : Spec (.of ℂ) ⟶ U)
      (g : U ⟶ Spec (.of ℂ[X][X])), IsAffine U ∧ IsOpenImmersion j ∧
      IsClosedImmersion t ∧ Flat g ∧ t ≫ j = i ∧ (planeOrigin ℂ).ker.comap g = t.ker := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : SmoothOfRelativeDimension 2 Y.toBase := Y.smoothDimension
  let o : ThreefoldRationalPoint Y.toBase := Over.homMk i hi
  obtain ⟨V,W,g,hg,hc,_,hk⟩ := threefoldPoint_exists_etale_origin o
  let w := W.ι ≫ V.ι
  obtain ⟨z,hz⟩ := hc (Set.mem_range_self (IsLocalRing.closedPoint ℂ))
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  let j := U.ι ≫ w
  have hs : Set.range i ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact ⟨⟨z,hu⟩,hz⟩
  let t := IsOpenImmersion.lift j i hs
  have ht : t ≫ j = i := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (t ≫ j) := by rw [ht]; infer_instance
  have : IsClosedImmersion t := IsClosedImmersion.of_comp t j
  refine ⟨U.toScheme,j,t,U.ι ≫ g,hU,inferInstance,inferInstance,inferInstance,ht,?_⟩
  have hker : t.ker = i.ker.comap j :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
      (IsOpenImmersion.isPullback_lift_id i j hs)
  rw [Scheme.IdealSheafData.comap_comp, hk, threefoldPointIdeal_eq_ker, hker]
  exact (Scheme.IdealSheafData.comap_comp i.ker U.ι w).symm

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

include hi in
/-- Only the second positive Ext group is nonzero, with dimension one. -/
theorem point_ranks : PositiveExtRanks ℂ (sky Y i) (O) 0 1 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  obtain ⟨U,j,t,g,hU,hj,ht,hg,he,hI⟩ := point_chart Y i hi
  let _ := schemeGroundFieldLinear (j ≫ Y.toBase)
  have ht' : t ≫ j ≫ Y.toBase = 𝟙 _ := by rw [← Category.assoc, he, hi]
  have ha (n : ℕ) : Subsingleton (Ext.{1} (unitSheaf U) (unitSheaf U) (n + 1)) :=
    subsingleton_ext_unit_of_cohomology _ n
      (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (unitSheaf U) n)
  have hm := mixedRanks ℂ g t hI (unitSheaf U) (𝟙 _) (by
    simp only [Category.comp_id]
    exact Function.bijective_id)
    (ha 0) ha (finrank_unit_pushforward (j ≫ Y.toBase) t (𝟙 _) ht')
  let E (n : ℕ) : Ext.{1} (sky Y i) (O) n ≃ₗ[ℂ] Ext.{1} (pushUnit t) (unitSheaf U) n :=
    (ext_closed_excision j Y.toBase i t he (O) n).some.trans
      ((linearExtFunctorObj ℂ (pushUnit t) n).mapIso (restrictUnitIso j)).toLinearEquiv
  refine ⟨?_, (E 1).finrank_eq.trans hm.one, (E 2).finrank_eq.trans hm.two,
    (E 3).finrank_eq.trans hm.three, ?_⟩
  · intro n hn
    have := hm.finite n hn
    exact Module.Finite.equiv (E n).symm
  · intro n hn
    have := hm.above n hn
    exact (E n).injective.subsingleton

include hi in
/-- A nonzero map from the skyscraper to the unit would make the restriction
from the unit both monic and epic, forcing the closed point to be all of Y. -/
theorem point_hom_zero : Subsingleton (sky Y i ⟶ (O)) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  by_contra hf
  have h : restrictClosed i ≫ f ≠ 0 := by
    intro hz
    exact hf ((cancel_epi (restrictClosed i)).mp (hz.trans comp_zero.symm))
  let L : InvertibleSheaf Y.scheme := ⟨(O), inferInstance⟩
  have : Mono (restrictClosed i ≫ f) := L.mono_of_ne_zero_to_unit _ h
  have : Mono (restrictClosed i) := by
    constructor
    intro T a b hab
    apply (cancel_mono (restrictClosed i ≫ f)).mp
    rw [← Category.assoc, hab, Category.assoc]
  have : IsIso (restrictClosed i) := isIso_of_mono_of_epi _
  have hle := ker_le_of_restrictClosed i (𝟙 Y.scheme)
    (inv (restrictClosed i) ≫ restrictClosed (𝟙 Y.scheme)) (by simp)
  rw [Scheme.Hom.ker_eq_bot_of_isIso (𝟙 Y.scheme), le_bot_iff] at hle
  have : IsIso i := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hle
  have hd : SmoothOfRelativeDimension 0 (i ≫ Y.toBase) := by rw [hi]; infer_instance
  obtain ⟨_,j,_,_,hdis⟩ := move_point Y i (by decide) hd
  let t := IsLocalRing.closedPoint ℂ
  exact Set.disjoint_left.mp hdis (i.surjective (j t)) (Set.mem_range_self t)

include hi in
/-- The integral Euler value of the derived dual of a rational skyscraper. -/
theorem point_unit : sheafEuler Y (sky Y i) (O) = 1 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have := point_hom_zero Y i hi
  have h := homEuler_of_positiveExtRanks ℂ (sky Y i) (O) (point_ranks Y i hi)
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, Nat.cast_one,
    sub_zero, zero_add] at h
  exact (homEuler_obj ℂ (coherentDerivedInclusion Y.scheme)
    (boundedCoherentProperty Y.scheme).fullyFaithfulι (single (sky Y i)) (single (O))).trans h

theorem pointTest : PointTest Y := by
  intro j hj
  rw [point_unit Y j hj, Int.cast_one]

/-- The coherent surface congruence follows from just the line bundle tests. -/
theorem pairing_of_lines (hL : LineTest Y)
    (M N : Y.scheme.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (sheafEuler Y M N : ZMod 3) =
      (rank M : ZMod 3) * (sheafEuler Y (O) N : ZMod 3) +
      (sheafEuler Y (O) M : ZMod 3) * (rank N : ZMod 3) -
      (rank M : ZMod 3) * (rank N : ZMod 3) * (sheafEuler Y (O) (O) : ZMod 3) :=
  pairing Y hL (pointTest Y) M N

/-- Divisibility of the intersection pairing and the line dual congruence
suffice for the bundle formula on a smooth projective complex surface. -/
theorem pairing_of_intersection
    (hI : ∀ L K : InvertibleSheaf Y.scheme, 3 ∣ Chow.intersectionNumber ℂ Y.scheme L K)
    (hd : ∀ L : InvertibleSheaf Y.scheme,
      (eulerCharBelow ℂ Y.scheme L.dual.obj 3 : ZMod 3) =
        (eulerCharBelow ℂ Y.scheme L.obj 3 : ZMod 3))
    (E F : FiniteLocallyFreeSheaf Y.scheme) :
    let r := (E.rank (genericPoint Y.scheme) : ZMod 3)
    let s := (F.rank (genericPoint Y.scheme) : ZMod 3)
    (sheafEuler Y E.obj F.obj : ZMod 3) =
      r * (sheafEuler Y (O) F.obj : ZMod 3) + (sheafEuler Y (O) E.obj : ZMod 3) * s -
      r * s * (sheafEuler Y (O) (O) : ZMod 3) :=
  pairing_bundle Y (lineTest_of_intersection Y hI hd) (pointTest Y) E F


/-- It is enough to compare each line with the unit modulo three. This form
is convenient for the restriction of ambient lines to a cubic section. -/
theorem lineTest_of_constant_value
    (h : ∀ L : InvertibleSheaf Y.scheme,
      (eulerCharBelow ℂ Y.scheme L.obj 3 : ZMod 3) =
        (eulerCharBelow ℂ Y.scheme (O) 3 : ZMod 3)) : LineTest Y := by
  apply lineTest_of_intersection Y
  · intro L K
    have hz : (Chow.intersectionNumber ℂ Y.scheme L K : ZMod 3) = 0 := by
      rw [Chow.intersectionNumber_def, Int.cast_add, Int.cast_sub, Int.cast_sub,
        h, h L.dual, h K.dual, h (L.dual.tensorProduct K.dual)]
      ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
  · intro L
    exact (h L.dual).trans (h L).symm

/-- The full Euler formula for coherent sheaves given the congruence on
individual line bundle Euler characteristics. -/
theorem pairing_of_constant_value
    (h : ∀ L : InvertibleSheaf Y.scheme,
      (eulerCharBelow ℂ Y.scheme L.obj 3 : ZMod 3) =
        (eulerCharBelow ℂ Y.scheme (O) 3 : ZMod 3))
    (M N : Y.scheme.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (sheafEuler Y M N : ZMod 3) =
      (rank M : ZMod 3) * (sheafEuler Y (O) N : ZMod 3) +
      (sheafEuler Y (O) M : ZMod 3) * (rank N : ZMod 3) -
      (rank M : ZMod 3) * (rank N : ZMod 3) * (sheafEuler Y (O) (O) : ZMod 3) :=
  pairing_of_lines Y (lineTest_of_constant_value Y h) M N

end DKInequality.SurfaceEuler
