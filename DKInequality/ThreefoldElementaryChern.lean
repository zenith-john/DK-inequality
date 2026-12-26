module

public import DKInequality.ThreefoldElementaryDeterminantImage
public import DKInequality.ThreefoldElementaryEuler
public import DKInequality.ThreefoldOpenGraph
import all DKInequality.ThreefoldTarget
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! The determinant and the Euler number of the Koszul class of the elementary transform.
For a rank-two bundle V on a smooth projective surface, the numerical top Chern class
in K-theory is measured by the Euler characteristic of λ₋₁(V) = 1 − [V] + [det V].
The computation here uses the two restriction sequences on the actual point blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section Determinant

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p)

local notation "B" => threefoldBlownUpBase o

private def wedgeUnitBiprod (X : Scheme.{u}) :
    let O := SheafOfModules.unit X.ringCatSheaf
    (SheafOfModules.exteriorPower X.sheaf 2).obj (O ⊞ O) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  let W := SheafOfModules.exteriorPower X.sheaf 2
  let P := FiniteLocallyFreeSheaf.FixedRank.free X 2
  let e := FiniteLocallyFreeSheaf.determinantFreeIso X 2
  let d := (SheafOfModules.isInvertible X).ι.mapIso e
  have hP : P.obj = FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin 2)) :=
    FiniteLocallyFreeSheaf.FixedRank.free_obj X 2
  let hp := (unitBiprodIsoFree X) ≪≫ eqToIso (congrArg (·.obj) hP.symm)
  exact W.mapIso hp ≪≫
    (eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj P)).symm ≪≫
    d ≪≫ InvertibleSheaf.trivialObjIsoUnit X

variable (L : InvertibleSheaf (threefoldExceptional o)) (a b : Γ(L.obj, ⊤))
  (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)

/-- The fixed-rank bundle whose dual symmetric algebra defines the threefold target. -/
@[expose] def threefoldElementaryBundle
    (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :
    FiniteLocallyFreeSheaf.FixedRank (B) 2 :=
  let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o L a b hab
  ⟨⟨threefoldElementaryKernel o L a b, hV⟩,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
      (threefoldElementaryKernel_rank_of_noCommonZero o L a b hV hab)⟩

/-- The first Chern class is `−E` in the Picard group of the blown-up surface. -/
theorem threefoldElementaryBundle_determinant [SmoothOfRelativeDimension 2 p] [IsIntegral S] :
    LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant (B) 2).obj
      (threefoldElementaryBundle o L a b hab)) =
      LineBundleClass.mk (threefoldExceptionalIdealLine o) := by
  have := threefoldBlownUpBase_integral o
  let W := SheafOfModules.exteriorPower (B).sheaf 2
  let O := SheafOfModules.unit (threefoldBlownUpBase o).ringCatSheaf
  let f := threefoldExceptionalSectionRow o L a b
  let D := (FiniteLocallyFreeSheaf.determinant (B) 2).obj
    (threefoldElementaryBundle o L a b hab)
  let N : InvertibleSheaf (B) := ⟨W.obj (O ⊞ O),
    (SheafOfModules.isInvertible (B)).prop_of_iso
      ((InvertibleSheaf.trivialObjIsoUnit (B)) ≪≫ (wedgeUnitBiprod (B)).symm)
      (InvertibleSheaf.trivial (B)).property⟩
  have hN : LineBundleClass.mk N = 1 :=
    LineBundleClass.mk_eq_one_iff.mpr ⟨wedgeUnitBiprod (B)⟩
  have hD : D.obj = W.obj (kernel f) :=
    FiniteLocallyFreeSheaf.determinant_obj_obj (threefoldElementaryBundle o L a b hab)
  have he := CanonicalPicard.class_eq_of_image D N hD rfl
    (threefoldExceptionalIdeal_isEffectiveCartier o) (W.map (kernel.ι f))
    (threefoldElementaryKernel_determinant_image o L a b hab)
  rw [hN, mul_one] at he
  exact he

end Determinant

/-- The alternating exterior-power class of a rank-two bundle in the Grothendieck
group of vector bundles. -/
def rankTwoKoszulClass {X : Scheme.{0}} (V : FiniteLocallyFreeSheaf.FixedRank X 2) :
    BundleK₀ X :=
  bundleClass ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)) -
    bundleClass V.obj +
    bundleClass ((InvertibleSheaf.toFiniteLocallyFree X).obj
      ((FiniteLocallyFreeSheaf.determinant X 2).obj V))

section Euler

variable {k : Type} [Field k] [Infinite k] {S : Scheme.{0}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p] [IsIntegral S]
  (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩)

local notation "B" => threefoldBlownUpBase o
local notation "SpecK" => Spec (CommRingCat.of k)
local notation "g" => threefoldBaseBlowupMap o

/-- The cohomological Euler homomorphism on the point blowup. -/
def threefoldBlowupBundleEuler (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    BundleK₀ (B) →+ ℤ := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  have : (B).IsProjectiveOver k := blowup_projective p hS (threefoldPointIdeal o)
  have := threefoldBaseBlowup_smooth o
  have := threefoldBlownUpBase_integral o
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension ((g) ≫ p) (n := 2)
  exact bundleEuler k 3 (by rw [hd]; norm_num) (by rw [hd]; norm_num)

theorem threefoldBlowupBundleEuler_class (V : FiniteLocallyFreeSheaf (B)) :
    threefoldBlowupBundleEuler o hS (bundleClass V) = threefoldBaseEuler o V.obj := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  have : (B).IsProjectiveOver k := blowup_projective p hS (threefoldPointIdeal o)
  have := threefoldBlownUpBase_integral o
  unfold threefoldBlowupBundleEuler threefoldBaseEuler
  exact bundleEuler_class k _ _ _ V

/-- The second Chern number in the Euler realization of K-theory is `m`.
The calculation applies to every generating pair on the actual exceptional curve. -/
theorem threefoldElementaryBundle_koszulEuler (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    threefoldBlowupBundleEuler o hS (rankTwoKoszulClass
      (threefoldElementaryBundle o (threefoldExceptionalTwist o m) a b hab)) = (m : ℤ) := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  let V := threefoldElementaryBundle o (threefoldExceptionalTwist o m) a b hab
  let D := (FiniteLocallyFreeSheaf.determinant (B) 2).obj V
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (threefoldElementaryBundle_determinant o (threefoldExceptionalTwist o m) a b hab)
  have hD : threefoldBaseEuler o D.obj =
      threefoldBaseEuler o (threefoldExceptionalIdeal o).sheaf :=
    eulerCharBelow_congr k
      (e ≪≫ eqToIso (threefoldExceptionalIdeal_isEffectiveCartier o).toInvertibleSheaf_obj) 3
  have hO : threefoldBaseEuler o (InvertibleSheaf.trivial (B)).obj =
      threefoldBaseEuler o (threefoldBaseStructure o) :=
    eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit (B)) 3
  rw [rankTwoKoszulClass, map_add, map_sub, threefoldBlowupBundleEuler_class,
    threefoldBlowupBundleEuler_class, threefoldBlowupBundleEuler_class]
  change threefoldBaseEuler o (InvertibleSheaf.trivial (B)).obj -
    threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b) +
    threefoldBaseEuler o D.obj = _
  rw [hO, hD, sub_add_eq_add_sub]
  exact threefoldElementaryKernel_euler_difference o hS m a b hab

/-- Isomorphic elementary transforms on the same blown-up surface necessarily
come from twists of equal degree. -/
theorem threefoldElementaryBundle_twist_unique (m n : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (c d : Γ((threefoldExceptionalTwist o n).obj, ⊤))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (hcd : (threefoldExceptionalTwist o n).obj.nonvanishingLocus c ⊔
      (threefoldExceptionalTwist o n).obj.nonvanishingLocus d = ⊤)
    (e : threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b ≅
      threefoldElementaryKernel o (threefoldExceptionalTwist o n) c d)
    (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) : m = n := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  have he : threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b) =
      threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o n) c d) :=
    eulerCharBelow_congr k e 3
  have hh := threefoldElementaryKernel_euler_sub o hS m n a b c d hab hcd
  rw [he, sub_self] at hh
  omega

end Euler
end DKInequality