module

public import DKInequality.ThreefoldCanonicalChart
public import DKInequality.ThreefoldCanonicalRestriction
public import DKInequality.ThreefoldAffineBlowupBaseChange
public import DKInequality.ThreefoldCenterSmoothChart
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-! Principal refinements of actual blowup charts and their canonical maps. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Localization
open scoped TensorProduct

namespace DKInequality

universe u

noncomputable section

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  {V : U.affineOpens} (hV : IsAffineOpen V.val) {b : Γ(U, V)}

/-- The algebra of the b-chart after localizing the affine base at t. -/
abbrev localizedCanonicalBlowupChartRing (J : U.IdealSheafData) {V : U.affineOpens}
    (b t : Γ(U, V)) : Type u :=
  let T := Localization.Away t
  let I := (J.ideal V).map (algebraMap Γ(U, V) T)
  let b' := algebraMap Γ(U, V) T b
  I.affineBlowup b' (Localization.Away b')

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The affine principal refinement of V as an open immersion into U. -/
def localizedCanonicalBaseChart (t : Γ(U, V)) : Spec (.of (Localization.Away t)) ⟶ U :=
  Spec.algebraMap Γ(U, V) (Localization.Away t) ≫ hV.fromSpec

instance (t : Γ(U, V)) : IsOpenImmersion (localizedCanonicalBaseChart hV t) := by
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  unfold localizedCanonicalBaseChart
  infer_instance

/-- The localized affine blowup chart embeds in the actual blowup, by the
genuine flat base-change equivalence and localization of the chart ring. -/
def localizedCanonicalBlowupChart (hb : b ∈ J.ideal V) (t : Γ(U, V)) :
    Spec (.of (localizedCanonicalBlowupChartRing J b t)) ⟶ J.blowup :=
  let R := Γ(U, V)
  let T := Localization.Away t
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let e := affineBlowupFlatBaseChangeEquiv (A := T) (J.ideal V) hb
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.algebraMap B (T ⊗[R] B) ≫ blowupCanonicalChart J hV hb

set_option maxHeartbeats 800000 in
instance (hb : b ∈ J.ideal V) (t : Γ(U, V)) :
    IsOpenImmersion (localizedCanonicalBlowupChart J hV hb t) := by
  let R := Γ(U, V)
  let T := Localization.Away t
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let D := localizedCanonicalBlowupChartRing J b t
  let e : T ⊗[R] B ≃ₐ[T] D := affineBlowupFlatBaseChangeEquiv (A := T) (J.ideal V) hb
  let φ : CommRingCat.of (T ⊗[R] B) ⟶ CommRingCat.of D := CommRingCat.ofHom e.toRingHom
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso (Spec.map φ) := inferInstance
  have : IsOpenImmersion (Spec.algebraMap B (T ⊗[R] B)) :=
    IsOpenImmersion.of_isLocalization (algebraMap R B t)
  change IsOpenImmersion (Spec.map φ ≫
    Spec.algebraMap B (T ⊗[R] B) ≫ blowupCanonicalChart J hV hb)
  infer_instance

/-- The localized chart projects to the localized base by the structure map
of the localized affine blowup algebra. -/
theorem localizedCanonicalBlowupChart_toBase (hb : b ∈ J.ideal V) (t : Γ(U, V)) :
    localizedCanonicalBlowupChart J hV hb t ≫ J.blowupToBase =
      Spec.algebraMap (Localization.Away t) (localizedCanonicalBlowupChartRing J b t) ≫
        localizedCanonicalBaseChart hV t := by
  let R := Γ(U, V)
  let T := Localization.Away t
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let D := localizedCanonicalBlowupChartRing J b t
  let e : T ⊗[R] B ≃ₐ[T] D := affineBlowupFlatBaseChangeEquiv (A := T) (J.ideal V) hb
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.algebraMap B (T ⊗[R] B) ≫ blowupCanonicalChart J hV hb) ≫ J.blowupToBase =
      Spec.algebraMap T D ≫ Spec.algebraMap R T ≫ hV.fromSpec
  rw [Category.assoc, Category.assoc, blowupCanonicalChart_toBase J hV hb]
  dsimp only [Spec.algebraMap]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext r
  change e (algebraMap B (T ⊗[R] B) (algebraMap R B r)) =
    algebraMap T D (algebraMap R T r)
  have hr := (Algebra.TensorProduct.includeRight : B →ₐ[R] T ⊗[R] B).commutes r
  change algebraMap B (T ⊗[R] B) (algebraMap R B r) =
    algebraMap T (T ⊗[R] B) (algebraMap R T r) at hr
  rw [hr]
  exact e.commutes (algebraMap R T r)

section Over

variable (k : Type u) [Field k] [U.Over (Spec (.of k))]

/-- The coefficient map on the principal affine refinement of the base. -/
theorem localizedCanonicalBaseChart_toField (t : Γ(U, V)) :
    localizedCanonicalBaseChart hV t ≫ (U ↘ Spec (.of k)) =
      Spec.map (affineStructureMap (U ↘ Spec (.of k)) V.val ≫
        CommRingCat.ofHom (algebraMap Γ(U, V) (Localization.Away t))) := by
  unfold localizedCanonicalBaseChart
  rw [Category.assoc, hV.fromSpec_comp_eq_SpecMap]
  simp only [affineStructureMap, Spec.map_comp, Category.assoc, Spec.algebraMap]

/-- The coefficient map on the principal refinement of the actual blowup. -/
theorem localizedCanonicalBlowupChart_toField (hb : b ∈ J.ideal V) (t : Γ(U, V)) :
    localizedCanonicalBlowupChart J hV hb t ≫ J.blowupToBase ≫ (U ↘ Spec (.of k)) =
      Spec.map (affineStructureMap (U ↘ Spec (.of k)) V.val ≫
        CommRingCat.ofHom (algebraMap Γ(U, V) (Localization.Away t)) ≫
        CommRingCat.ofHom (algebraMap (Localization.Away t)
          (localizedCanonicalBlowupChartRing J b t))) := by
  rw [← Category.assoc, localizedCanonicalBlowupChart_toBase J hV hb t, Category.assoc,
    localizedCanonicalBaseChart_toField hV k t]
  simp only [Spec.map_comp, Category.assoc, Spec.algebraMap]


end Over

end

end DKInequality