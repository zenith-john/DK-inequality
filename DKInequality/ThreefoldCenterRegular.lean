module

public import DKInequality.ThreefoldFirstResolutionGeometry
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Flat.LocalCriterion
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Regular.SMul

/-! Regular local equations for the actual exceptional section in the intermediate threefold. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry RingTheory.Sequence
open scoped Pointwise

public section

noncomputable section

namespace DKInequality

universe u

theorem exists_regularPair_of_nested_principal {R T : Type*}
    [CommRing R] [CommRing T] (f : R →+* T) (hf : Function.Surjective f)
    (J : Ideal R) (hJker : RingHom.ker f ≤ J)
    (a : R) (ha : IsSMulRegular R a) (hka : RingHom.ker f = Ideal.span {a})
    (c : T) (hc : IsSMulRegular T c) (hJc : J.map f = Ideal.span {c}) :
    ∃ b : R, f b = c ∧ J = Ideal.span {a, b} ∧ IsWeaklyRegular R [a, b] := by
  obtain ⟨b, hb⟩ := hf c
  have heq : J = Ideal.span ({a, b} : Set R) := by
    have hmap : (Ideal.span ({a, b} : Set R)).map f = Ideal.span {c} := by
      have hfa : f a = 0 := RingHom.mem_ker.mp
        (hka.symm ▸ Ideal.subset_span (by simp))
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hfa, hb]
      simp
    have hle : RingHom.ker f ≤ Ideal.span ({a, b} : Set R) := by
      rw [hka]
      exact Ideal.span_mono (by simp)
    have hcomap (I : Ideal R) (hI : RingHom.ker f ≤ I) : (I.map f).comap f = I := by
      rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hI]
    rw [← hcomap J hJker, ← hcomap _ hle, hmap, hJc]
  refine ⟨b, hb, heq, ?_⟩
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨ha, ?_⟩
  let e : (R ⧸ a • (⊤ : Submodule R R)) ≃ₗ[R] R ⧸ Ideal.span {a} :=
    Submodule.quotEquivOfEq _ _ (by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
  apply (e.isSMulRegular_congr b).mpr
  change IsSMulRegular (R ⧸ Ideal.span {a}) (Ideal.Quotient.mk (Ideal.span {a}) b)
  let d : (R ⧸ Ideal.span {a}) ≃+* T :=
    (Ideal.quotEquivOfEq hka.symm).trans (f.quotientKerEquivOfSurjective hf)
  apply (TauCeti.isSMulRegular_map_iff d _).mp
  rw [show d (Ideal.Quotient.mk (Ideal.span {a}) b) = f b by
    simp [d, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk], hb]
  exact hc
variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]

private theorem effectiveCartier_stalk_principal (J : X.IdealSheafData)
    (hJ : J.IsEffectiveCartier) (x : X) :
    ∃ a : X.presheaf.stalk x, IsSMulRegular (X.presheaf.stalk x) a ∧
      J.stalkIdeal x = Ideal.span {a} := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨a, ha, heq⟩ := hJ.exists_map_germ_eq_span_singleton ⟨U, hU⟩ hx
  exact ⟨a, ha, (J.stalkIdeal_eq_map ⟨U, hU⟩ x hx).trans heq⟩

/-- An ideal containing an effective Cartier divisor and restricting to an effective
Cartier ideal in that divisor has regular-pair equations at points on the divisor. -/
theorem exists_stalk_regularPair_of_nestedCartier (J : X.IdealSheafData)
    (hi : i.ker.IsEffectiveCartier) (hJ : i.ker ≤ J) (hcomap : (J.comap i).IsEffectiveCartier)
    (y : Y) :
    ∃ a b : X.presheaf.stalk (i y),
      i.ker.stalkIdeal (i y) = Ideal.span {a} ∧
      J.stalkIdeal (i y) = Ideal.span {a, b} ∧
      IsWeaklyRegular (X.presheaf.stalk (i y)) [a, b] := by
  obtain ⟨a, ha, hia⟩ := effectiveCartier_stalk_principal i.ker hi (i y)
  obtain ⟨c, hc, hJc⟩ := effectiveCartier_stalk_principal (J.comap i) hcomap y
  let f := (i.stalkMap y).hom
  have hk : RingHom.ker f = i.ker.stalkIdeal (i y) :=
    i.ker_stalkMap_of_isClosedImmersion y
  have hmap : (J.stalkIdeal (i y)).map f = Ideal.span {c} :=
    (J.stalkIdeal_comap i y).symm.trans hJc
  obtain ⟨b, _, hab, hreg⟩ := exists_regularPair_of_nested_principal f
    (i.stalkMap_surjective y) (J.stalkIdeal (i y)) (hk.trans_le (Scheme.IdealSheafData.stalkIdeal_mono hJ _))
    a ha (hk.trans hia) c hc hmap
  exact ⟨a, b, hia, hab, hreg⟩

/-- Nested Cartier equations give a regular pair on an affine neighbourhood
of any point on the intermediate divisor. -/
theorem exists_affine_regularPair_of_nestedCartier (J : X.IdealSheafData)
    (hi : i.ker.IsEffectiveCartier) (hJ : i.ker ≤ J) (hcomap : (J.comap i).IsEffectiveCartier)
    (y : Y) :
    ∃ U : X.affineOpens, i y ∈ U.val ∧ ∃ a b : Γ(X, U),
      i.ker.ideal U = Ideal.span {a} ∧ J.ideal U = Ideal.span {a, b} ∧
      IsWeaklyRegular Γ(X, U) [a, b] := by
  obtain ⟨U, hy, a, ha, hia⟩ := ((Scheme.IdealSheafData.isEffectiveCartier_iff i.ker).mp hi) (i y)
  let V : Y.affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
  have hyV : y ∈ V.val := hy
  obtain ⟨W, hWV, hyW, c, hc, hJc⟩ :=
    hcomap.exists_eq_span_singleton_le V.val hyV
  obtain ⟨f, hfW, hyf⟩ := V.property.exists_basicOpen_le (V := W.val) ⟨y, hyW⟩ hyV
  obtain ⟨r, hr⟩ := i.app_surjective U.val U.property f
  let U' := X.affineBasicOpen r
  let V' : Y.affineOpens := ⟨i ⁻¹ᵁ U'.val, U'.property.preimage i⟩
  have hV' : V'.val = Y.basicOpen f := by
    change i ⁻¹ᵁ X.basicOpen r = _
    rw [i.preimage_basicOpen, hr]
  have hY : i y ∈ U'.val := show y ∈ V'.val from hV'.symm ▸ hyf
  have hU'U : U'.val ≤ U.val := X.basicOpen_le r
  have hV'W : V'.val ≤ W.val := hV'.symm ▸ hfW
  let a' := X.presheaf.map (homOfLE hU'U).op a
  let c' := Y.presheaf.map (homOfLE hV'W).op c
  have ha' : IsSMulRegular Γ(X, U') a' := U.property.isSMulRegular_map hU'U ha
  have hc' : IsSMulRegular Γ(Y, V') c' := W.property.isSMulRegular_map hV'W hc
  have hia' : i.ker.ideal U' = Ideal.span {a'} := by
    rw [← i.ker.map_ideal (U := U') hU'U, hia, Ideal.map_span, Set.image_singleton]
    rfl
  have hJc' : (J.comap i).ideal V' = Ideal.span {c'} := by
    rw [← (J.comap i).map_ideal (U := V') hV'W, hJc, Ideal.map_span, Set.image_singleton]
    rfl
  let q := (i.app U'.val).hom
  have hq : Function.Surjective q := i.app_surjective U'.val U'.property
  have hk : RingHom.ker q = i.ker.ideal U' := (Scheme.Hom.ker_apply i U').symm
  have hm : (J.ideal U').map q = Ideal.span {c'} := by
    rw [← hJc', J.ideal_comap_of_le i U' V' le_rfl, ← Scheme.Hom.app_eq_appLE]
  obtain ⟨b, _, hab, hreg⟩ := exists_regularPair_of_nested_principal q hq (J.ideal U')
    (hk.trans_le (hJ U')) a' ha' (hk.trans hia') c' hc' hm
  exact ⟨U', hY, a', b, hia', hab, hreg⟩

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- At every point of the actual center Γ, a local equation of the exceptional
product and a lifted local equation of the section form a weakly regular pair
generating the actual blowup ideal. -/
theorem threefoldCenterIdeal_stalk_regularPair (y : threefoldExceptional o) :
    let x := threefoldCenterι o σ₁ σ₂ hσ y
    ∃ a b : (threefoldIntermediate o).presheaf.stalk x,
      (threefoldExceptionalProductι o).ker.stalkIdeal x = Ideal.span {a} ∧
      (threefoldCenterIdeal o σ₁ σ₂ hσ).stalkIdeal x = Ideal.span {a, b} ∧
      IsWeaklyRegular ((threefoldIntermediate o).presheaf.stalk x) [a, b] := by
  have h := threefoldCenterIdeal_comap_exceptionalProduct o σ₁ σ₂ hσ
  have hj : ((threefoldCenterIdeal o σ₁ σ₂ hσ).comap (threefoldExceptionalProductι o)).IsEffectiveCartier := by
    rw [h]
    exact (threefoldCenterSection_isRelativeEffectiveCartier o σ₁ σ₂ hσ).isEffectiveCartier
  exact exists_stalk_regularPair_of_nestedCartier (threefoldExceptionalProductι o)
    (threefoldCenterIdeal o σ₁ σ₂ hσ) (threefoldExceptionalProduct_isEffectiveCartier o)
    (threefoldExceptionalProduct_ker_le_centerIdeal o σ₁ σ₂ hσ) hj
    (threefoldCenterSection o σ₁ σ₂ hσ y)

/-- The actual blowup ideal is generated by a weakly regular pair on an
affine neighbourhood of each point of the center. -/
theorem threefoldCenterIdeal_affine_regularPair (y : threefoldExceptional o) :
    ∃ U : (threefoldIntermediate o).affineOpens, threefoldCenterι o σ₁ σ₂ hσ y ∈ U.val ∧
      ∃ a b : Γ(threefoldIntermediate o, U),
        (threefoldExceptionalProductι o).ker.ideal U = Ideal.span {a} ∧
        (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal U = Ideal.span {a, b} ∧
        IsWeaklyRegular Γ(threefoldIntermediate o, U) [a, b] := by
  have hj : ((threefoldCenterIdeal o σ₁ σ₂ hσ).comap (threefoldExceptionalProductι o)).IsEffectiveCartier := by
    rw [threefoldCenterIdeal_comap_exceptionalProduct]
    exact (threefoldCenterSection_isRelativeEffectiveCartier o σ₁ σ₂ hσ).isEffectiveCartier
  exact exists_affine_regularPair_of_nestedCartier (threefoldExceptionalProductι o)
    (threefoldCenterIdeal o σ₁ σ₂ hσ) (threefoldExceptionalProduct_isEffectiveCartier o)
    (threefoldExceptionalProduct_ker_le_centerIdeal o σ₁ σ₂ hσ) hj
    (threefoldCenterSection o σ₁ σ₂ hσ y)

/-- If the equations supplied by a map pull back the maximal ideal generators to
a weakly regular pair, the map is flat on the corresponding local rings. -/
theorem flat_atPrime_of_regularPair {R T : Type*} [CommRing R] [CommRing T]
    [IsNoetherianRing R] [IsNoetherianRing T] [Algebra R T]
    (p : Ideal R) (q : Ideal T) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    (a b : R) (hp : p = Ideal.span {a, b})
    (hreg : IsWeaklyRegular T [algebraMap R T a, algebraMap R T b]) :
    let := Localization.AtPrime.algebraOfLiesOver p q
    Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) := by
  let P := Localization.AtPrime p
  let Q := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hspan : Ideal.ofList [algebraMap R P a, algebraMap R P b] =
      IsLocalRing.maximalIdeal P := by
    have h := congrArg (Ideal.map (algebraMap R P)) hp
    rw [Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span,
      Set.image_insert_eq, Set.image_singleton] at h
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_union]
    simpa [Ideal.span_pair_comm] using h.symm
  have hreg' := hreg.of_isLocalization q.primeCompl (S := Q)
  apply Module.Flat.of_isWeaklyRegular_map_algebraMap hspan
  simpa only [List.map_cons, List.map_nil, ← IsScalarTower.algebraMap_apply] using hreg'

end DKInequality