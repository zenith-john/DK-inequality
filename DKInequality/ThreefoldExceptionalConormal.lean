module

public import DKInequality.ThreefoldExceptionalRees
public import DKInequality.ThreefoldExceptionalFiber
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import all DKInequality.ThreefoldTarget

/-! The actual exceptional conormal of the threefold construction on the projective line. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s)

local notation "Rₒ" => S.presheaf.stalk (threefoldCenterPoint o)
local notation "mₒ" => IsLocalRing.maximalIdeal Rₒ
local notation "E" => threefoldExceptional o
/-- The projection from the exceptional curve to the specified rational point. -/
abbrev threefoldExceptionalProjection : E ⟶ Spec (.of k) :=
  (threefoldExceptionalFiberIso o).hom ≫ pullback.snd _ _

local notation "π" => threefoldExceptionalProjection o
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n)
    inferInstance : InvertibleSheaf (projectiveLine k))

/-- A pulled-back surface class is trivial along the contracted curve. -/
theorem threefoldExceptional_pullback_trivial (D : LineBundleClass S) :
    LineBundleClass.pullback (threefoldExceptionalι o)
      (LineBundleClass.pullback (threefoldBaseBlowupMap o) D) = 1 := by
  rw [LineBundleClass.pullback_comp, ← threefoldExceptionalFiberIso_hom_fst, Category.assoc,
    pullback.condition, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    LineBundleClass.eq_one_of_forall_specializes (IsLocalRing.specializes_closedPoint (R := k))
      (LineBundleClass.pullback o.left D), LineBundleClass.pullback_one, LineBundleClass.pullback_one]

variable [SmoothOfRelativeDimension 2 s] [IsIntegral S]

/-- Under the projective line presentation of the exceptional fiber, the
conormal is the positive twist. The presentation records the base map too. -/
theorem threefoldExceptional_projectiveLine_conormal :
    ∃ e : projectiveLine k ≅ E,
      e.hom ≫ (π) = TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k) ∧
      LineBundleClass.pullback e.hom (LineBundleClass.mk (threefoldExceptionalConormal o)) =
        LineBundleClass.mk (ℒ 1) := by
  obtain ⟨a, b, hab, hreg⟩ := threefoldCenterPoint_exists_regularPair o
  have hm : Ideal.ofList [a, b] = mₒ := by
    rw [← hab]
    unfold Ideal.ofList
    congr 1
    ext z
    simp
  obtain ⟨f, hf⟩ := Blowup.exists_isPullback_stalk (threefoldPointIdeal o) (threefoldCenterPoint o)
  have hStalk : (threefoldPointIdeal o).stalkIdeal (threefoldCenterPoint o) = mₒ :=
    threefoldCenterPoint_stalkIdeal o
  revert f hf
  rw [hStalk]
  intro f hf
  let p := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) (Rₒ ⧸ mₒ))
  have h := (regularCenterFiber_isPullback mₒ hreg.toIsWeaklyRegular hm).paste_horiz hf
  let c : CommRingCat.of (Rₒ ⧸ mₒ) ≅ CommRingCat.of k :=
    (threefoldCenterPointResidueFieldEquiv o).toCommRingCatIso
  let i := Scheme.Spec.mapIso c.symm.op
  have hquot : i.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk mₒ)) ≫
      S.fromSpecStalk (threefoldCenterPoint o) = o.left := by
    change Spec.map c.hom ≫ _ = _
    rw [← Spec.map_comp_assoc, ← Scheme.Spec_stalkClosedPointTo_fromSpecStalk o.left]
    have he : CommRingCat.ofHom (Ideal.Quotient.mk mₒ) ≫ c.hom =
        Scheme.stalkClosedPointTo o.left := by
      apply CommRingCat.hom_ext
      ext a
      change threefoldCenterPointResidueFieldEquiv o (Ideal.Quotient.mk mₒ a) =
        Scheme.stalkClosedPointTo o.left a
      exact threefoldCenterPointResidueFieldEquiv_mk o a
    rw [he]
    rfl
  have hbase : i.hom ≫ o.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk mₒ)) ≫
      S.fromSpecStalk (threefoldCenterPoint o) := by
    rw [← hquot, Iso.hom_inv_id_assoc]
  have h' : IsPullback (regularCenterFiberι mₒ hreg.toIsWeaklyRegular hm ≫ f) (p ≫ i.hom)
      (threefoldBaseBlowupMap o) o.left := by
    refine h.of_iso (Iso.refl _) (Iso.refl _) i (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [p]
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id] using hbase.symm
  let r := regularCenterFiberι mₒ hreg.toIsWeaklyRegular hm
  let e := h'.isoPullback ≪≫ (threefoldExceptionalFiberIso o).symm
  have hfst : e.hom ≫ threefoldExceptionalι o = r ≫ f := by
    rw [← threefoldExceptionalFiberIso_hom_fst]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    exact h'.isoPullback_hom_fst
  have hsnd : e.hom ≫ (π) = p ≫ i.hom := by
    simp only [threefoldExceptionalProjection, e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    exact h'.isoPullback_hom_snd
  let d : (Rₒ ⧸ mₒ) ≃+* k := threefoldCenterPointResidueFieldEquiv o
  let q := polynomialProjectiveSpaceCoefficientIso 2 d
  let l := polynomialProjectiveLineIso k
  refine ⟨l.symm ≪≫ q ≪≫ e, ?_, ?_⟩
  · have hq := polynomialProjectiveSpaceCoefficientIso_over 2 d
    have hp := polynomialProjectiveSpaceIso_over k 2
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hsnd, ← Category.assoc q.hom, hq]
    change l.inv ≫ (_ ≫ Spec.map c.hom) ≫ Spec.map c.inv = _
    rw [Category.assoc (Proj.toSpecCoeff _) (Spec.map c.hom) (Spec.map c.inv),
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id, ← hp]
    exact l.inv_hom_id_assoc _
  have hfI : (threefoldExceptionalIdeal o).comap f = affineBlowupExceptionalIdeal Rₒ mₒ := by
    rw [threefoldExceptionalIdeal, ← Scheme.IdealSheafData.comap_comp, hf.w,
      Scheme.IdealSheafData.comap_comp, Blowup.comap_fromSpecStalk, hStalk,
      affineBlowupExceptionalIdeal_def, ← toSpecCoeff_reesAlgebra]
    rfl
  have hc : ((threefoldExceptionalIdeal o).comap f).IsEffectiveCartier :=
    hfI.symm ▸ isEffectiveCartier_affineBlowupExceptionalIdeal
  have hL : LineBundleClass.pullback f (LineBundleClass.mk (threefoldExceptionalIdealLine o)) =
      LineBundleClass.mk (Blowup.reesTwist mₒ) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (projectiveLine k))
    rw [threefoldExceptionalIdealLine,
      (threefoldExceptionalIdeal_isEffectiveCartier o).pullback_mk_toInvertibleSheaf hc,
      Blowup.reesTwist_class mₒ (r (q.hom (l.inv z)))]
    exact LineBundleClass.mk_toInvertibleSheaf_congr _ _ hfI
  have hres : LineBundleClass.pullback (q.hom ≫ e.hom)
      (LineBundleClass.mk (threefoldExceptionalConormal o)) =
      LineBundleClass.pullback l.hom (LineBundleClass.mk (ℒ 1)) := by
    rw [threefoldExceptionalConormal, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, Category.assoc, hfst, ← LineBundleClass.pullback_comp,
      ← LineBundleClass.pullback_comp, hL]
    simp only [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
      InvertibleSheaf.pullback_obj_obj]
    exact ⟨(Scheme.Modules.pullback q.hom).mapIso
      (regularCenterFiberTwistingSheafIso mₒ hreg.toIsWeaklyRegular hm 1) ≪≫
      polynomialProjectiveSpaceCoefficientIso_pullbackTwistingSheaf 2 d 1 ≪≫
      (polynomialProjectiveSpaceIso_pullbackTwistingSheaf k 2 1).symm⟩
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← LineBundleClass.pullback_comp, hres, LineBundleClass.pullback_comp, Iso.inv_hom_id,
    LineBundleClass.pullback_id]

end DKInequality