module

public import DKInequality.FourfoldAbelianResolution
public import DKInequality.ThreefoldCanonicalPicard
public import DKInequality.ManuscriptStatements
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The Picard calculation on the common modification of the two incidence models. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Cancel the two contributions of the vertex using the ideal classes. -/
theorem flag_canonical_class {X Y Z U W : Scheme}
    (bX : U ⟶ X) (bZ : U ⟶ Z) (π : Y ⟶ Z) (μ : W ⟶ U) (q : W ⟶ Y)
    (comm : q ≫ π = μ ≫ bZ)
    (KX : LineBundleClass X) (KY : LineBundleClass Y) (KZ : LineBundleClass Z)
    (KU : LineBundleClass U)
    {E : U.IdealSheafData} {D : Y.IdealSheafData} {F : W.IdealSheafData}
    (hE : E.IsEffectiveCartier) (hD : D.IsEffectiveCartier) (hF : F.IsEffectiveCartier)
    (hμ : (E.comap μ).IsEffectiveCartier) (ht : D.comap q = E.comap μ * F)
    (hX : LineBundleClass.pullback bX KX = LineBundleClass.mk hE.toInvertibleSheaf * KU)
    (hZ : LineBundleClass.pullback bZ KZ = LineBundleClass.mk hE.toInvertibleSheaf ^ 2 * KU)
    (hY : LineBundleClass.pullback π KZ = LineBundleClass.mk hD.toInvertibleSheaf * KY) :
    LineBundleClass.pullback q KY = LineBundleClass.pullback (μ ≫ bX) KX *
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ := by
  have hEF := TauCeti.isEffectiveCartier_mul hμ hF
  have hqD : (D.comap q).IsEffectiveCartier := ht.symm ▸ hEF
  have hZX : LineBundleClass.pullback bZ KZ =
      LineBundleClass.mk hE.toInvertibleSheaf * LineBundleClass.pullback bX KX := by
    rw [hZ, hX, pow_two, mul_assoc]
  have h := congrArg (LineBundleClass.pullback q) hY
  rw [LineBundleClass.pullback_comp, comm, ← LineBundleClass.pullback_comp, hZX,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
    hD.pullback_mk_toInvertibleSheaf hqD, hE.pullback_mk_toInvertibleSheaf hμ,
    LineBundleClass.mk_toInvertibleSheaf_congr hqD hEF ht,
    LineBundleClass.mk_toInvertibleSheaf_mul hμ hF, mul_assoc, mul_left_cancel_iff] at h
  rw [eq_mul_inv_iff_mul_eq, mul_comm, ← LineBundleClass.pullback_comp]
  exact h.symm

variable {A : Scheme} {L : InvertibleSheaf A} {a : A ⟶ Spec (.of ℂ)}
  [SmoothOfRelativeDimension 6 a] [QuasiCompact a] {f : SectionMatrix L} {V : A.Opens}

/-- The modifications agree over the abelian base. Substitution of the
three canonical class identities gives the claimed inverse ideal class. -/
theorem IncidenceComponent.canonical_comparison (c : IncidenceComponent a f V)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ V) :
    let bX := simultaneousComponentToRow a f V
    let bZ := simultaneousComponentToImage a f V
    let I := componentCenterIdeal a f V
    let J := componentStrictCenterIdeal a f V
    let π := I.blowupToBase
    let μ := J.blowupToBase
    let p := componentCommonRoofToRow a f V
    let x := (rowIncidenceToBase a f ⁻¹ᵁ V).ι ≫ rowIncidenceToBase a f
    let r := (imageIncidenceToBase a f ⁻¹ᵁ V).ι ≫ imageIncidenceToBase a f
    let e := LineBundleClass.mk (h.componentVertex_effective a V).toInvertibleSheaf
    let d := LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let l := LineBundleClass.mk J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    ∃ q : componentCommonRoof a f V ⟶ I.blowup,
      IsModification p ∧ IsModification q ∧ q ≫ π = μ ≫ bZ ∧ p ≫ x = q ≫ π ≫ r ∧
      ∀ (KX : LineBundleClass (rowIncidenceToBase a f ⁻¹ᵁ V).toScheme)
        (KY : LineBundleClass I.blowup)
        (KZ : LineBundleClass (imageIncidenceToBase a f ⁻¹ᵁ V).toScheme)
        (KU : LineBundleClass (simultaneousComponentOpen a f V).toScheme),
        LineBundleClass.pullback bX KX = e * KU →
        LineBundleClass.pullback bZ KZ = e ^ 2 * KU →
        LineBundleClass.pullback π KZ = d * KY →
        LineBundleClass.pullback q KY = LineBundleClass.pullback p KX * l⁻¹ := by
  intro bX bZ I J π μ p x r e d l
  obtain ⟨q, hq, hp, comm, ht⟩ := c.common_modification h z hz
  refine ⟨q, hp, hq, comm, ?_, fun KX KY KZ KU ↦ ?_⟩
  · change (μ ≫ bX) ≫ x = q ≫ π ≫ r
    rw [← Category.assoc q, comm, Category.assoc, Category.assoc,
      (simultaneousComponent_cartesian a f V).w]
  · have hE := h.componentVertex_effective a V
    exact flag_canonical_class bX bZ π μ q comm KX KY KZ KU hE
      I.isEffectiveCartier_comap_blowupToBase J.isEffectiveCartier_comap_blowupToBase
      (c.vertex_pullback_effective h z hz hE) ht

end DKInequality.ProjectiveFourfold
