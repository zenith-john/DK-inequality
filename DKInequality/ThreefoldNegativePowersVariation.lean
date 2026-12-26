module

public import DKInequality.ThreefoldNegativePowersIdeal

/-! Variations of the equation of the member of |3H| act by contracting
one factor of its ideal. This is the actual ideal inside the structure sheaf. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

local notation "A" => threefoldAbelianBase.toScheme
local notation "L" => threefoldSurfaceLine
variable (σ : LineSection L) (hσ : σ ≠ 0)
local notation "I" => (threefoldSurfaceInclusion σ).ker

def dualFunctional (t : LineSection L) : (L).dual.obj ⟶ 𝟙_ (A).Modules :=
  (eqToIso (InvertibleSheaf.dual_obj L)).hom ≫ (dualHomUnitEquiv (L).obj).symm t

theorem dualFunctional_ideal : (dualFunctional σ).imageIdealSheaf = I := by
  rw [threefoldSurfaceInclusion, ker_subschemeι]
  rfl

include hσ in
theorem dualFunctional_mono : Mono (dualFunctional σ) := by
  apply (L).dual.mono_of_ne_zero_to_unit
  intro h
  apply hσ
  unfold dualFunctional at h
  have hz := (Limits.comp_eq_zero_iff_of_epi _).mp h
  rw [← (dualHomUnitEquiv (L).obj).apply_symm_apply σ, hz, dualHomUnitEquiv_zero]

/-- Canonical identification of the ideal with the dual of the equation line. -/
def idealIso : (L).dual.obj ≅ (I).sheaf :=
  have := dualFunctional_mono σ hσ
  (dualFunctional σ).imageIdealSheafIso ≪≫
    eqToIso (congrArg sheaf (dualFunctional_ideal σ))

theorem idealIso_ι : (idealIso σ hσ).hom ≫ (I).sheafι = dualFunctional σ := by
  have := dualFunctional_mono σ hσ
  rw [idealIso, Iso.trans_hom, Category.assoc]
  exact (congrArg (_ ≫ ·) (cast_ι (dualFunctional_ideal σ))).trans
    (dualFunctional σ).imageIdealSheafIso_hom_ι

include hσ in
theorem surfaceCartier : (I).IsEffectiveCartier := by
  rw [threefoldSurfaceInclusion, ker_subschemeι]
  exact (threefoldSurface_cartier σ hσ).choose

theorem surfaceCartier_class :
    LineBundleClass.mk (surfaceCartier σ hσ).toInvertibleSheaf =
      (LineBundleClass.mk threefoldHyperplane ^ 3)⁻¹ := by
  have he : ∃ hi : (I).IsEffectiveCartier, LineBundleClass.mk hi.toInvertibleSheaf =
      (LineBundleClass.mk threefoldHyperplane ^ 3)⁻¹ := by
    rw [threefoldSurfaceInclusion, ker_subschemeι]
    exact threefoldSurface_cartier σ hσ
  exact he.choose_spec

/-- Functional defined by a variation of the equation. -/
def variation (s : Γ((L).obj, ⊤)) : (I).sheaf ⟶ 𝟙_ (A).Modules :=
  (idealIso σ hσ).inv ≫ dualFunctional ((L).obj.unitHomEquivTop.symm s)

theorem variation_equation :
    variation σ hσ ((L).obj.unitHomEquivTop σ) = (I).sheafι := by
  rw [variation, Equiv.symm_apply_apply, ← idealIso_ι σ hσ, Iso.inv_hom_id_assoc]

theorem variation_surjective : Function.Surjective (variation σ hσ) := by
  intro φ
  let e := eqToIso (InvertibleSheaf.dual_obj L)
  refine ⟨(L).obj.unitHomEquivTop (dualHomUnitEquiv (L).obj
    (e.inv ≫ (idealIso σ hσ).hom ≫ φ)), ?_⟩
  rw [variation, Equiv.symm_apply_apply, dualFunctional, Equiv.symm_apply_apply]
  exact (congrArg ((idealIso σ hσ).inv ≫ ·)
    (e.hom_inv_id_assoc _)).trans ((idealIso σ hσ).inv_hom_id_assoc _)

theorem variation_add (s t : Γ((L).obj, ⊤)) :
    variation σ hσ (s+t) = variation σ hσ s + variation σ hσ t := by
  let _ : MonoidalPreadditive (A).Modules := TauCeti.SheafOfModules.monoidalPreadditive (A).sheaf
  have ha : (L).obj.unitHomEquivTop.symm (s+t) =
      (L).obj.unitHomEquivTop.symm s + (L).obj.unitHomEquivTop.symm t := by
    apply (L).obj.unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply]
    have hadd (f g : LineSection L) : (L).obj.unitHomEquivTop (f+g) =
        (L).obj.unitHomEquivTop f + (L).obj.unitHomEquivTop g := by
      rw [unitHomEquivTop_apply, unitHomEquivTop_apply, unitHomEquivTop_apply]
      rfl
    rw [hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [variation, ha, dualFunctional, dualHomUnitEquiv_symm_apply,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

local instance : (A).Over (Spec (.of ℂ)) := abelianVarietyOver threefoldAbelianBase

theorem variation_smul (c : ℂ) (s : Γ((L).obj, ⊤)) :
    variation σ hσ (c • s) =
      variation σ hσ s ≫ globalSectionsSmul _ (baseRingToGlobalSections ℂ (A) c) := by
  let r := baseRingToGlobalSections ℂ (A) c
  have he : (L).obj.unitHomEquivTop.symm (c • s) =
      (L).obj.unitHomEquivTop.symm s ≫ globalSectionsSmul (L).obj r := by
    apply (L).obj.unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply, unitHomEquivTop_comp, Equiv.apply_symm_apply,
      base_smul_globalSections, globalSectionsSmul_app]
    have hf : (⊤ : (A).Opens).leTop.op = 𝟙 (Opposite.op (⊤ : (A).Opens)) :=
      Subsingleton.elim _ _
    rw [hf, (A).presheaf.map_id, CommRingCat.id_apply]
    exact ((L).obj.smul_apply r s).symm
  have hd : (dualHomUnitEquiv (L).obj).symm ((L).obj.unitHomEquivTop.symm (c • s)) =
      (dualHomUnitEquiv (L).obj).symm ((L).obj.unitHomEquivTop.symm s) ≫
        globalSectionsSmul _ r := by
    apply (dualHomUnitEquiv (L).obj).injective
    rw [Equiv.apply_symm_apply, he, dualHomUnitEquiv_comp_globalSectionsSmul,
      Equiv.apply_symm_apply]
  rw [variation, variation, dualFunctional, dualFunctional, hd, Category.assoc, Category.assoc]

end DKInequality.ThreefoldNegativePowers
