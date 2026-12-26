module

public import DKInequality.FourfoldGeneralVertexNonempty
public import DKInequality.FourfoldRowLineClass
public import DKInequality.AbelianTwists
import all DKInequality.AbelianPolarizations

/-! Vanishing of sections on the two negative factors of the ideal of Σ in E³. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Scheme.{0}} [IsIntegral X]

theorem ideal_no_sections (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    (I : X.IdealSheafData) [Nonempty I.subscheme] : Subsingleton Γ(I.sheaf, ⊤) := by
  have h (s : Γ(I.sheaf, ⊤)) : (I.sheafι.app ⊤ s : Γ(X, ⊤)) = 0 := by
    let f := I.subschemeι.app ⊤
    have hz : f (I.sheafι.app ⊤ s) = 0 :=
      I.subschemeι_app_eq_zero_iff.mpr (I.sheafι_app_mem ⊤ s)
    by_contra hn
    obtain ⟨r,hr⟩ := (isField_of_universallyClosed ℂ p).mul_inv_cancel hn
    have hw := congrArg f hr
    rw [map_mul, hz, zero_mul, map_one] at hw
    change (0 : Γ(I.subscheme, ⊤)) = 1 at hw
    exact zero_ne_one hw
  exact ⟨fun s t ↦ I.sheafι_app_injective ⊤ ((h s).trans (h t).symm)⟩

theorem negative_no_sections {n : ℕ} (p : X ⟶ Spec (.of ℂ)) [IsProper p]
    [SmoothOfRelativeDimension n p] (hn : 0 < n) {L : InvertibleSheaf X}
    (hL : HasAffineNonvanishingCover L) : Subsingleton Γ(L.dual.obj, ⊤) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs,_⟩ := hL x
  let t : LineSection L := L.obj.unitHomEquivTop.symm s
  have hx : x ∉ (sectionZeroIdeal L t).support := by
    change x ∈ (sectionZeroIdeal L t).support.compl
    rw [← lineSectionOpen_eq_support_compl, lineSectionOpen]
    have he : t.app ⊤ (1 : Γ(X, ⊤)) = s :=
      (unitHomEquivTop_apply L.obj t).symm.trans (L.obj.unitHomEquivTop.apply_symm_apply s)
    rwa [he]
  obtain ⟨hI,hc⟩ := row_section_class L t x hx
  obtain ⟨y,hy⟩ := exists_common_zero_of_card_le (n := n) p hL
    (fun _ : Unit ↦ t) Finset.univ (by simpa using Nat.succ_le_of_lt hn)
  have hmem : y ∈ ((sectionZeroIdeal L t).support : Set X) := hy () (Finset.mem_univ _)
  rw [← Scheme.IdealSheafData.range_subschemeι] at hmem
  have : Nonempty (sectionZeroIdeal L t).subscheme := ⟨hmem.choose⟩
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hc.trans (LineBundleClass.inv_mk L))
  let u : L.dual.obj ≅ (sectionZeroIdeal L t).sheaf :=
    e.symm ≪≫ eqToIso hI.toInvertibleSheaf_obj
  have : Subsingleton ((sectionsFunctor ⊤).obj (sectionZeroIdeal L t).sheaf) :=
    ideal_no_sections p (sectionZeroIdeal L t)
  exact (ConcreteCategory.bijective_of_isIso ((sectionsFunctor ⊤).map u.hom)).1.subsingleton

local notation "E" => baseEllipticCurve
local notation "B" => baseEllipticCurve.prod baseEllipticCurve

abbrev negativeOne := (baseEllipticHyperplane.tensorPow 3).dual
abbrev negativeTwo :=
  ((prodHyperplane E E baseEllipticHyperplane baseEllipticHyperplane).tensorPow 3).dual

theorem negativeOne_no_sections : Subsingleton Γ(negativeOne.obj, ⊤) := by
  have : SmoothOfRelativeDimension 1 (E).toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ baseEllipticCurve_dim
  have : (E).toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from (E).toOver.hom]; infer_instance⟩
  exact negative_no_sections (n := 1) (E).toOver.hom (by decide)
    (baseEllipticHyperplane_hasAffineNonvanishingCover.tensorPow_succ 2)

theorem negativeTwo_no_sections : Subsingleton Γ(negativeTwo.obj, ⊤) := by
  have hd : (B).dim = 2 := by rw [AbelianVariety.dim_prod, baseEllipticCurve_dim]; norm_num
  have : SmoothOfRelativeDimension 2 (B).toOver.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ hd
  have : (B).toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from (B).toOver.hom]; infer_instance⟩
  exact negative_no_sections (n := 2) (B).toOver.hom (by decide)
    ((prodHyperplane_hasAffineNonvanishingCover E E baseEllipticHyperplane_hasAffineNonvanishingCover
      baseEllipticHyperplane_hasAffineNonvanishingCover).tensorPow_succ 2)

abbrev negativeProduct := prodHyperplane (B) E negativeTwo negativeOne

theorem negative_square :
    IsPullback (prodSectionSnd (B) E) (prodSectionFst (B) E) (E).toOver.hom (B).toOver.hom := by
  let e := eqToIso (AbelianVariety.prod_toScheme (B) E)
  apply IsPullback.flip
  exact IsPullback.of_iso_pullback ⟨by
    simp only [prodSectionFst, prodSectionSnd, Category.assoc, pullback.condition]⟩ e rfl rfl

theorem negativeProduct_class :
    LineBundleClass.mk negativeProduct = (LineBundleClass.mk threefoldHyperplane ^ 3)⁻¹ := by
  unfold negativeProduct negativeTwo negativeOne threefoldHyperplane prodHyperplane
  simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_mul,
    mul_pow, mul_inv]

theorem surface_ideal_iso (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) :
    Nonempty ((threefoldSurfaceInclusion σ).ker.sheaf ≅ negativeProduct.obj) := by
  obtain ⟨hI,hc⟩ := threefoldSurface_cartier σ hσ
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hc.trans negativeProduct_class.symm)
  rw [threefoldSurfaceInclusion, Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨eqToIso hI.toInvertibleSheaf_obj.symm ≪≫ e⟩

end DKInequality.InfinitesimalTwist
