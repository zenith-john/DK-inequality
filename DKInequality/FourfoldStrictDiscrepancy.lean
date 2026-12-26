module

public import DKInequality.FourfoldComponentJacobian
public import DKInequality.FourfoldPlaneCanonicalImage
import all DKInequality.ManuscriptStatements

/-! Strictness for nonempty effective discrepancies and their products.
Primeness is a separate assertion about the connectedness of the center. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} (X Y W : SmoothProjectiveComplex n)
  (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)

theorem strict_discrepancy_of_class {I : W.scheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) [Nonempty I.subscheme]
    (h : LineBundleClass.pullback q (LineBundleClass.mk Y.canonicalLineBundle) =
      LineBundleClass.pullback p (LineBundleClass.mk X.canonicalLineBundle) *
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) :
    ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = I ∧
      Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
        (Scheme.Modules.pullback p).obj X.canonicalSheaf ⊗ F.sheaf) ∧
      ¬ Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
        (Scheme.Modules.pullback p).obj X.canonicalSheaf) := by
  let F := Scheme.CartierDivisor.ofEffectiveCartier hI
  have hF := Scheme.CartierDivisor.isEffective_ofEffectiveCartier hI
  have hFI : hF.sectionsIdealSheaf = I :=
    (Scheme.CartierDivisor.IsEffective.sectionsIdealSheaf_eq_idealSheaf hF).trans
      (Scheme.CartierDivisor.idealSheaf_isEffective_ofEffectiveCartier hI)
  have : Nonempty hF.sectionsIdealSheaf.subscheme := by rw [hFI]; infer_instance
  have hc := (canonicalDiscrepancy_iff_picard X Y W p q F).mpr (by
    rw [h, ← show F.toLineBundleClass = LineBundleClass.mk F.toInvertibleSheaf from
      Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr ⟨eqToIso F.toInvertibleSheaf_obj.symm⟩]
    rw [show F.toLineBundleClass = _ from Scheme.CartierDivisor.toLineBundleClass_ofEffectiveCartier hI])
  refine ⟨F, hF, hFI, hc, ?_⟩
  obtain ⟨e⟩ := hc
  intro ⟨e'⟩
  have : W.scheme.IsProjectiveOver ℂ := W.projective
  have : IsProper W.toBase := Scheme.IsProjectiveOver.isProper (R := ℂ) (X := W.scheme)
  have ht := Scheme.CartierDivisor.IsEffective.not_nonempty_iso_tensor_nsmul hF W.toBase
    Nat.one_ne_zero ((InvertibleSheaf.pullback p).obj X.canonicalLineBundle)
  rw [one_nsmul, InvertibleSheaf.pullback_obj_obj, SmoothProjectiveComplex.canonicalLineBundle_obj] at ht
  exact ht ⟨e.symm ≪≫ e'⟩

theorem strict_product_of_class [IsModification p] [IsModification q]
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    {I : W.scheme.IdealSheafData} (hI : I.IsEffectiveCartier) [Nonempty I.subscheme]
    (h : LineBundleClass.pullback q (LineBundleClass.mk Y.canonicalLineBundle) =
      LineBundleClass.pullback p (LineBundleClass.mk X.canonicalLineBundle) *
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) (m : ℕ) :
    let Xm := projectiveProductVariety X m (projectiveProductGeometry X m)
    let Ym := projectiveProductVariety Y m (projectiveProductGeometry Y m)
    let Wm := projectiveProductVariety W m (projectiveProductGeometry W m)
    let pm := projectiveProductVarietyMap p hp m
    let qm := projectiveProductVarietyMap q hq m
    IsModification pm ∧ IsModification qm ∧
    ∃ (F : Scheme.CartierDivisor Wm.scheme) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = I.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
      Nonempty ((Scheme.Modules.pullback qm).obj Ym.canonicalSheaf ≅
        (Scheme.Modules.pullback pm).obj Xm.canonicalSheaf ⊗ F.sheaf) ∧
      ¬ Nonempty ((Scheme.Modules.pullback qm).obj Ym.canonicalSheaf ≅
        (Scheme.Modules.pullback pm).obj Xm.canonicalSheaf) := by
  intro Xm Ym Wm pm qm
  let π := pullback.fst W.toBase (projectiveSpaceMap ℂ m)
  have := projectiveSpaceMap_geometricallyIntegral ℂ m
  have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have : Smooth (projectiveSpaceMap ℂ m) := SmoothOfRelativeDimension.smooth m _
  have : Flat π := inferInstanceAs (Flat (pullback.fst W.toBase (projectiveSpaceMap ℂ m)))
  have hJ := hI.comap π
  have : Nonempty (I.comap π).subscheme := by
    obtain ⟨e⟩ := projectiveSpaceProduct_comap_subscheme W.toBase I m
    have hs : Surjective (pullback.fst (I.subschemeι ≫ W.toBase) (projectiveSpaceMap ℂ m)) :=
      inferInstance
    obtain ⟨x⟩ := (inferInstance : Nonempty I.subscheme)
    obtain ⟨y, _⟩ := hs.surj x
    exact ⟨e.inv y⟩
  refine ⟨projectiveProductVarietyMap_modification p hp m,
    projectiveProductVarietyMap_modification q hq m, strict_discrepancy_of_class Xm Ym Wm pm qm hJ ?_⟩
  have hd := hI.pullback_mk_toInvertibleSheaf hJ
  dsimp only [Xm, Ym, pm, qm]
  rw [projectiveProduct_canonicalClass, projectiveProduct_canonicalClass,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp, (projectiveProductVarietyMap_cartesian q hq m).w,
    (projectiveProductVarietyMap_cartesian p hp m).w, projectiveProductVarietyMap_snd,
    projectiveProductVarietyMap_snd, ← LineBundleClass.pullback_comp, h,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, hd,
    ← LineBundleClass.pullback_comp, mul_right_comm]

end DKInequality
