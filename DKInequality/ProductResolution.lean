module

public import DKInequality.HigherDimensional
public import DKInequality.ProjectiveSpaceSmooth
public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.IdealSheaf
public import TauCeti.AlgebraicGeometry.CartierDivisor.Principal
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! Products of the modifications and exceptional divisors in the manuscript. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open MonoidalCategory

public section
noncomputable section
namespace DKInequality

universe u

/-- In a cartesian square, a modification remains a modification when the
two projections of the square are open maps. -/
theorem modification_of_open_baseChange {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {p : X' ⟶ X} {q : Y' ⟶ Y}
    (h : IsPullback f' p q f) [hf : IsModification f]
    (hp : IsOpenMap p) (hq : IsOpenMap q) : IsModification f' := by
  refine
    { toIsProper := MorphismProperty.of_isPullback h.flip hf.toIsProper
      exists_isIso_morphismRestrict := ?_ }
  obtain ⟨U, hU, hpre, hIso⟩ := hf.exists_isIso_morphismRestrict
  have hw : f' ⁻¹ᵁ (q ⁻¹ᵁ U) = p ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]
  refine ⟨q ⁻¹ᵁ U, hU.preimage hq, hw.symm ▸ hpre.preimage hp, ?_⟩
  have hr := Scheme.Hom.isPullback_resLE h
    (US := U) (UX := q ⁻¹ᵁ U) (UT := f ⁻¹ᵁ U) (UY := f' ⁻¹ᵁ (q ⁻¹ᵁ U))
    le_rfl le_rfl (by rw [← hw, inf_idem])
  have hfres : IsIso (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact hIso
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  exact hr.isIso_fst_of_isIso hfres

variable {k : Type} [Field k]

/-- The maps on the product roofs in (thm:global) are again modifications. -/
theorem projectiveSpaceProductMap_modification {X Y : Scheme} (y : Y ⟶ Spec (.of k))
    (f : X ⟶ Y) [IsModification f] (m : ℕ) :
    IsModification (projectiveSpaceProductMap y f m) := by
  have : SmoothOfRelativeDimension m (projectiveSpaceMap k m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension k m
  have : Smooth (projectiveSpaceMap k m) :=
    SmoothOfRelativeDimension.smooth m (projectiveSpaceMap k m)
  exact modification_of_open_baseChange (projectiveSpaceProductMap_cartesian y f m)
    (pullback.fst (f ≫ y) (projectiveSpaceMap k m)).isOpenMap
    (pullback.fst y (projectiveSpaceMap k m)).isOpenMap

namespace Scheme.CartierDivisor

variable {X : Scheme} [IsIntegral X] {D : Scheme.CartierDivisor X}

/-- The two ideal-sheaf descriptions use the same local condition on sections. -/
theorem IsEffective.sectionsIdealSheaf_eq_idealSheaf (hD : D.IsEffective) :
    hD.sectionsIdealSheaf = hD.idealSheaf := by
  ext U a
  rw [hD.mem_sectionsIdealSheaf_ideal_iff, ← Scheme.IdealSheafData.sections_eq_ideal,
    hD.mem_idealSheaf_sections_iff]

/-- A nonzero effective Cartier divisor on a universally closed integral scheme over a
field has nontrivial line-bundle class. -/
theorem IsEffective.toLineBundleClass_ne_one (hD : D.IsEffective)
    (x : X ⟶ Spec (.of k)) [UniversallyClosed x] (hne : D ≠ 0) :
    D.toLineBundleClass ≠ 1 := by
  intro h
  obtain ⟨f, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp h
  obtain ⟨a, ha⟩ := (Scheme.CartierDivisor.isEffective_principalCartierDivisor_iff f).mp hD
  have ha₀ : a ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at ha
    exact f.ne_zero ha.symm
  obtain ⟨b, hb⟩ := (isField_of_universallyClosed k x).mul_inv_cancel ha₀
  let u : Γ(X, (⊤ : X.Opens))ˣ := ⟨a, b, hb, (mul_comm b a).trans hb⟩
  have hf : Units.map (X.germToFunctionField (⊤ : X.Opens)).hom u = f := Units.ext ha
  exact hne (hf ▸ Scheme.principalCartierDivisor_regularUnitToFunctionField X u)

omit [IsIntegral X] in
private theorem support_ne_bot_of_nonempty_subscheme (I : X.IdealSheafData)
    [Nonempty I.subscheme] : I.support ≠ ⊥ := by
  intro h
  have hr : Set.range I.subschemeι = ∅ := by
    rw [I.range_subschemeι, h]
    rfl
  obtain ⟨z⟩ := (inferInstance : Nonempty I.subscheme)
  exact Set.notMem_empty _ (hr ▸ Set.mem_range_self z)

/-- Positive multiples of an effective Cartier divisor have the same support. In
particular, their line-bundle classes are nontrivial if the support is nonempty. -/
theorem IsEffective.toLineBundleClass_nsmul_ne_one (hD : D.IsEffective)
    (x : X ⟶ Spec (.of k)) [UniversallyClosed x]
    [Nonempty hD.sectionsIdealSheaf.subscheme] {r : ℕ} (hr : r ≠ 0) :
    (r • D).toLineBundleClass ≠ 1 := by
  let I := hD.idealSheaf
  let hI : I.IsEffectiveCartier := hD.isEffectiveCartier_idealSheaf
  let hJ : (I ^ r).IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hI r
  have hEq : Scheme.CartierDivisor.ofEffectiveCartier hJ = r • D :=
    (Scheme.CartierDivisor.ofEffectiveCartier_pow hI r).trans
      (congrArg (r • ·) (Scheme.CartierDivisor.ofEffectiveCartier_isEffectiveCartier_idealSheaf hD))
  rw [← hEq]
  let hE := Scheme.CartierDivisor.isEffective_ofEffectiveCartier hJ
  apply IsEffective.toLineBundleClass_ne_one hE x
  intro hz
  have eq_top_of_zero {E : Scheme.CartierDivisor X} (h : E = 0) (he : E.IsEffective) :
      he.idealSheaf = ⊤ := by
    subst E
    exact he.idealSheaf_zero
  have htop : I ^ r = ⊤ :=
    (Scheme.CartierDivisor.idealSheaf_isEffective_ofEffectiveCartier hJ).symm.trans
      (eq_top_of_zero hz hE)
  apply support_ne_bot_of_nonempty_subscheme hD.sectionsIdealSheaf
  rw [IsEffective.sectionsIdealSheaf_eq_idealSheaf hD, ← I.support_pow r hr, htop,
    Scheme.IdealSheafData.support_top]

/-- Twisting an invertible sheaf by a positive multiple of a nonempty effective
Cartier divisor changes its isomorphism class on a proper integral scheme. -/
theorem IsEffective.not_nonempty_iso_tensor_nsmul (hD : D.IsEffective)
    (x : X ⟶ Spec (.of k)) [UniversallyClosed x]
    [Nonempty hD.sectionsIdealSheaf.subscheme] {r : ℕ} (hr : r ≠ 0)
    (L : InvertibleSheaf X) : ¬ Nonempty (L.obj ⊗ (r • D).sheaf ≅ L.obj) := by
  intro ⟨e⟩
  have h := (LineBundleClass.mk_eq_mk_iff (L := L.tensorProduct (r • D).toInvertibleSheaf)
    (K := L)).mpr ⟨(L.tensorProductObjIso (r • D).toInvertibleSheaf) ≪≫
      (Iso.refl L.obj ⊗ᵢ eqToIso (r • D).toInvertibleSheaf_obj) ≪≫ e⟩
  rw [LineBundleClass.mk_tensorProduct] at h
  have htriv := mul_left_cancel (h.trans (mul_one (LineBundleClass.mk L)).symm)
  apply IsEffective.toLineBundleClass_nsmul_ne_one hD x hr
  rw [← htriv]
  exact Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
    ⟨eqToIso (r • D).toInvertibleSheaf_obj.symm⟩

/-- The divisor sheaf of an effective Cartier inverse image is the pullback of the
original divisor sheaf. -/
theorem IsEffective.nonempty_iso_pullback_of_comap {Y : Scheme} [IsIntegral Y]
    {E : Scheme.CartierDivisor Y} (hD : D.IsEffective) (hE : E.IsEffective) (g : X ⟶ Y)
    (h : hD.sectionsIdealSheaf = hE.sectionsIdealSheaf.comap g) :
    Nonempty ((Scheme.Modules.pullback g).obj E.sheaf ≅ D.sheaf) := by
  let hJ : (hE.sectionsIdealSheaf.comap g).IsEffectiveCartier :=
    h ▸ hD.isEffectiveCartier_sectionsIdealSheaf
  have hclass : LineBundleClass.mk hJ.toInvertibleSheaf = D.toLineBundleClass⁻¹ := by
    rw [← hD.mk_toInvertibleSheaf_sectionsIdealSheaf,
      LineBundleClass.mk_eq_mk_iff, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj, ← h]
    exact ⟨Iso.refl _⟩
  have hp := hE.isEffectiveCartier_sectionsIdealSheaf.pullback_mk_toInvertibleSheaf hJ
  rw [hE.mk_toInvertibleSheaf_sectionsIdealSheaf, hclass, LineBundleClass.pullback_inv,
    inv_inj] at hp
  have hmk : ∀ F : Scheme.CartierDivisor Y, F.toLineBundleClass =
      LineBundleClass.mk F.toInvertibleSheaf := fun F ↦
    Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr ⟨eqToIso F.toInvertibleSheaf_obj.symm⟩
  rw [hmk E, LineBundleClass.pullback_mk, eq_comm,
    Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff, InvertibleSheaf.pullback_obj_obj,
    Scheme.CartierDivisor.toInvertibleSheaf_obj] at hp
  obtain ⟨e⟩ := hp
  exact ⟨e.symm⟩

end Scheme.CartierDivisor

/-- The scheme cut out by the pulled-back ideal is the product of the original closed
subscheme with the projective factor. -/
theorem projectiveSpaceProduct_comap_subscheme {X : Scheme} (x : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) (m : ℕ) :
    Nonempty ((I.comap (pullback.fst x (projectiveSpaceMap k m))).subscheme ≅
      projectiveSpaceProduct (I.subschemeι ≫ x) m) :=
  ⟨(I.isPullback_subschemeMap_comap x
    (IsPullback.of_hasPullback x (projectiveSpaceMap k m))).isoPullback⟩

/-- Product with projective space preserves the actual effective prime Cartier divisor,
with the scheme structure defined by pullback of its original ideal. -/
theorem projectiveSpaceProduct_primeCartier {X : Scheme} (x : X ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] (D : Scheme.CartierDivisor X) (hD : D.IsEffective)
    [IsIntegral hD.sectionsIdealSheaf.subscheme] (m : ℕ) :
    letI : IsIntegral (projectiveSpaceProduct x m) := projectiveSpaceProduct_integral x m
    ∃ (F : Scheme.CartierDivisor (projectiveSpaceProduct x m)) (hF : F.IsEffective),
      hF.sectionsIdealSheaf = hD.sectionsIdealSheaf.comap
        (pullback.fst x (projectiveSpaceMap k m)) ∧ IsIntegral hF.sectionsIdealSheaf.subscheme := by
  let I := hD.sectionsIdealSheaf
  let p := pullback.fst x (projectiveSpaceMap k m)
  have : SmoothOfRelativeDimension m (projectiveSpaceMap k m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension k m
  have : Smooth (projectiveSpaceMap k m) :=
    SmoothOfRelativeDimension.smooth m (projectiveSpaceMap k m)
  have : Flat p := inferInstanceAs (Flat (pullback.fst x (projectiveSpaceMap k m)))
  have : IsIntegral (projectiveSpaceProduct x m) := projectiveSpaceProduct_integral x m
  let hJ : (I.comap p).IsEffectiveCartier := hD.isEffectiveCartier_sectionsIdealSheaf.comap p
  let F := Scheme.CartierDivisor.ofEffectiveCartier hJ
  let hF := Scheme.CartierDivisor.isEffective_ofEffectiveCartier hJ
  have hEq : hF.sectionsIdealSheaf = I.comap p :=
    (Scheme.CartierDivisor.IsEffective.sectionsIdealSheaf_eq_idealSheaf hF).trans
      (Scheme.CartierDivisor.idealSheaf_isEffective_ofEffectiveCartier hJ)
  refine ⟨F, hF, hEq, ?_⟩
  rw [hEq]
  obtain ⟨e⟩ := projectiveSpaceProduct_comap_subscheme x I m
  have : IsIntegral I.subscheme := inferInstanceAs (IsIntegral hD.sectionsIdealSheaf.subscheme)
  have : IsLocallyNoetherian I.subscheme := by
    exact LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : IsIntegral (projectiveSpaceProduct (I.subschemeι ≫ x) m) :=
    projectiveSpaceProduct_integral (I.subschemeι ≫ x) m
  exact IsIntegral.of_isIso e.inv

end DKInequality
end
