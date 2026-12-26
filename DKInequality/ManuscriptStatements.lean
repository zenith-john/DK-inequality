module

public import DKInequality.ProjectiveSpaceSmooth
public import DKInequality.ProductResolution

public import DKInequality.DerivedAffineSupport
public import DKInequality.CoherentDerived
public import DKInequality.HigherDimensional
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.IdealSheaf
public import TauCeti.AlgebraicGeometry.CartierDivisor.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic

/-! Target statements for the projective existence results of the manuscript. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section

namespace DKInequality

/-- A smooth integral projective complex variety of the specified dimension. -/
structure SmoothProjectiveComplex (n : ℕ) where
  scheme : Scheme.{0}
  toBase : scheme ⟶ Spec (.of ℂ)
  integral : IsIntegral scheme
  smoothDimension : SmoothOfRelativeDimension n toBase
  projective : letI : scheme.Over (Spec (.of ℂ)) := ⟨toBase⟩; scheme.IsProjectiveOver ℂ

namespace SmoothProjectiveComplex

instance {n : ℕ} (X : SmoothProjectiveComplex n) : IsIntegral X.scheme := X.integral

instance {n : ℕ} (X : SmoothProjectiveComplex n) : X.scheme.Over (Spec (.of ℂ)) :=
  ⟨X.toBase⟩

/-- The canonical sheaf is the top exterior power of relative differentials. -/
noncomputable def canonicalSheaf {n : ℕ} (X : SmoothProjectiveComplex n) : X.scheme.Modules :=
  (SheafOfModules.exteriorPower X.scheme.sheaf n).obj (X.scheme.relativeDifferentials ℂ)

/-- The canonical sheaf is the determinant of the cotangent bundle. -/
noncomputable def canonicalLineBundle {n : ℕ} (X : SmoothProjectiveComplex n) :
    InvertibleSheaf X.scheme := by
  have : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) := X.smoothDimension
  have : Smooth (X.scheme ↘ Spec (.of ℂ)) :=
    SmoothOfRelativeDimension.smooth n (X.scheme ↘ Spec (.of ℂ))
  exact (FiniteLocallyFreeSheaf.determinant X.scheme n).obj
    ⟨FiniteLocallyFreeSheaf.relativeDifferentials ℂ X.scheme,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
        (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ n)⟩

@[simp]
theorem canonicalLineBundle_obj {n : ℕ} (X : SmoothProjectiveComplex n) :
    X.canonicalLineBundle.obj = X.canonicalSheaf := by
  have : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) := X.smoothDimension
  have : Smooth (X.scheme ↘ Spec (.of ℂ)) :=
    SmoothOfRelativeDimension.smooth n (X.scheme ↘ Spec (.of ℂ))
  rw [canonicalLineBundle, FiniteLocallyFreeSheaf.determinant_obj_obj, canonicalSheaf]
  exact congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ X.scheme)

end SmoothProjectiveComplex

noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

noncomputable local instance complexSchemeModulesLinear (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

/-- A fully faithful complex-linear exact functor of the bounded coherent derived categories.
Exactness uses the shift and distinguished triangles inherited from the ambient categories. -/
def HasComplexDerivedEmbedding {n : ℕ} (X Y : SmoothProjectiveComplex n) : Prop :=
  ∃ (F : CoherentDerived X.scheme ⥤ CoherentDerived Y.scheme)
    (_ : F.Additive) (_ : F.Linear ℂ) (_ : F.CommShift ℤ),
    Nonempty F.FullyFaithful ∧ CoherentDerived.PreservesDistinguished F

/-- The existence of an exceptional object in the bounded coherent derived category. -/
def HasComplexExceptional {n : ℕ} (X : SmoothProjectiveComplex n) : Prop :=
  ∃ Q : CoherentDerived X.scheme, IsExceptional ℂ Q

/-- The given common resolution has canonical discrepancy class `rF`. Strictness is
the inequivalence of the two pulled-back canonical sheaves. -/
def CanonicalDifferenceAlong {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) (r : ℕ)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective) : Prop :=
  IsModification p ∧ IsModification q ∧
    p ≫ X.toBase = W.toBase ∧ q ≫ Y.toBase = W.toBase ∧
    IsIntegral hF.sectionsIdealSheaf.subscheme ∧
    Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
      (Scheme.Modules.pullback p).obj X.canonicalSheaf ⊗ (r • F).sheaf) ∧
    ¬ Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
      (Scheme.Modules.pullback p).obj X.canonicalSheaf)

/-- On the manuscript's projective roofs, strictness follows from the indicated positive
prime Cartier discrepancy. -/
theorem canonicalDifferenceAlong_of_iso {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) [IsModification p] [IsModification q]
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    {r : ℕ} (hr : r ≠ 0) (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective)
    [IsIntegral hF.sectionsIdealSheaf.subscheme]
    (hcan : Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
      (Scheme.Modules.pullback p).obj X.canonicalSheaf ⊗ (r • F).sheaf)) :
    CanonicalDifferenceAlong X Y W p q r F hF := by
  refine ⟨inferInstance, inferInstance, hp, hq, inferInstance, hcan, ?_⟩
  obtain ⟨e⟩ := hcan
  intro ⟨e'⟩
  have : W.scheme.IsProjectiveOver ℂ := W.projective
  have : IsProper W.toBase :=
    Scheme.IsProjectiveOver.isProper (R := ℂ) (X := W.scheme)
  have h := Scheme.CartierDivisor.IsEffective.not_nonempty_iso_tensor_nsmul hF W.toBase hr
    ((InvertibleSheaf.pullback p).obj X.canonicalLineBundle)
  rw [InvertibleSheaf.pullback_obj_obj, SmoothProjectiveComplex.canonicalLineBundle_obj] at h
  exact h ⟨e.symm ≪≫ e'⟩

/-- Existence of an effective prime Cartier divisor giving the strict canonical comparison. -/
def HasPrimeCanonicalDifference {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) (r : ℕ) : Prop :=
  ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
    CanonicalDifferenceAlong X Y W p q r F hF

/-- The existence assertion of (thm:main), including its categorical conclusions
and the prime discrepancy of (thm:global). -/
def PaperHigherDimensional : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ (X Y W : SmoothProjectiveComplex n) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q 1 ∧ HasComplexExceptional X ∧
        ¬ HasComplexExceptional Y ∧ ¬ HasComplexDerivedEmbedding X Y

/-- The existence assertion of (thm:three), including the discrepancy of (thm:three-general). -/
def PaperThreefold : Prop :=
  ∃ (X Y W : SmoothProjectiveComplex 3) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
    HasPrimeCanonicalDifference X Y W p q 2 ∧ ¬ HasComplexDerivedEmbedding X Y

/-- Geometric properties needed to regard the actual product `X × ℙᵐ` as a variety
of dimension `n + m`. -/
structure ProjectiveProductGeometry {n : ℕ} (X : SmoothProjectiveComplex n) (m : ℕ) : Prop where
  integral : IsIntegral (projectiveSpaceProduct X.toBase m)
  smoothDimension : SmoothOfRelativeDimension (n + m)
    (pullback.fst X.toBase (projectiveSpaceMap ℂ m) ≫ X.toBase)
  projective : let s := pullback.fst X.toBase (projectiveSpaceMap ℂ m) ≫ X.toBase
    letI : (projectiveSpaceProduct X.toBase m).Over (Spec (.of ℂ)) := ⟨s⟩
    (projectiveSpaceProduct X.toBase m).IsProjectiveOver ℂ

/-- Every actual product in the family has the required integrality, dimension and
projectivity over ℂ. -/
theorem projectiveProductGeometry {n : ℕ} (X : SmoothProjectiveComplex n) (m : ℕ) :
    ProjectiveProductGeometry X m := by
  have : SmoothOfRelativeDimension n X.toBase := X.smoothDimension
  have : Smooth X.toBase := SmoothOfRelativeDimension.smooth n X.toBase
  have : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.toBase
  have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  exact ⟨projectiveSpaceProduct_integral X.toBase m,
    projectiveSpaceProduct_smoothDimension X.toBase m,
    projectiveSpaceProduct_projective X.toBase m X.projective⟩

/-- The product with projective space, with its scheme and structural morphism fixed. -/
noncomputable def projectiveProductVariety {n : ℕ} (X : SmoothProjectiveComplex n) (m : ℕ)
    (h : ProjectiveProductGeometry X m) : SmoothProjectiveComplex (n + m) where
  scheme := projectiveSpaceProduct X.toBase m
  toBase := pullback.fst X.toBase (projectiveSpaceMap ℂ m) ≫ X.toBase
  integral := h.integral
  smoothDimension := h.smoothDimension
  projective := h.projective

noncomputable def projectiveProductVarietyMap {n : ℕ} {W X : SmoothProjectiveComplex n}
    (p : W.scheme ⟶ X.scheme) (hp : p ≫ X.toBase = W.toBase) (m : ℕ) :
    projectiveSpaceProduct W.toBase m ⟶ projectiveSpaceProduct X.toBase m :=
  pullback.lift (pullback.fst W.toBase (projectiveSpaceMap ℂ m) ≫ p)
    (pullback.snd W.toBase (projectiveSpaceMap ℂ m))
    (by rw [Category.assoc, hp, pullback.condition])

/-- The maps on the actual higher-dimensional roofs are cartesian lifts of the original maps. -/
theorem projectiveProductVarietyMap_cartesian {n : ℕ} {W X : SmoothProjectiveComplex n}
    (p : W.scheme ⟶ X.scheme) (hp : p ≫ X.toBase = W.toBase) (m : ℕ) :
    IsPullback (projectiveProductVarietyMap p hp m)
      (pullback.fst W.toBase (projectiveSpaceMap ℂ m))
      (pullback.fst X.toBase (projectiveSpaceMap ℂ m)) p := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback X.toBase (projectiveSpaceMap ℂ m)).flip
  · simpa only [projectiveProductVarietyMap, pullback.lift_snd, hp] using
      (IsPullback.of_hasPullback W.toBase (projectiveSpaceMap ℂ m)).flip
  · exact pullback.lift_fst _ _ _

theorem projectiveProductVarietyMap_over {n : ℕ} {W X : SmoothProjectiveComplex n}
    (p : W.scheme ⟶ X.scheme) (hp : p ≫ X.toBase = W.toBase) (m : ℕ) :
    projectiveProductVarietyMap p hp m ≫ pullback.fst X.toBase (projectiveSpaceMap ℂ m) ≫
      X.toBase = pullback.fst W.toBase (projectiveSpaceMap ℂ m) ≫ W.toBase := by
  rw [(projectiveProductVarietyMap_cartesian p hp m).w_assoc, hp]

@[reassoc]
theorem projectiveProductVarietyMap_snd {n : ℕ} {W X : SmoothProjectiveComplex n}
    (p : W.scheme ⟶ X.scheme) (hp : p ≫ X.toBase = W.toBase) (m : ℕ) :
    projectiveProductVarietyMap p hp m ≫ pullback.snd X.toBase (projectiveSpaceMap ℂ m) =
      pullback.snd W.toBase (projectiveSpaceMap ℂ m) :=
  pullback.lift_snd _ _ _

theorem projectiveProductVarietyMap_modification {n : ℕ} {W X : SmoothProjectiveComplex n}
    (p : W.scheme ⟶ X.scheme) (hp : p ≫ X.toBase = W.toBase) (m : ℕ) [IsModification p] :
    IsModification (projectiveProductVarietyMap p hp m) := by
  have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have : Smooth (projectiveSpaceMap ℂ m) :=
    SmoothOfRelativeDimension.smooth m (projectiveSpaceMap ℂ m)
  exact modification_of_open_baseChange (projectiveProductVarietyMap_cartesian p hp m)
    (pullback.fst W.toBase (projectiveSpaceMap ℂ m)).isOpenMap
    (pullback.fst X.toBase (projectiveSpaceMap ℂ m)).isOpenMap

/-- On the manuscript's product varieties, the Cartier divisor is cut out by
the pulled-back ideal of the original divisor. -/
theorem projectiveProductVariety_primeCartier {n : ℕ} (W : SmoothProjectiveComplex n)
    (m : ℕ) (hw : ProjectiveProductGeometry W m) (F : Scheme.CartierDivisor W.scheme)
    (hF : F.IsEffective) [IsIntegral hF.sectionsIdealSheaf.subscheme] :
    ∃ (Fm : Scheme.CartierDivisor (projectiveProductVariety W m hw).scheme) (hFm : Fm.IsEffective),
      hFm.sectionsIdealSheaf =
        hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
      IsIntegral hFm.sectionsIdealSheaf.subscheme := by
  have : W.scheme.IsProjectiveOver ℂ := W.projective
  have : IsProper W.toBase := Scheme.IsProjectiveOver.isProper (R := ℂ) (X := W.scheme)
  have : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.toBase
  exact projectiveSpaceProduct_primeCartier W.toBase F hF m

private theorem canonicalDiscrepancy_iff_picard {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) (F : Scheme.CartierDivisor W.scheme) :
    Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
      (Scheme.Modules.pullback p).obj X.canonicalSheaf ⊗ F.sheaf) ↔
    LineBundleClass.pullback q (LineBundleClass.mk Y.canonicalLineBundle) =
      LineBundleClass.pullback p (LineBundleClass.mk X.canonicalLineBundle) *
        LineBundleClass.mk F.toInvertibleSheaf := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_eq_mk_iff]
  let L := (InvertibleSheaf.pullback p).obj X.canonicalLineBundle
  let M := (InvertibleSheaf.pullback q).obj Y.canonicalLineBundle
  change _ ↔ Nonempty (M.obj ≅ (L.tensorProduct F.toInvertibleSheaf).obj)
  have hL : L.obj = (Scheme.Modules.pullback p).obj X.canonicalSheaf := by simp [L]
  have hM : M.obj = (Scheme.Modules.pullback q).obj Y.canonicalSheaf := by simp [M]
  rw [← hL, ← hM, ← F.toInvertibleSheaf_obj]
  let e := L.tensorProductObjIso F.toInvertibleSheaf
  exact ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ e.symm⟩, fun ⟨i⟩ ↦ ⟨i ≪≫ e⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The prime discrepancy on a fourfold roof pulls back to the indicated prime
discrepancy on every product roof once the canonical product formulas are given. -/
theorem projectiveProductVariety_canonicalDifference {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective)
    (hcan : CanonicalDifferenceAlong X Y W p q 1 F hF) (m : ℕ)
    (hx : ProjectiveProductGeometry X m) (hy : ProjectiveProductGeometry Y m)
    (hw : ProjectiveProductGeometry W m)
    (A : LineBundleClass
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (m + 1) → ℂ))))
    (hX : LineBundleClass.mk (projectiveProductVariety X m hx).canonicalLineBundle =
      LineBundleClass.pullback (pullback.fst X.toBase (projectiveSpaceMap ℂ m))
        (LineBundleClass.mk X.canonicalLineBundle) *
      LineBundleClass.pullback (pullback.snd X.toBase (projectiveSpaceMap ℂ m)) A)
    (hY : LineBundleClass.mk (projectiveProductVariety Y m hy).canonicalLineBundle =
      LineBundleClass.pullback (pullback.fst Y.toBase (projectiveSpaceMap ℂ m))
        (LineBundleClass.mk Y.canonicalLineBundle) *
      LineBundleClass.pullback (pullback.snd Y.toBase (projectiveSpaceMap ℂ m)) A) :
    ∃ (Fm : Scheme.CartierDivisor (projectiveProductVariety W m hw).scheme) (hFm : Fm.IsEffective),
      hFm.sectionsIdealSheaf =
        hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
      CanonicalDifferenceAlong (projectiveProductVariety X m hx) (projectiveProductVariety Y m hy)
        (projectiveProductVariety W m hw) (projectiveProductVarietyMap p hp m)
        (projectiveProductVarietyMap q hq m) 1 Fm hFm := by
  obtain ⟨hpMod, hqMod, _, _, hInt, hDisc, _⟩ := hcan
  obtain ⟨Fm, hFm, hEq, hFmInt⟩ := projectiveProductVariety_primeCartier W m hw F hF
  have hpModm : IsModification (projectiveProductVarietyMap p hp m) :=
    projectiveProductVarietyMap_modification p hp m
  have hqModm : IsModification (projectiveProductVarietyMap q hq m) :=
    projectiveProductVarietyMap_modification q hq m
  refine ⟨Fm, hFm, hEq, @canonicalDifferenceAlong_of_iso _ (projectiveProductVariety X m hx)
    (projectiveProductVariety Y m hy) (projectiveProductVariety W m hw)
    (projectiveProductVarietyMap p hp m) (projectiveProductVarietyMap q hq m) hpModm hqModm
    (projectiveProductVarietyMap_over p hp m) (projectiveProductVarietyMap_over q hq m)
    1 Nat.one_ne_zero Fm hFm hFmInt ?_⟩
  rw [one_nsmul] at hDisc ⊢
  have hb := (canonicalDiscrepancy_iff_picard X Y W p q F).mp hDisc
  apply (canonicalDiscrepancy_iff_picard (projectiveProductVariety X m hx)
    (projectiveProductVariety Y m hy) (projectiveProductVariety W m hw) _ _ _).mpr
  let π := pullback.fst W.toBase (projectiveSpaceMap ℂ m)
  have hd : LineBundleClass.pullback π (LineBundleClass.mk F.toInvertibleSheaf) =
      LineBundleClass.mk Fm.toInvertibleSheaf := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj,
      Scheme.CartierDivisor.toInvertibleSheaf_obj, Scheme.CartierDivisor.toInvertibleSheaf_obj]
    exact Scheme.CartierDivisor.IsEffective.nonempty_iso_pullback_of_comap hFm hF π hEq
  rw [hX, hY, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp, (projectiveProductVarietyMap_cartesian q hq m).w,
    (projectiveProductVarietyMap_cartesian p hp m).w, projectiveProductVarietyMap_snd,
    projectiveProductVarietyMap_snd, ← LineBundleClass.pullback_comp, hb,
    LineBundleClass.pullback_mul, hd, ← LineBundleClass.pullback_comp, mul_right_comm]

/-- The product-family assertion of (thm:global). Its schemes and resolution maps
are the products of a single fourfold pair and roof. -/
def PaperFourfoldProducts : Prop :=
  ∃ (X Y W : SmoothProjectiveComplex 4) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
    CanonicalDifferenceAlong X Y W p q 1 F hF ∧
    ∀ m : ℕ, ∃ (hx : ProjectiveProductGeometry X m) (hy : ProjectiveProductGeometry Y m)
      (hw : ProjectiveProductGeometry W m),
      let Xm := projectiveProductVariety X m hx
      let Ym := projectiveProductVariety Y m hy
      let Wm := projectiveProductVariety W m hw
      ∃ (Fm : Scheme.CartierDivisor Wm.scheme) (hFm : Fm.IsEffective),
        hFm.sectionsIdealSheaf =
          hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
        CanonicalDifferenceAlong Xm Ym Wm
          (projectiveProductVarietyMap p hp m) (projectiveProductVarietyMap q hq m) 1 Fm hFm ∧
          HasComplexExceptional Xm ∧ ¬ HasComplexExceptional Ym ∧ ¬ HasComplexDerivedEmbedding Xm Ym

/-- A single product family gives the examples in every dimension at least four. -/
theorem paperHigherDimensional_of_product_family (h : PaperFourfoldProducts) :
    PaperHigherDimensional := by
  obtain ⟨X, Y, W, p, q, hp, hq, F, hF, _, family⟩ := h
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 4 + m := ⟨n - 4, by omega⟩
  obtain ⟨hx, hy, hw, Fm, hFm, _, hcan, hcat⟩ := family m
  exact ⟨projectiveProductVariety X m hx, projectiveProductVariety Y m hy,
    projectiveProductVariety W m hw, projectiveProductVarietyMap p hp m,
    projectiveProductVarietyMap q hq m, ⟨Fm, hFm, hcan⟩, hcat⟩

end DKInequality
