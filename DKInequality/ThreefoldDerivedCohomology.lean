module

public import DKInequality.ThreefoldDerivedObjects
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Cohomology vanishing and morphisms from the structure sheaf in degree zero. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace CoherentDerived

variable {X : Scheme.{0}} [HasExt.{1} X.Modules]

/-- A vanishing cohomology group gives the vanishing of the corresponding
Ext group out of the structure sheaf. Dimension shifting uses the same
injective embedding on both sides. -/
theorem subsingleton_ext_unit_of_cohomology (M : X.Modules) (n : ℕ)
    (h : Subsingleton (Cohomology M (n + 1))) :
    Subsingleton (Ext.{1} (show X.Modules from SheafOfModules.unit X.ringCatSheaf) M (n + 1)) := by
  induction n generalizing M with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _) rfl
    let v := Ext.homEquiv₀ w
    obtain ⟨r, hr⟩ := sections_surjective hS h (S.X₃.unitHomEquivTop v)
    let t := S.X₂.unitHomEquivTop.symm r
    have ht : t ≫ S.g = Ext.homEquiv₀ w := by
      apply S.X₃.unitHomEquivTop.injective
      rw [Scheme.Modules.unitHomEquivTop_comp, show S.X₂.unitHomEquivTop t = r from
        S.X₂.unitHomEquivTop.apply_symm_apply _, hr]
    rw [← Ext.mk₀_homEquiv₀_apply w, ← ht, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    have h' : Subsingleton (Cohomology S.X₃ (n + 1)) :=
      (cohomologyδ_injective_of_isFlasque hS n).subsingleton
    have := ih S.X₃ h'
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    obtain ⟨w, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _) rfl
    rw [Subsingleton.elim w 0, Ext.zero_comp]

omit [HasExt.{1} X.Modules] in
/-- Morphisms from the unit to a pushforward when the global functions
on the source are exactly the ground field. -/
theorem finrank_unit_pushforward {k : Type} [Field k] {Z : Scheme.{0}}
    (x : X ⟶ Spec (.of k)) (i : Z ⟶ X) (π : Z ⟶ Spec (.of k))
    (hi : i ≫ x = π) [IsIntegral Z] [IsIso π.appTop] :
    letI := schemeGroundFieldLinear x
    Module.finrank k ((show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) = 1 := by
  let _ := schemeGroundFieldLinear x
  let M := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
  let v := M.unitHomEquivTop.symm (1 : Γ(Z, ⊤))
  apply finrank_eq_one_iff'.mpr
  refine ⟨v, ?_, fun w ↦ ?_⟩
  · intro hv
    have h := congrArg M.unitHomEquivTop hv
    rw [Scheme.Modules.unitHomEquivTop_zero] at h
    exact (one_ne_zero : (1 : Γ(Z, ⊤)) ≠ 0)
      ((M.unitHomEquivTop.apply_symm_apply _).symm.trans h)
  · let f := (Scheme.ΓSpecIso (.of k)).inv ≫ (π).appTop
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso f).surjective
      (show Γ(Z, ⊤) from M.unitHomEquivTop w)
    refine ⟨c, M.unitHomEquivTop.injective ?_⟩
    let a := (Scheme.ΓSpecIso (.of k)).inv c
    change M.unitHomEquivTop ((schemeFunctionCenter x a).app _ ≫ v) = _
    rw [show (schemeFunctionCenter x a).app _ ≫ v = v ≫ (schemeFunctionCenter x a).app M from
      ((schemeFunctionCenter x a).naturality v).symm, Scheme.Modules.unitHomEquivTop_comp]
    rw [show M.unitHomEquivTop v = (1 : Γ(Z, ⊤)) from
      M.unitHomEquivTop.apply_symm_apply _]
    change i.appTop ((x).appLE ⊤ ⊤ (by simp) a) * (1 : Γ(Z, ⊤)) = _
    rw [mul_one, show x.appLE ⊤ ⊤ (by simp) = x.appTop from Scheme.Hom.appLE_eq_app _, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, hi]
    exact hc

end CoherentDerived

namespace ThreefoldDerived

variable (σ : LineSection threefoldSurfaceLine)
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

/-- The pushforward of the structure sheaf of the fiber. -/
abbrev fiberModule : (threefoldExampleSource σ).Modules :=
  (Scheme.Modules.pushforward (fiberι σ b)).obj (SheafOfModules.unit (projectiveLine ℂ).ringCatSheaf)

/-- Higher cohomology of the structure sheaf of the fiber vanishes on the
product by affine pushforward and projective line cohomology. -/
theorem fiberModule_cohomology_succ (n : ℕ) :
    Subsingleton (Cohomology (fiberModule σ b) (n + 1)) := by
  let L := projectiveLine ℂ
  let M : L.Modules := SheafOfModules.unit L.ringCatSheaf
  have : CompactSpace (threefoldExampleSource σ) :=
    QuasiCompact.compactSpace_of_compactSpace (threefoldExampleSourceToComplex σ)
  have : (threefoldExampleSource σ).IsSeparated :=
    ⟨by rw [← terminal.comp_from (threefoldExampleSourceToComplex σ)]; infer_instance⟩
  let e := (fiberι σ b).cohomologyPushforwardIsoOfCompactSpace M (n + 1) ≪≫
    (cohomologyFunctor L (n + 1)).mapIso (Proj.unitIsoTwistingSheafZero
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)))
  have : Subsingleton ↑((cohomologyFunctor L (n + 1)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 0)) :=
    (Pi.basisFun ℂ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := 0) (by simp) (Nat.succ_pos n)
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

local instance : IsLocallyNoetherian (threefoldExampleSource σ) :=
  LocallyOfFiniteType.isLocallyNoetherian (threefoldExampleSourceToComplex σ)

local notation "X" => threefoldExampleSource σ
local notation "π" => TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)
local notation "x" => threefoldExampleSourceToComplex σ

/-- The inclusion of the fiber is over the ground field. -/
theorem fiberι_over : fiberι σ b ≫ x = π := by
  unfold threefoldExampleSourceToComplex
  rw [← Category.assoc, fiberι_fst, Category.assoc]
  erw [show b.left ≫ threefoldSurfaceToComplex σ = 𝟙 _ from Over.w b, Category.comp_id]

local notation "s" => threefoldSurfaceToComplex σ

/-- The fiber is obtained by base change from the specified point. -/
theorem fiberι_cartesian :
    IsPullback (fiberι σ b) π (pullback.fst s π) b.left := by
  refine IsPullback.of_right ?_ (fiberι_fst σ b) (IsPullback.of_hasPullback s π).flip
  rw [fiberι_snd, show b.left ≫ s = 𝟙 _ from Over.w b]
  exact IsPullback.id_horiz π

/-- The section is the base change of the point at infinity. -/
theorem sectionι_cartesian :
    IsPullback (sectionι σ) s (pullback.snd s π) (projectiveLine.infinitySection ℂ) := by
  have h := projectiveLine.infinitySection_over ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at h
  refine IsPullback.of_right ?_ (sectionι_snd σ) (IsPullback.of_hasPullback s π)
  rw [sectionι_fst, h]
  exact IsPullback.id_horiz s

theorem section_ideal :
    (sectionι σ).ker = (projectiveLine.infinitySection ℂ).ker.comap (pullback.snd s π) :=
  Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (sectionι_cartesian σ)

theorem fiber_ideal :
    (fiberι σ b).ker = b.left.ker.comap (pullback.fst s π) := by
  have : IsClosedImmersion b.left := b.left.isClosedImmersion_of_comp_eq_id
    (show b.left ≫ s = 𝟙 _ from Over.w b)
  exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (fiberι_cartesian σ b)

/-- Scheme-theoretic intersection of the section with a fiber. -/
theorem section_fiber_cartesian :
    IsPullback b.left (projectiveLine.infinitySection ℂ) (sectionι σ) (fiberι σ b) := by
  have h := projectiveLine.infinitySection_over ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at h
  have hp : IsPullback (projectiveLine.infinitySection ℂ ≫ π) b.left b.left
      (sectionι σ ≫ pullback.fst s π) := by
    rw [h, sectionι_fst]
    exact IsPullback.id_horiz b.left
  exact (hp.of_right (section_meets_fiber σ b).symm (fiberι_cartesian σ b).flip).flip

theorem section_ideal_on_fiber :
    (sectionι σ).ker.comap (fiberι σ b) = (projectiveLine.infinitySection ℂ).ker :=
  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (section_fiber_cartesian σ b).flip).symm

theorem fiber_ideal_on_section :
    (fiberι σ b).ker.comap (sectionι σ) = b.left.ker :=
  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (section_fiber_cartesian σ b)).symm

/-- On a projective line over the ground field every section of its
structure sheaf is a scalar multiple of one. -/
theorem structure_fiber_finrank :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ ((show (X).Modules from SheafOfModules.unit (X).ringCatSheaf) ⟶ fiberModule σ b) = 1 := by
  let _ := schemeGroundFieldLinear x
  have : GeometricallyIntegral π := projectiveLine_geometricallyIntegral ℂ
  have : IsIso (π).appTop :=
    Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral π ⊤
  exact CoherentDerived.finrank_unit_pushforward x (fiberι σ b) π (fiberι_over σ b)

/-- The degree-zero object of the structure sheaf pairs with the fiber
with Euler characteristic one. -/
theorem structure_fiber_euler :
    letI := schemeGroundFieldLinear x
    homEuler ℂ (structureObj σ) (fiber σ b) = 1 := by
  let _ := schemeGroundFieldLinear x
  have h := CoherentDerived.homEuler_single_of_higher_vanish ℂ
    (SheafOfModules.unit (X).ringCatSheaf) (fiberModule σ b) (fun n ↦
      CoherentDerived.subsingleton_ext_unit_of_cohomology (fiberModule σ b) n
        (fiberModule_cohomology_succ σ b n))
  exact h.trans (by rw [structure_fiber_finrank σ b]; rfl)

end ThreefoldDerived
end DKInequality
