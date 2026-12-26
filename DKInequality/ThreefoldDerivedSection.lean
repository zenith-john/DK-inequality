module

public import DKInequality.ThreefoldDerivedResolution
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! The Ext groups from the section at infinity to a fiber on the source threefold. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "π" => TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)
local notation "j" => projectiveLine.infinitySection ℂ
local notation "L" => projectiveLine ℂ

theorem infinity_cartier : (j).ker.IsEffectiveCartier := by
  have hp := projectiveLine.smoothOfRelativeDimension ℂ
  have h := projectiveLine.infinitySection_over ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp h
  exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension j h).isEffectiveCartier

/-- All cohomology groups of the ideal of infinity on the projective
line vanish, by restriction of constants to the rational point. -/
theorem infinity_ideal_acyclic (n : ℕ) : Subsingleton (Cohomology (j).ker.sheaf n) := by
  have h := projectiveLine.infinitySection_over ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at h
  have : GeometricallyIntegral π := projectiveLine_geometricallyIntegral ℂ
  have : IsIso (π).appTop :=
    Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral π ⊤
  have : IsIso ((π).appTop ≫ (j).appTop) := by
    rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]
    infer_instance
  have : IsIso (j).appTop := IsIso.of_isIso_comp_left (π).appTop _
  refine CoherentDerived.closed_ideal_acyclic j (ConcreteCategory.bijective_of_isIso _) ?_ ?_ n
  · intro m
    let e := (cohomologyFunctor L (m + 1)).mapIso (Proj.unitIsoTwistingSheafZero
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)))
    have : Subsingleton ↑((cohomologyFunctor L (m + 1)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 0)) :=
      (Pi.basisFun ℂ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (m := 0) (by simp) (Nat.succ_pos m)
    exact e.addCommGroupIsoToAddEquiv.injective.subsingleton
  · intro m
    have : CompactSpace (L) := QuasiCompact.compactSpace_of_compactSpace π
    have : (L).IsSeparated := ⟨by rw [← terminal.comp_from π]; infer_instance⟩
    let M : (Spec (.of ℂ)).Modules := SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf
    have := Scheme.Modules.subsingleton_cohomology_succ_of_isAffine M m
    exact ((j).cohomologyPushforwardIsoOfCompactSpace M (m + 1)).addCommGroupIsoToAddEquiv.injective.subsingleton

variable (σ : LineSection threefoldSurfaceLine)
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "s" => threefoldSurfaceToComplex σ
local notation "x" => threefoldExampleSourceToComplex σ
local notation "X" => threefoldExampleSource σ

theorem section_cartier : (sectionι σ).ker.IsEffectiveCartier := by
  have hp := projectiveLine.smoothOfRelativeDimension ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have : SmoothOfRelativeDimension 1 (pullback.fst s π) := inferInstance
  exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (sectionι σ)
    (sectionι_fst σ)).isEffectiveCartier

/-- Triviality of the conormal line on the constant section. Its class
factors through the Picard group of the ground field. -/
theorem section_conormal_trivial :
    LineBundleClass.pullback (sectionι σ)
      (LineBundleClass.mk (section_cartier σ).toInvertibleSheaf) = 1 := by
  have h : ((j).ker.comap (pullback.snd s π)).IsEffectiveCartier := by
    rw [← section_ideal]
    exact section_cartier σ
  have hj : LineBundleClass.pullback j (LineBundleClass.mk infinity_cartier.toInvertibleSheaf) = 1 :=
    Subsingleton.elim _ _
  rw [LineBundleClass.mk_toInvertibleSheaf_congr (section_cartier σ) h (section_ideal σ),
    ← infinity_cartier.pullback_mk_toInvertibleSheaf h,
    LineBundleClass.pullback_comp, sectionι_snd, ← LineBundleClass.pullback_comp, hj,
    LineBundleClass.pullback_one]

theorem section_ideal_tensor_fiber_acyclic (n : ℕ) :
    Subsingleton (Cohomology ((sectionι σ).ker.sheaf ⊗ fiberModule σ b) n) := by
  have : CompactSpace (X) := QuasiCompact.compactSpace_of_compactSpace x
  have : (X).IsSeparated := ⟨by rw [← terminal.comp_from x]; infer_instance⟩
  exact CoherentDerived.tensorClosedIdeal_acyclic (fiberι σ b) _ (section_cartier σ)
    (by rw [section_ideal_on_fiber]; exact infinity_cartier)
    (by rw [section_ideal_on_fiber]; exact infinity_ideal_acyclic) n

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules

/-- Twisting the exact sequence of the section gives an Ext shift
against the structure sheaf of the fiber. -/
theorem nonempty_section_fiber_ext_equiv (n : ℕ) :
    letI := schemeGroundFieldLinear x
    Nonempty (Ext.{1} (sectionModule σ) (fiberModule σ b) (n + 1) ≃ₗ[ℂ]
      Ext.{1} (𝟙_ (X).Modules) (fiberModule σ b) n) := by
  let _ := schemeGroundFieldLinear x
  exact CoherentDerived.nonempty_ext_section_equiv (sectionι σ) ℂ (section_cartier σ)
    (section_conormal_trivial σ) (fiberModule σ b) (section_ideal_tensor_fiber_acyclic σ b) n

theorem section_fiber_ext_one :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ (Ext.{1} (sectionModule σ) (fiberModule σ b) 1) = 1 := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨e⟩ := nonempty_section_fiber_ext_equiv σ b 0
  exact (e.trans (Ext.linearEquiv₀ (R := ℂ))).finrank_eq.trans (structure_fiber_finrank σ b)

theorem section_fiber_ext_above (n : ℕ) :
    Subsingleton (Ext.{1} (sectionModule σ) (fiberModule σ b) (n + 2)) := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨e⟩ := nonempty_section_fiber_ext_equiv σ b (n + 1)
  have := CoherentDerived.subsingleton_ext_unit_of_cohomology (fiberModule σ b) n
    (fiberModule_cohomology_succ σ b n)
  exact e.injective.subsingleton

end DKInequality.ThreefoldDerived