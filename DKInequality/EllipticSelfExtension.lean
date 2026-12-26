module

public import DKInequality.AbelianBases
public import DKInequality.ThreefoldSectionExt
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-! A nontrivial infinitesimal twist on the elliptic factors of the abelian bases. -/

open CategoryTheory MonoidalCategory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

attribute [local instance high] Scheme.functionFieldBaseAlgebra

theorem elliptic_one_cohomology {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial W.projModel).obj 1) = 1 := by
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) := by
    rw [WeierstrassCurve.over_projModel]; infer_instance
  have : IsProper (W.projModel ↘ Spec (.of k)) := by
    rw [WeierstrassCurve.over_projModel]; infer_instance
  rw [← Scheme.genus_def, Scheme.genus_eq_genus_functionField_of_smooth,
    ← genus_eq_of_ringEquiv (RingEquiv.refl k) W.projModelFunctionFieldEquiv
      (WeierstrassCurve.projModelFunctionFieldEquiv_algebraMap W)]
  exact W.toAffine.genus_functionField

theorem elliptic_factor_nonvanishing :
    Nontrivial (Cohomology (𝟙_ baseEllipticCurve.toScheme.Modules) 1) := by
  rw [baseEllipticCurve, WeierstrassCurve.toAbelianVariety_toScheme]
  have h := elliptic_one_cohomology baseWeierstrassCurve
  rw [finrank_cohomology_congr ℂ (InvertibleSheaf.trivialObjIsoUnit _) 1] at h
  exact Module.nontrivial_of_finrank_pos (by rw [h]; decide : 0 < Module.finrank ℂ _)

theorem exists_nonsplit_extension {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [HasExt.{1} C] (M : C) (h : Nontrivial (Ext.{1} M M 1)) :
    ∃ (V : C) (a : M ⟶ V) (b : V ⟶ M) (w : a ≫ b = 0),
      (ShortComplex.mk a b w).ShortExact ∧ ¬ IsSplitEpi b := by
  obtain ⟨e, he⟩ := exists_ne (0 : Ext.{1} M M 1)
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ M hS e
    (Ext.eq_zero_of_injective _) (show 0 + 1 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective M S.X₃).surjective x
  refine ⟨_, (S.pull f).f, (S.pull f).g, (S.pull f).zero, hS.pull f, ?_⟩
  intro hs
  let l := section_ (S.pull f).g ≫ pullback.snd f S.g
  have hl : l ≫ S.g = f := by
    unfold l
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ f) (IsSplitEpi.id (S.pull f).g)).trans (Category.id_comp f)
  apply he
  rw [← hx, ← hl, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (a₂₃ := 1) _ _ _ rfl rfl rfl,
    hS.comp_extClass, Ext.comp_zero]

theorem exists_elliptic_nonsplit_extension :
    let O := 𝟙_ baseEllipticCurve.toScheme.Modules
    ∃ (V : baseEllipticCurve.toScheme.Modules) (a : O ⟶ V) (b : V ⟶ O) (w : a ≫ b = 0),
      (ShortComplex.mk a b w).ShortExact ∧ ¬ IsSplitEpi b := by
  let X := baseEllipticCurve.toScheme
  let _ : X.Over (Spec (.of ℂ)) := ⟨baseEllipticCurve.toOver.hom⟩
  let _ : HasExt.{1} X.Modules := HasExt.standard X.Modules
  apply exists_nonsplit_extension
  have := elliptic_factor_nonvanishing
  exact (CoherentDerived.nonempty_extUnitEquiv ℂ (𝟙_ X.Modules) 1).some.symm.injective.nontrivial

end DKInequality
