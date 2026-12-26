module

public import DKInequality.ThreefoldSectionVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! Comparing Ext out of the structure sheaf and cohomology as vector spaces. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X : Scheme.{0}} [HasExt.{1} X.Modules] (k : Type) [Field k]
    [X.Over (Spec (.of k))]

local instance : Linear k X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of k))

abbrev unitModule (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
local notation "O" => unitModule X

/-- The scalar action from the ground field on morphisms from the unit
corresponds to the base action on global sections. -/
def unitHomBaseLinearEquiv (M : X.Modules) :
    (O ⟶ M) ≃ₗ[k] Γ(M, ⊤) where
  toFun v := M.unitHomEquivTop v
  invFun z := M.unitHomEquivTop.symm z
  left_inv v := M.unitHomEquivTop.symm_apply_apply v
  right_inv z := M.unitHomEquivTop.apply_symm_apply z
  map_add' v w := by
    rw [unitHomEquivTop_apply, unitHomEquivTop_apply, unitHomEquivTop_apply]
    rfl
  map_smul' a v := by
    let p := X ↘ Spec (.of k)
    let r := (Scheme.ΓSpecIso (.of k)).inv a
    change M.unitHomEquivTop ((schemeFunctionCenter p r).app _ ≫ v) = a • M.unitHomEquivTop v
    rw [show (schemeFunctionCenter p r).app _ ≫ v = v ≫ (schemeFunctionCenter p r).app M from
      ((schemeFunctionCenter p r).naturality v).symm, unitHomEquivTop_comp,
      base_smul_globalSections, baseRingToGlobalSections_apply]
    change p.appLE ⊤ ⊤ (by simp) r • M.unitHomEquivTop v = p.appTop r • M.unitHomEquivTop v
    rw [show p.appLE ⊤ ⊤ (by simp) = p.appTop from Scheme.Hom.appLE_eq_app _]

def extZeroUnitEquiv (M : X.Modules) :
    Ext.{1} O M 0 ≃ₗ[k] Cohomology M 0 :=
  (Ext.linearEquiv₀ (R := k)).trans ((unitHomBaseLinearEquiv k M).trans
    (cohomologyZeroBaseLinearEquiv k X M).symm)

/-- Naturality at degree zero fixes the kernel of the first connecting map. -/
theorem extZeroUnitEquiv_naturality {M N : X.Modules} (f : M ⟶ N) (z : Ext.{1} O M 0) :
    extZeroUnitEquiv k N (z.comp (Ext.mk₀ f) (add_zero 0)) =
      cohomologyMapBaseLinear k X f 0 (extZeroUnitEquiv k M z) := by
  obtain ⟨u,rfl⟩ := (Ext.mk₀_bijective O M).surjective z
  rw [Ext.mk₀_comp_mk₀]
  apply (cohomologyZeroBaseLinearEquiv k X N).injective
  rw [cohomologyZeroBaseLinearEquiv_naturality]
  simp only [extZeroUnitEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have he {P : X.Modules} (v : O ⟶ P) :
      Ext.linearEquiv₀ (R := k) (Ext.mk₀ v) = v :=
    (Ext.mk₀_bijective O P).injective (Ext.mk₀_linearEquiv₀_apply (R := k) _)
  rw [he, he]
  exact unitHomEquivTop_comp M u f

variable {S : ShortComplex X.Modules} (hS : S.ShortExact) [Injective S.X₂]

include hS in
theorem extδ_surjective (n : ℕ) :
    Function.Surjective (hS.extClass.postcompOfLinear k O (show n + 1 = n + 1 from rfl)) := by
  intro z
  exact Ext.covariant_sequence_exact₁ O hS z (Ext.eq_zero_of_injective _) rfl

/-- Ext¹ and H¹ are the same quotient of maps to the injective cokernel. -/
def extOneUnitEquiv (hS : S.ShortExact) :
    Ext.{1} O S.X₁ 1 ≃ₗ[k] Cohomology S.X₁ 1 := by
  let d := hS.extClass.postcompOfLinear k O (zero_add 1)
  let c := (cohomologyδBaseLinear k X hS 0 1 rfl).comp (extZeroUnitEquiv k S.X₃).toLinearMap
  have hs : Function.Surjective d := extδ_surjective k hS 0
  have hc : Function.Surjective c := by
    have ht : Function.Surjective (cohomologyδBaseLinear k X hS 0 1 rfl) := by
      rw [coe_cohomologyδBaseLinear]
      exact cohomologyδ_surjective_of_isFlasque hS 0 1 rfl
    exact ht.comp (extZeroUnitEquiv k S.X₃).surjective
  have he : LinearMap.ker d = LinearMap.ker c := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change z.comp hS.extClass (zero_add 1) = 0 ↔
      cohomologyδBaseLinear k X hS 0 1 rfl (extZeroUnitEquiv k S.X₃ z) = 0
    rw [exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS 0]
    constructor
    · intro hz
      obtain ⟨u, rfl⟩ := Ext.covariant_sequence_exact₃ O hS z (zero_add 1) hz
      exact ⟨_, (extZeroUnitEquiv_naturality k S.g u).symm⟩
    · rintro ⟨u, hu⟩
      obtain ⟨v, rfl⟩ := (extZeroUnitEquiv k S.X₂).surjective u
      rw [← extZeroUnitEquiv_naturality] at hu
      rw [← (extZeroUnitEquiv k S.X₃).injective hu, Ext.comp_assoc_of_second_deg_zero,
        hS.comp_extClass, Ext.comp_zero]
  exact (d.quotKerEquivOfSurjective hs).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (c.quotKerEquivOfSurjective hc))

/-- Further dimension shifts have no degree-zero term. -/
def extSuccUnitEquiv (hS : S.ShortExact) (n : ℕ) (e : Ext.{1} O S.X₃ (n+1) ≃ₗ[k] Cohomology S.X₃ (n+1)) :
    Ext.{1} O S.X₁ (n+2) ≃ₗ[k] Cohomology S.X₁ (n+2) := by
  let d := hS.extClass.postcompOfLinear k O (show n + 1 + 1 = n + 2 from rfl)
  have hd : Function.Bijective d := by
    refine ⟨(injective_iff_map_eq_zero d).mpr ?_, extδ_surjective k hS (n+1)⟩
    intro z hz
    obtain ⟨u,rfl⟩ := Ext.covariant_sequence_exact₃ O hS z rfl hz
    rw [Ext.eq_zero_of_injective u, Ext.zero_comp]
  let c := cohomologyδBaseLinear k X hS (n+1) (n+2) rfl
  have hc : Function.Bijective c := by
    unfold c
    rw [coe_cohomologyδBaseLinear]
    exact ⟨cohomologyδ_injective_of_isFlasque hS n,
      cohomologyδ_surjective_of_isFlasque hS _ _ _⟩
  exact (LinearEquiv.ofBijective d hd).symm.trans (e.trans (LinearEquiv.ofBijective c hc))

/-- The base-linear Ext-cohomology comparison in all degrees. -/
theorem nonempty_extUnitEquiv (M : X.Modules) (n : ℕ) :
    Nonempty (Ext.{1} O M n ≃ₗ[k] Cohomology M n) := by
  induction n generalizing M with
  | zero => exact ⟨extZeroUnitEquiv k M⟩
  | succ n ih =>
    let T := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hT : T.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel T.f) }
    have : Injective T.X₂ := inferInstanceAs (Injective (Injective.under M))
    cases n with
    | zero => exact ⟨extOneUnitEquiv k hT⟩
    | succ n => exact ⟨extSuccUnitEquiv k hT n (ih T.X₃).some⟩

end DKInequality.CoherentDerived

namespace DKInequality.ThreefoldDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules

variable (σ : LineSection threefoldSurfaceLine)

local notation "s" => threefoldSurfaceToComplex σ
local notation "S" => threefoldSurface σ
local notation "B" => threefoldExampleSource σ
local notation "x" => threefoldExampleSourceToComplex σ

/-- The ambient Ext group used for the section's Euler pairing is
the cohomology of the structure sheaf of the surface, over the ground field. -/
theorem section_ext_equiv (n : ℕ) :
    letI := schemeGroundFieldLinear x
    letI : (S).Over (Spec (.of ℂ)) := ⟨s⟩
    Nonempty (Ext.{1} (CoherentDerived.unitModule B) (sectionModule σ) n ≃ₗ[ℂ]
      Cohomology (CoherentDerived.unitModule S) n) := by
  let _ := schemeGroundFieldLinear x
  let _ : (B).Over (Spec (.of ℂ)) := ⟨x⟩
  let _ : (S).Over (Spec (.of ℂ)) := ⟨s⟩
  have : (sectionι σ).IsOver (Spec (.of ℂ)) := ⟨sectionι_over σ⟩
  obtain ⟨e⟩ := CoherentDerived.nonempty_extUnitEquiv ℂ (sectionModule σ) n
  exact ⟨e.trans ((sectionι σ).cohomologyPushforwardBaseLinearEquiv ℂ
    (CoherentDerived.unitModule S) n)⟩

end DKInequality.ThreefoldDerived