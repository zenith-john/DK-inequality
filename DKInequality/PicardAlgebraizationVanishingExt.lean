module

public import DKInequality.PicardAlgebraizationVanishingBase
import DKInequality.BundleHomEuler

/-! Negative-twist vanishing by a presentation of the dual. This uses
only vanishing for the powers of H, without surface Serre duality. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Abelian TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFiniteness
open DKInequality.CoherentDerived

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option quotPrecheck false
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [HasExt.{1} X.Modules]
local instance : Linear ℂ X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

/-- Ext from the dual of a line is cohomology after tensoring by that line. -/
theorem ext_line_iff (L : InvertibleSheaf X) (M : X.Modules) (j : ℕ) :
    Subsingleton (Ext.{1} L.dual.obj M j) ↔ Subsingleton (Cohomology (L.obj ⊗ M) j) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
  obtain ⟨e⟩ := bundle_ext_cohomology ℂ E M j
  have he : LineBundleClass.mk L.dual.dual = LineBundleClass.mk L := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
  let d : (FiniteLocallyFreeSheaf.dual E).obj ≅ L.obj :=
    (eqToIso (InvertibleSheaf.dual_obj L.dual).symm) ≪≫ (LineBundleClass.mk_eq_mk_iff.mp he).some
  let t := (tensorRight M).mapIso d
  constructor
  · intro h
    exact vanish_iso t.symm j (@Function.Injective.subsingleton _ _ _ e.symm.injective h)
  · intro h
    exact @Function.Injective.subsingleton _ _ _ e.injective (vanish_iso t j h)

private theorem ext_bisum {C : Type 1} [Category.{0} C] [Abelian C] [HasExt.{1} C]
    [Linear ℂ C] (J : Type) [Fintype J] (D M P : C) (j : ℕ)
    [hb : HasBiproduct (fun _ : J ↦ D)]
    (e : P ≅ ⨁ (fun _ : J ↦ D)) (h : Subsingleton (Ext.{1} D M j)) :
    Subsingleton (Ext.{1} P M j) := by
  have hs : Subsingleton (∀ _ : J, Ext.{1} D M j) := inferInstance
  have hz : Subsingleton (Ext.{1} (⨁ (fun _ : J ↦ D)) M j) :=
    @Function.Injective.subsingleton _ _ _
      (Ext.biproductAddEquiv (biproduct.isBilimit (fun _ : J ↦ D)) M j).injective hs
  exact @Function.Injective.subsingleton _ _ _
    (((linearExtFunctor ℂ C j).mapIso e.symm.op).app M).toLinearEquiv.injective hz

private theorem ext_free_sum (J : Type) [Fintype J] (L : InvertibleSheaf X)
    (M : X.Modules) (j : ℕ) (h : Subsingleton (Cohomology (L.obj ⊗ M) j)) :
    Subsingleton (Ext.{1} (C := X.Modules) ((SheafOfModules.free J : X.Modules) ⊗ L.dual.obj) M j) := by
  have hz := (ext_line_iff L M j).mpr h
  exact ext_bisum (C := X.Modules) J L.dual.obj M _ j (freeSumIso J L.dual.obj) hz

variable [IsLocallyNoetherian X] [QuasiSeparatedSpace X] (H : InvertibleSheaf X)
    (hH : (LineBundleClass.mk H).IsAmple)
    (hneg : ∀ n : ℕ, 0 < n → ∀ j : ℕ, j < 2 → ∀ M : InvertibleSheaf X,
      LineBundleClass.mk M = (LineBundleClass.mk H ^ n)⁻¹ → Subsingleton (Cohomology M.obj j))

omit [IsLocallyNoetherian X] [QuasiSeparatedSpace X] in
include hneg in
private theorem ext_negative_free (m : ℕ) (J : Type) [Fintype J]
    (n : ℕ) (hn : m < n) (M : InvertibleSheaf X)
    (hM : LineBundleClass.mk M = (LineBundleClass.mk H ^ n)⁻¹) (j : ℕ) (hj : j < 2) :
    Subsingleton (Ext.{1} (C := X.Modules) ((SheafOfModules.free J : X.Modules) ⊗ (rightPow H m).dual.obj) M.obj j) := by
  let K := rightPow H m
  refine ext_free_sum J K M.obj j (vanish_iso (K.tensorProductObjIso M).symm j ?_)
  refine hneg (n-m) (by omega) j hj (K.tensorProduct M) ?_
  rw [LineBundleClass.mk_tensorProduct, rightPow_class, hM, pow_sub _ hn.le, mul_inv, inv_inv,
    mul_comm]

include hH hneg in
/-- For an arbitrary finitely presented F, Ext⁰ and Ext¹ from F into H^(-n)
vanish for large n. It suffices to resolve the first two terms. -/
theorem eventually_negative_ext (F : X.Modules) [F.IsFinitePresentation] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : InvertibleSheaf X,
      LineBundleClass.mk M = (LineBundleClass.mk H ^ n)⁻¹ →
        ∀ j : ℕ, j < 2 → Subsingleton (Ext.{1} F M.obj j) := by
  obtain ⟨m,J,hJ,p,hp,hP⟩ := presentation H hH F
  let P := (SheafOfModules.free J : X.Modules) ⊗ (rightPow H m).dual.obj
  have : P.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation P
  have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := P) p
  obtain ⟨r,T,hT,q,hq,_⟩ := presentation H hH (kernel p)
  refine ⟨max m r + 1, fun n hn M hM j hj ↦ ?_⟩
  have h₀ := ext_negative_free H hneg m J n (by omega) M hM j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact (Ext.precomp_mk₀_injective_of_epi (C := X.Modules) M.obj p).subsingleton
  have h₁ := ext_negative_free H hneg r T n (by omega) M hM 0 (by decide)
  have h₂ : Subsingleton (Ext.{1} (C := X.Modules) (kernel p) M.obj 0) :=
    (Ext.precomp_mk₀_injective_of_epi (C := X.Modules) M.obj q).subsingleton
  let S : ShortComplex X.Modules := ShortComplex.mk _ _ (kernel.condition p)
  have hs : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
  have : Subsingleton (Ext.{1} (C := X.Modules) S.X₂ M.obj 1) := h₀
  have : Subsingleton (Ext.{1} (C := X.Modules) S.X₁ M.obj 0) := h₂
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨u,rfl⟩ := Ext.contravariant_sequence_exact₃ (C := X.Modules) hs M.obj z
    (Subsingleton.elim _ _) (add_zero 1)
  rw [Subsingleton.elim u 0, Ext.comp_zero]

end

end DKInequality.PicardAlgebraization
