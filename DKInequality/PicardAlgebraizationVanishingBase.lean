module

public import DKInequality.PicardAlgebraizationVanishingProduct
public import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
public import DKInequality.ThreefoldSectionExt
import Mathlib.Algebra.Category.Grp.Zero

/-! The hyperplane class on the surface and presentations by sums of twists. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ThreefoldNegativePowers
open DKInequality.ProjectiveFiniteness

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

section
variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
local notation "A" => threefoldAbelianBase.toScheme
local notation "i" => threefoldSurfaceInclusion σ
local notation "S" => threefoldSurface σ

abbrev surfaceHyperplane := (InvertibleSheaf.pullback (i)).obj threefoldHyperplane

theorem surfaceHyperplane_ample : (LineBundleClass.mk (surfaceHyperplane σ)).IsAmple := by
  have : (A).IsSeparated :=
    ⟨by rw [← terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
  have := QuasiCompact.compactSpace_of_compactSpace (threefoldSurfaceToComplex σ)
  exact (threefoldHyperplane_hasAffineNonvanishingCover.pullback (i)).isAmple

include hσ in
theorem surface_negative (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : j < 2)
    (M : InvertibleSheaf (S))
    (hM : LineBundleClass.mk M = (LineBundleClass.mk (surfaceHyperplane σ) ^ n)⁻¹) :
    Subsingleton (Cohomology M.obj j) := by
  let L := (threefoldHyperplane.tensorPow n).dual
  have hz := threefoldNegativeClass_restrict_vanishing (i) (surfaceCartier σ hσ)
    3 (surfaceCartier_class σ hσ) L n hn (by
      rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow]) j hj
  apply vanish_class (N := (InvertibleSheaf.pullback (i)).obj L) _ j
  · rw [InvertibleSheaf.pullback_obj_obj]
    exact hz
  · rw [hM, surfaceHyperplane, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_pow]

include hσ in
theorem surface_positive : ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 0 < j →
    ∀ M : InvertibleSheaf (S),
      LineBundleClass.mk M = LineBundleClass.mk (surfaceHyperplane σ) ^ n →
        Subsingleton (Cohomology M.obj j) := by
  obtain ⟨N,hN⟩ := ambient_positive
  refine ⟨N+3, fun n hn j hj M hM ↦ ?_⟩
  let L := threefoldHyperplane.tensorPow n
  let F := (InvertibleSheaf.toFiniteLocallyFree (A)).obj L
  let T := (CoherentDerived.closedSequence (i)).map (tensorLeft F.obj)
  have hs : T.ShortExact := shortExact_map_tensorLeft F.obj
    (CoherentDerived.closedSequence_shortExact (i))
  have h₁ : Subsingleton (Cohomology T.X₁ (j+1)) := by
    let K := L.tensorProduct (surfaceCartier σ hσ).toInvertibleSheaf
    have hK : LineBundleClass.mk K = LineBundleClass.mk (threefoldHyperplane.tensorPow (n-3)) := by
      rw [LineBundleClass.mk_tensorProduct, surfaceCartier_class σ hσ,
        LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
        ← pow_sub _ (show 3 ≤ n by omega)]
    let e : K.obj ≅ T.X₁ := L.tensorProductObjIso _ ≪≫
      (tensorLeft L.obj).mapIso (eqToIso (surfaceCartier σ hσ).toInvertibleSheaf_obj)
    exact vanish_iso e.symm _ (vanish_class hK _ (hN (n-3) (by omega) (j+1) (by omega)))
  have h₂ : Subsingleton (Cohomology T.X₂ j) :=
    vanish_iso (ρ_ L.obj) j (hN n (by omega) j hj)
  have hM' : LineBundleClass.mk M = LineBundleClass.mk ((InvertibleSheaf.pullback (i)).obj L) := by
    rw [hM, surfaceHyperplane, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow]
  refine vanish_class hM' j ?_
  rw [InvertibleSheaf.pullback_obj_obj]
  let e := (cohomologyFunctor _ j).mapIso (CoherentDerived.tensorClosedIso (i) F) ≪≫
    cohomologyPushforwardIso (i) _ j
  exact @Function.Injective.subsingleton _ _ _ e.symm.addCommGroupIsoToAddEquiv.injective
    (subsingleton_cohomology_X₃ hs j (j+1) rfl h₂ h₁)

end

variable {X : Scheme.{0}}

attribute [local instance] Abelian.hasFiniteBiproducts

def freeSumIso (J : Type) [Fintype J] (M : X.Modules) :
    (SheafOfModules.free J : X.Modules) ⊗ M ≅ ⨁ (fun _ : J ↦ M) := by
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let e : (⨁ fun _ : J ↦ 𝟙_ X.Modules) ≅ (SheafOfModules.free J : X.Modules) :=
    TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) J
  exact whiskerRightIso e.symm M ≪≫ rightDistributor _ M ≪≫ biproduct.mapIso (fun _ ↦ λ_ M)

theorem presentation [QuasiSeparatedSpace X] (H : InvertibleSheaf X)
    (hH : (LineBundleClass.mk H).IsAmple) (F : X.Modules) [F.IsFinitePresentation] :
    ∃ (m : ℕ) (J : Type) (_ : Fintype J)
      (p : ((SheafOfModules.free J : X.Modules) ⊗ (rightPow H m).dual.obj) ⟶ F),
      Epi p ∧ ((SheafOfModules.free J : X.Modules) ⊗ (rightPow H m).dual.obj).IsFinitePresentation := by
  have : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  obtain ⟨m,J,hJ,q,hq⟩ := exists_epi_free_twist_of_ample F H hH
  obtain ⟨p,hp⟩ := untwist (rightPow H m) q
  refine ⟨m,J,Fintype.ofFinite J,p,hp,?_⟩
  have : (SheafOfModules.free J : X.Modules).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_free J
  exact TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
    (M := (SheafOfModules.free J : X.Modules)) (N := (rightPow H m).dual.obj)

end DKInequality.PicardAlgebraization
