module

public import DKInequality.ThreefoldProjChartRegular
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.Algebra.Polynomial.Div
import TauCeti.AlgebraicGeometry.Restrict

/-! On the two standard affine charts the homogeneous coordinate X₀ cuts
out the section at infinity scheme-theoretically. -/

open CategoryTheory AlgebraicGeometry Polynomial HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

public section
noncomputable section
namespace DKInequality.ThreefoldProjChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable (R : Type) [CommRing R]
local notation "G" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "s" => infinitySection R
local notation "L" => Proj.twistingSheaf (G) 1

abbrev chart (i : Fin 2) := awayι R i ''ᵁ ⊤

theorem chart_cover : TopologicalSpace.IsOpenCover (chart R) := by
  refine TopologicalSpace.IsOpenCover.mk ?_
  exact (iSup_congr (fun i ↦ image_awayι_top R i)).trans (iSup_basicOpen_coord_eq_top R)

@[expose] def equation (i : Fin 2) : Γ(P, chart R i) :=
  (P).presheaf.map (eqToHom (image_awayι_top R i)).op
    (Proj.awayToSection (G) (coord R i)
      (Away.mk (G) (coord_mem R i) 1 (coord R 0) (by simpa using coord_mem R 0)))

theorem equation_chart (i : Fin 2) :
    chartSectionsEquiv R i (equation R i) = dehomogenize R i (coord R 0) := by
  rw [equation, chartSectionsEquiv_awayToSection, awayEquivPolynomial_mk]

theorem equation_zero : equation R 0 = 1 := by
  apply (chartSectionsEquiv R 0).injective
  rw [equation_chart, dehomogenize_coord_self, map_one]

theorem equation_one : chartSectionsEquiv R 1 (equation R 1) = X :=
  (equation_chart R 1).trans (dehomogenize_coord_rev R 1)

theorem kernel_zero :
    (s).ker.ideal ⟨chart R 0, isAffineOpen_image_awayι_top R 0⟩ = Ideal.span {equation R 0} := by
  have hh : (s) ⁻¹ᵁ chart R 0 = ⊥ := by
    rw [chart, image_awayι_top, ← opensRange_polynomialChartι]
    exact bot_unique fun x hx ↦ (infinitySection_notMem_range_polynomialChartι R x hx).elim
  have : Subsingleton Γ(Spec (.of R), (s) ⁻¹ᵁ chart R 0) := by rw [hh]; infer_instance
  rw [equation_zero, Ideal.span_singleton_one, Scheme.Hom.ker_apply]
  exact top_unique fun x _ ↦ RingHom.mem_ker.mpr (Subsingleton.elim _ _)

private theorem app_zero_iff {Y Z : Scheme.{0}} (f : Z ⟶ Y) (U : Y.Opens)
    (x : Γ(Y, U)) (V : Z.Opens) (h : V = f ⁻¹ᵁ U) :
    f.app U x = 0 ↔ f.appLE U V h.le x = 0 := by
  subst V
  rw [Scheme.Hom.appLE_eq_app]

theorem infinity_on_chart :
    ⊤ ≤ (s) ⁻¹ᵁ chart R 1 := by
  rw [infinitySection_def, polynomialChartι_def, chart, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
  simp

private theorem evaluation (x : Γ(P, chart R 1)) :
    (Scheme.ΓSpecIso (.of R)).hom ((s).appLE (chart R 1) ⊤ (infinity_on_chart R) x) =
      eval 0 (chartSectionsEquiv R 1 x) := by
  let j := awayι R 1
  let d := (awayEquivPolynomial R 1).toRingEquiv.toCommRingCatIso.hom
  let e := CommRingCat.ofHom (evalRingHom (0 : R))
  let p := Spec.map (d ≫ e)
  have hp : p ≫ j = s := by
    unfold p
    rw [infinitySection_def, polynomialChartι_def, Spec.map_comp, Category.assoc]
  have hu : ⊤ ≤ j ⁻¹ᵁ chart R 1 := (j.preimage_image_eq ⊤).ge
  have hc := (Scheme.Hom.appLE_comp_appLE p j (chart R 1) ⊤ ⊤ hu (by simp)).trans
    ((p ≫ j).congr_appLE hp _ _ _ (infinity_on_chart R))
  rw [← hc, CommRingCat.comp_apply, show p.appLE ⊤ ⊤ (by simp) = p.appTop from p.appLE_eq_app]
  have ht := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (d ≫ e))
    (j.appLE (chart R 1) ⊤ hu x)
  rw [chartSectionsEquiv_apply, Scheme.Hom.appIso_hom']
  exact ht

theorem kernel_one :
    (s).ker.ideal ⟨chart R 1, isAffineOpen_image_awayι_top R 1⟩ = Ideal.span {equation R 1} := by
  rw [Scheme.Hom.ker_apply]
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change (s).app (chart R 1) x = 0 ↔ equation R 1 ∣ x
  rw [app_zero_iff _ _ x ⊤ (le_top.antisymm (infinity_on_chart R)).symm,
    ← map_dvd_iff (chartSectionsEquiv R 1), equation_one, X_dvd_iff]
  have hi := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).injective
  rw [← hi.eq_iff, map_zero, evaluation, coeff_zero_eq_eval_zero]

theorem regular (A : (Spec (.of R)).Modules) [A.IsQuasicoherent] (i : Fin 2) :
    Function.Injective (fun x : Γ((Scheme.Modules.pullback ((P) ↘ Spec (.of R))).obj A, chart R i)
      ↦ equation R i • x) := by
  have hz : Function.Injective (fun x : Γ((Scheme.Modules.pullback ((P) ↘ Spec (.of R))).obj A,
      chart R 0) ↦ equation R 0 • x) := by
    rw [equation_zero]
    intro x y h
    simpa using h
  fin_cases i
  · exact hz
  · exact regular_on_chart A _ (isAffineOpen_image_awayι_top R 1)
      (chartSectionsEquiv R 1) (chartSectionsEquiv_appLE R 1) _ (equation_one R)

end DKInequality.ThreefoldProjChart