module

public import DKInequality.ThreefoldProjChartExact
public import DKInequality.ThreefoldProjChartIdeal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! The exact sequence of infinity on the projective line over an arbitrary
commutative ring, with coefficients pulled back from any quasi-coherent module. -/

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

public section
noncomputable section
namespace DKInequality.ThreefoldProjChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable (R : Type) [CommRing R]
local notation "G" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "s" => infinitySection R
local notation "L" => Proj.twistingSheaf (G) 1
local notation "π" => ((P) ↘ Spec (.of R))

def coordinate : Γ(L, ⊤) :=
  Proj.toTwistingSheaf (G) (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ ⟨coord R 0, coord_mem R 0⟩

def basisSection (i : Fin 2) : Γ(L, chart R i) :=
  Proj.twistingSheaf.chartGenerator 1 (coord R i) (coord_mem R i) (chart R i)
    (image_awayι_top R i).le

theorem coordinate_eq (i : Fin 2) :
    (L).presheaf.map (chart R i).leTop.op (coordinate R) = equation R i • basisSection R i := by
  let v := eqToHom (image_awayι_top R i)
  let r : (G) 1 := ⟨coord R 0, coord_mem R 0⟩
  have h := congrArg ((Proj.twistingSheaf (G) ((1 : ℕ) : ℤ)).presheaf.map v.op)
    (Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 r (coord_mem R i))
  rw [Proj.res_toTwistingSheaf, Scheme.Modules.map_smul, Proj.twistingSheaf.res_chartGenerator] at h
  unfold equation basisSection
  exact (Proj.res_toTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1) (chart R i).leTop r).trans h

def basisIso (M : (P).Modules) (i : Fin 2) : Γ(M, chart R i) ≃ₗ[Γ(P, chart R i)]
    Γ(M ⊗ (L), chart R i) :=
  LinearEquiv.ofBijective (tmulRight M (basisSection R i)) (bijective_tmulRight M _ fun W j ↦ by
    rw [basisSection, Proj.twistingSheaf.res_chartGenerator]
    let a := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord R i) (coord_mem R i)
      W (j.le.trans (image_awayι_top R i).le)
    refine (congrArg Function.Bijective ?_).mp a.bijective
    exact funext (Proj.twistingSheaf.chartSectionsLinearEquiv_apply _ _ _ _ _))

def multiply (M : (P).Modules) : M ⟶ M ⊗ (L) :=
  (ρ_ M).inv ≫ M ◁ (L).unitHomEquivTop.symm (coordinate R)

theorem multiply_apply (M : (P).Modules) (i : Fin 2) (x : Γ(M, chart R i)) :
    (multiply R M).app (chart R i) x = equation R i • basisIso R M i x := by
  let g : 𝟙_ (P).Modules ⟶ (L) := (L).unitHomEquivTop.symm (coordinate R)
  have he : g.app (chart R i) (1 : Γ(P, chart R i)) = equation R i • basisSection R i :=
    ((L).unitHomEquivTop_symm_val_app (coordinate R) (chart R i) 1).trans
      ((one_smul _ _).trans (coordinate_eq R i))
  change (M ◁ g).app (chart R i) ((ρ_ M).inv.app (chart R i) x) = _
  rw [rightUnitor_inv_app_eq_tmulRight, whiskerLeft_app_tmulRight, he, tmulRight_smul]
  rfl

/-- The other homogeneous coordinate gives a frame along infinity. -/
def infinityTwistIso :
    (Scheme.Modules.pullback (s)).obj (L) ≅ 𝟙_ (Spec (.of R)).Modules := by
  let U : (P).Opens := Proj.basicOpen (G) (coord R 1)
  have hU : Set.range (s) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have h := infinity_on_chart R (show x ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
    rw [chart, image_awayι_top] at h
    exact h
  let j := IsOpenImmersion.lift U.ι (s) hU
  have hj : j ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  let a := Proj.twistingSheaf.chartIso 1 (coord R 1) (coord_mem R 1)
  let e : (Scheme.Modules.pullback U.ι).obj (L) ≅ 𝟙_ U.toScheme.Modules :=
    ((restrictFunctorIsoPullback U.ι).app (L)).symm ≪≫ ((overFunctorEquiv U).app (L)).symm ≪≫
      (overEquiv U).functor.mapIso a.symm
  exact ((pullbackCongr hj).app (L)).symm ≪≫ ((pullbackComp j U.ι).app (L)).symm ≪≫
    (Scheme.Modules.pullback j).mapIso e ≪≫ pullbackObjUnitIso j

/-- The exact sequence of the infinity section persists under arbitrary
quasi-coherent coefficients from the base. -/
theorem extension (A : (Spec (.of R)).Modules) [A.IsQuasicoherent] :
    CartierRestriction.Extension ((Scheme.Modules.pullback (π)).obj A)
      ((Scheme.Modules.pullback (π)).obj A ⊗ (L)) ((pushforward (s)).obj A) := by
  let M := (Scheme.Modules.pullback (π)).obj A
  have : M.IsQuasicoherent := by unfold M; infer_instance
  have : (L).IsQuasicoherent := Proj.isQuasicoherent_twistingSheaf _ _
  let a : (Scheme.Modules.pullback (s)).obj M ≅ A :=
    (pullbackComp (s) (π)).app A ≪≫ (pullbackCongr (infinitySection_over R)).app A ≪≫
      (pullbackId _).app A
  let b : (Scheme.Modules.pullback (s)).obj (M ⊗ (L)) ≅ A :=
    (pullbackTensorLeftIso (s) M).app (L) ≪≫ (a ⊗ᵢ infinityTwistIso R) ≪≫ ρ_ A
  refine CartierRestriction.Extension.transport
    (extension_of_local_multiplication (chart_cover R) (isAffineOpen_image_awayι_top R)
      (s) (multiply R M) ?_) (Iso.refl _) (Iso.refl _) ((pushforward (s)).mapIso b)
  intro i
  refine ⟨equation R i, basisIso R M i, ?_, regular R A i, multiply_apply R M i⟩
  fin_cases i
  · exact kernel_zero R
  · exact kernel_one R

/-- Version ready for a trivialization of the ambient projective bundle. -/
theorem extension_of_iso {H : (P).Modules} (e : H ≅ (L)) (A : (Spec (.of R)).Modules)
    [A.IsFinitePresentation] : CartierRestriction.Extension ((Scheme.Modules.pullback (π)).obj A)
      ((Scheme.Modules.pullback (π)).obj A ⊗ H) ((pushforward (s)).obj A) :=
  (extension R A).transport (Iso.refl _) ((tensorLeft _).mapIso e.symm) (Iso.refl _)

theorem cover (x : P) : x ∈ Set.range (polynomialChartι R 0) ∨ x ∈ Set.range (s) := by
  rw [range_infinitySection]
  exact Classical.em _

end DKInequality.ThreefoldProjChart