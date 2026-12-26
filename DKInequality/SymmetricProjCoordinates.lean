module

public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.GradedSymmetricPullback
import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
import Mathlib.RingTheory.Polynomial.Ideal

/-! Compatibility of the affine symmetric algebra charts with their coordinates. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry DirectSum
open HomogeneousLocalization Polynomial

public section
noncomputable section

namespace DKInequality
universe u

section AffineSymmetric

variable {X : Scheme.{u}} (F : QuasicoherentSheaf X)
variable {U : X.Opens} (hU : IsAffineOpen U)

set_option quotPrecheck false
local notation "R[" U "]" => Γ(X, U)
local notation "M[" U "]" => (Scheme.Modules.sectionsFunctor U).obj F.obj

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The affine comparison for the graded symmetric algebra sends a linear
coordinate to the corresponding section of its degree-one component. -/
theorem gradedSymmetricAlgebraSectionsEquiv_ι (s : Γ(F.obj, U)) :
    gradedSymmetricAlgebraSectionsEquiv F hU (_root_.SymmetricAlgebra.ι R[U] M[U] s) =
      DirectSum.of _ 1 (Scheme.Modules.Hom.app
        (((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom ≫
          eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj ((gradedSymmetricAlgebra X).obj F) 1)) U s) := by
  let M : X.Modules := F.obj
  let K := SheafOfModules.forget X.ringCatSheaf
  let o := (SheafOfModules.symmetricPowerOneIso X.sheaf).app M
  let e := SheafOfModules.symmetricPowerIso 1 M
  let p := (PresheafOfModulesOfCommRing.symmetricPowerOneIso X.presheaf).app M.val
  let η := (PresheafOfModules.sheafificationAdjunction (R₀ := X.ringCatSheaf.obj) (𝟙 _)).unit
  let L := PresheafOfModules.sheafification (R₀ := X.ringCatSheaf.obj) (𝟙 _)
  have ho : o.hom = e.hom ≫ L.map p.hom ≫
      (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf M).hom :=
    SheafOfModules.symmetricPowerOneIso_hom_app M
  have hUnit : (η.app _ ≫ K.map e.inv) ≫ K.map o.hom = p.hom := by
    rw [Category.assoc, ← Functor.map_comp, ho, Iso.inv_hom_id_assoc]
    exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := X.ringCatSheaf) (M := M) p.hom
  let eU := ModuleCat.symmetricPower.iso₁ (M[U])
  let s₁ := eU.inv s
  have hs₁ : s₁.val = _root_.SymmetricAlgebra.ι R[U] M[U] s :=
    ModuleCat.symmetricPower.coe_iso₁_inv_apply _ _
  have hApp : (Scheme.Modules.symmetricPowerSectionsIso M hU 1).hom s₁ =
      Scheme.Modules.Hom.app o.inv U s := by
    let eO := (Scheme.Modules.sectionsFunctor U).mapIso o
    apply (ConcreteCategory.bijective_of_isIso eO.hom).injective
    have hs := ConcreteCategory.congr_hom (congrArg (fun q ↦ q.app (.op U)) hUnit) s₁
    erw [PresheafOfModules.comp_app, PresheafOfModules.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hs
    change eO.hom ((Scheme.Modules.symmetricPowerSectionsIso M hU 1).hom s₁) =
      eO.hom (eO.inv s)
    erw [eO.inv_hom_id_apply]
    have hp : p.hom.app (.op U) = eU.hom :=
      PresheafOfModulesOfCommRing.symmetricPowerOneIso_hom_app_app M.val (.op U)
    erw [hp] at hs
    erw [Scheme.Modules.symmetricPowerSectionsIso_hom_apply]
    exact hs.trans (eU.inv_hom_id_apply s)
  rw [← hs₁, gradedSymmetricAlgebraSectionsEquiv_homogeneous, hApp]
  apply congrArg (DirectSum.of _ 1)
  rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, Category.assoc, eqToHom_trans,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rfl

end AffineSymmetric

section ProjectiveLine

variable {R T : Type u} [CommRing R] [CommRing T]

local notation "G[" R "]" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

private theorem projectiveLine_awayι_comp_map (f : G[R] →+*ᵍ G[T])
    (hf : HomogeneousIdeal.irrelevant G[T] ≤ (HomogeneousIdeal.irrelevant G[R]).map f)
    (j : Fin 2) (z : _root_.SymmetricAlgebra T (Fin 2 → T)) (hz : z ∈ G[T] 1)
    (e : f (projectiveLine.coord R j) = z)
    (hp : Submonoid.powers (projectiveLine.coord R j) ≤ (Submonoid.powers z).comap f) :
    Proj.awayι G[T] z hz one_pos ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f hp)) ≫ projectiveLine.awayι R j := by
  subst z
  exact Proj.awayι_comp_map f hf one_pos _ (projectiveLine.coord_mem R j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- A graded map matching the two homogeneous coordinates acts on each
polynomial chart by the same coefficient map and fixes the affine coordinate. -/
theorem projectiveLine_polynomialChartι_comp_map (φ : R →+* T) (f : G[R] →+*ᵍ G[T])
    (hf : HomogeneousIdeal.irrelevant G[T] ≤ (HomogeneousIdeal.irrelevant G[R]).map f)
    (hc : ∀ j, f (projectiveLine.coord R j) = projectiveLine.coord T j)
    (hφ : ∀ r, f (algebraMap R _ r) = algebraMap T _ (φ r)) (j : Fin 2) :
    projectiveLine.polynomialChartι T j ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫ projectiveLine.polynomialChartι R j := by
  have hp : Submonoid.powers (projectiveLine.coord R j) ≤
      (Submonoid.powers (projectiveLine.coord T j)).comap f := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by rw [map_pow, hc]⟩
  let l := HomogeneousLocalization.map f hp
  let eR := projectiveLine.awayEquivPolynomial R j
  let eT := projectiveLine.awayEquivPolynomial T j
  have hmap : eT.toRingHom.comp l = (Polynomial.mapRingHom φ).comp eR.toRingHom := by
    have hsurj : Function.Surjective eR.symm.toRingHom := eR.symm.surjective
    apply (RingHom.cancel_right hsurj).mp
    simp only [RingHom.comp_assoc]
    have hid : eR.toRingHom.comp eR.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ eR.apply_symm_apply x
    rw [hid, RingHom.comp_id]
    apply Polynomial.ringHom_ext
    · intro r
      change eT (l (eR.symm (C r))) = (C r).map φ
      rw [Polynomial.map_C]
      change eT (l (eR.symm (algebraMap R (Polynomial R) r))) = algebraMap T (Polynomial T) (φ r)
      rw [eR.symm.commutes, ← eT.commutes]
      apply congrArg eT
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_map, HomogeneousLocalization.val_algebraMap,
        HomogeneousLocalization.val_algebraMap, IsScalarTower.algebraMap_apply R
          (_root_.SymmetricAlgebra R (Fin 2 → R)), IsLocalization.map_eq]
      exact congrArg (algebraMap (_root_.SymmetricAlgebra T (Fin 2 → T)) _) (hφ r)
    · change eT (l (eR.symm Polynomial.X)) = (Polynomial.X : R[X]).map φ
      rw [Polynomial.map_X]
      apply eT.symm.injective
      rw [AlgEquiv.symm_apply_apply]
      change l ((projectiveLine.awayEquivPolynomial R j).symm Polynomial.X) =
        (projectiveLine.awayEquivPolynomial T j).symm Polynomial.X
      rw [projectiveLine.awayEquivPolynomial_symm_X, projectiveLine.awayEquivPolynomial_symm_X]
      apply HomogeneousLocalization.val_injective
      simp only [l, HomogeneousLocalization.Away.mk, HomogeneousLocalization.map_mk,
        HomogeneousLocalization.val_mk, pow_one, hc]
  rw [projectiveLine.polynomialChartι_def, Category.assoc,
    projectiveLine_awayι_comp_map f hf j _ (projectiveLine.coord_mem T j) (hc j) hp,
    projectiveLine.polynomialChartι_def, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  apply congrArg (· ≫ projectiveLine.awayι R j)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact hmap

end ProjectiveLine

/-- Reducing the coefficients modulo `(t)` and then taking the zero section has
kernel `(t,X)` on the ambient polynomial chart. -/
theorem ker_polynomial_reduce_eval_zero {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T) {t : R} (hφ : RingHom.ker φ = Ideal.span {t}) :
    RingHom.ker ((evalRingHom (0 : T)).comp (Polynomial.mapRingHom φ)) =
      Ideal.span ({C t, Polynomial.X} : Set R[X]) := by
  let e := evalRingHom (0 : R)
  have hcomp : (evalRingHom (0 : T)).comp (Polynomial.mapRingHom φ) = φ.comp e := by
    apply RingHom.ext
    exact Polynomial.eval_zero_map φ
  have ht : (Ideal.span ({C t} : Set R[X])).map e = RingHom.ker φ := by
    rw [hφ, Ideal.map_span, Set.image_singleton]
    simp [e]
  have he : Function.Surjective e := eval_surjective (0 : R)
  rw [hcomp, ← RingHom.comap_ker, ← ht, Ideal.comap_map_of_surjective e he]
  change Ideal.span ({C t} : Set R[X]) ⊔ RingHom.ker e = _
  rw [show RingHom.ker e = Ideal.span ({Polynomial.X} : Set R[X]) by simpa [e] using ker_evalRingHom (0 : R),
    ← Ideal.span_union, Set.singleton_union]

end DKInequality
