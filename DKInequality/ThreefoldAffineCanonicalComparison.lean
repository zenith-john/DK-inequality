module

public import DKInequality.ThreefoldCanonicalMap
public import DKInequality.ThreefoldCanonicalLocalImage
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-! Comparing affine top Kähler differentials with the canonical sheaf. -/

@[expose] public section

open scoped TensorProduct ChangeOfRings
open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry KaehlerDifferential

namespace DKInequality

universe u

noncomputable section

variable (k : Type u) [CommRing k] (R : CommRingCat.{u}) [Algebra k R]

/-- Over an affine scheme the exterior power of the differential sheaf is the
associated sheaf of the exterior power of the Kähler differential module. -/
def affineCanonicalSheafIso (n : ℕ) :
    tilde ((ModuleCat.of R Ω[R⁄k]).exteriorPower n) ≅
      (SheafOfModules.exteriorPower (Spec R).sheaf n).obj ((Spec R).relativeDifferentials k) :=
  tildeExteriorPowerIso n _ ≪≫
    (SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso (relativeDifferentialsSpecIso k R).symm

/-- Global sections of the affine canonical sheaf are the affine top forms. -/
def affineCanonicalSectionsIso (n : ℕ) :
    (ModuleCat.of R Ω[R⁄k]).exteriorPower n ≅
      (moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj ((Spec R).relativeDifferentials k)) :=
  tilde.isoTop _ ≪≫ moduleSpecΓFunctor.mapIso (affineCanonicalSheafIso k R n)

set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison takes the raw wedge of differentials to the
sheafified wedge of the universal derivatives of the same functions. -/
theorem affineCanonicalSectionsIso_hom_wedge_d (n : ℕ) (a : Fin n → R) :
    (affineCanonicalSectionsIso k R n).hom
        (ModuleCat.exteriorPower.mk (M := ModuleCat.of R Ω[R⁄k]) (fun i ↦ D k R (a i))) =
      wedgeSection ((Spec R).relativeDifferentials k) (⊤ : (Spec R).Opens)
        (fun i ↦ ((Spec R).universalDerivation k).d ((Scheme.ΓSpecIso R).inv (a i))) := by
  change (((SheafOfModules.exteriorPower (Spec R).sheaf n).map
      (relativeDifferentialsSpecIso k R).inv).val.app (op ⊤))
    ((tildeExteriorPowerIso n _).hom.val.app (op ⊤) (tilde.toOpen _ ⊤
      (ModuleCat.exteriorPower.mk (M := ModuleCat.of R Ω[R⁄k]) (fun i ↦ D k R (a i))))) = _
  have he : (tildeExteriorPowerIso n (ModuleCat.of R Ω[R⁄k])).hom.val.app (op ⊤)
      (tilde.toOpen _ ⊤ (ModuleCat.exteriorPower.mk (M := ModuleCat.of R Ω[R⁄k])
        (fun i ↦ D k R (a i)))) =
      wedgeSection (tilde (ModuleCat.of R Ω[R⁄k])) (⊤ : (Spec R).Opens)
        (fun i ↦ tilde.toOpen (ModuleCat.of R Ω[R⁄k]) ⊤ (D k R (a i))) :=
    tildeExteriorPowerIso_hom_toOpen_mk n (ModuleCat.of R Ω[R⁄k]) ⊤ (fun i ↦ D k R (a i))
  rw [he]
  rw [exteriorPower_map_app_wedgeSection]
  congr 1
  funext i
  change (relativeDifferentialsSpecIso k R).inv.val.app (op ⊤)
      (tilde.toOpen (ModuleCat.of R Ω[R⁄k]) ⊤ (D k R (a i))) = _
  refine (relativeDifferentialsSpecIso_inv_app_toOpen k R ⊤ (a i)).trans ?_
  congr 1

section Map

variable (S : CommRingCat.{u}) [Algebra k S] [Algebra R S] [IsScalarTower k R S]

abbrev affineCanonicalSpecMap : Spec S ⟶ Spec R := Spec.algebraMap R S

instance affineCanonicalSpecMap_isOver : (affineCanonicalSpecMap R S).IsOver (Spec (.of k)) := ⟨by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact (IsScalarTower.algebraMap_apply k R S a).symm⟩

/-- Linearization of the adjoint of the canonical map on global sections of
an affine scheme morphism, expressed in affine differential modules. -/
def affineCanonicalSpecAdjointOnForms (n : ℕ) :
    (⋀[R]^n Ω[R⁄k]) →ₗ[R] (⋀[S]^n Ω[S⁄k]) :=
  let f := affineCanonicalSpecMap R S
  let ΩS := (SheafOfModules.exteriorPower (Spec S).sheaf n).obj ((Spec S).relativeDifferentials k)
  let ψ := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (canonicalPullbackMap k f n)
  (((ModuleCat.restrictScalars (algebraMap R S)).map (affineCanonicalSectionsIso k S n).inv).hom).comp <|
    (((pushforwardCompModuleSpecΓFunctorIso (CommRingCat.ofHom (algebraMap R S))).hom.app ΩS).hom).comp <|
      (((moduleSpecΓFunctor (R := R)).map ψ).hom).comp (affineCanonicalSectionsIso k R n).hom.hom

set_option backward.isDefEq.respectTransparency false in
/-- The actual adjoint canonical map of an affine morphism gives the raw
Kähler wedge pullback when evaluated on a wedge of exact differentials. -/
theorem affineCanonicalSpecAdjointOnForms_wedge_d (n : ℕ) (a : Fin n → R) :
    affineCanonicalSpecAdjointOnForms k R S n
        (_root_.exteriorPower.ιMulti R n (D k R ∘ a)) =
      _root_.exteriorPower.ιMulti S n (D k S ∘ algebraMap R S ∘ a) := by
  let f := affineCanonicalSpecMap R S
  let α := affineCanonicalSectionsIso k S n
  let ΩS := (SheafOfModules.exteriorPower (Spec S).sheaf n).obj ((Spec S).relativeDifferentials k)
  let ψ := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (canonicalPullbackMap k f n)
  have he (r : R) : f.app (⊤ : (Spec R).Opens) ((Scheme.ΓSpecIso R).inv r) =
      (Scheme.ΓSpecIso S).inv (algebraMap R S r) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap R S))) r).symm
  have hw := canonicalPullbackMap_adjunct_app_wedge_d k f n (⊤ : (Spec R).Opens)
    (fun i ↦ (Scheme.ΓSpecIso R).inv (a i))
  have hs : α.hom (_root_.exteriorPower.ιMulti S n (D k S ∘ algebraMap R S ∘ a)) =
      wedgeSection ((Spec S).relativeDifferentials k) (⊤ : (Spec S).Opens)
        (fun i ↦ ((Spec S).universalDerivation k).d ((Scheme.ΓSpecIso S).inv (algebraMap R S (a i)))) :=
    affineCanonicalSectionsIso_hom_wedge_d k S n (fun i ↦ algebraMap R S (a i))
  apply (ConcreteCategory.bijective_of_isIso α.hom).injective
  change α.hom (affineCanonicalSpecAdjointOnForms k R S n _) = _
  rw [hs]
  calc
    _ = ψ.app (⊤ : (Spec R).Opens) ((affineCanonicalSectionsIso k R n).hom
        (_root_.exteriorPower.ιMulti R n (D k R ∘ a))) := by
      change α.hom (α.inv (((pushforwardCompModuleSpecΓFunctorIso
          (CommRingCat.ofHom (algebraMap R S))).hom.app ΩS).hom
            (((moduleSpecΓFunctor (R := R)).map ψ).hom ((affineCanonicalSectionsIso k R n).hom
              (_root_.exteriorPower.ιMulti R n (D k R ∘ a)))))) = _
      rw [ModuleCat.hom_inv_apply]
      exact pushforwardCompModuleSpecΓFunctorIso_hom_app_apply
        (CommRingCat.ofHom (algebraMap R S)) ΩS _
    _ = _ := by
      have hR : (affineCanonicalSectionsIso k R n).hom (_root_.exteriorPower.ιMulti R n (D k R ∘ a)) =
          wedgeSection ((Spec R).relativeDifferentials k) (⊤ : (Spec R).Opens)
            (fun i ↦ ((Spec R).universalDerivation k).d ((Scheme.ΓSpecIso R).inv (a i))) :=
        affineCanonicalSectionsIso_hom_wedge_d k R n a
      rw [hR]
      exact hw.trans (congrArg (wedgeSection ((Spec S).relativeDifferentials k) ⊤)
        (funext fun i ↦ congrArg ((Spec S).universalDerivation k).d (he (a i))))

/-- Over an affine scheme morphism the canonical sheaf map, linearized from
its adjoint on global sections, is the affine Kähler top differential map. -/
theorem affineCanonicalSpecAdjointOnForms_liftBaseChange (n : ℕ) :
    (affineCanonicalSpecAdjointOnForms k R S n).liftBaseChange S =
      affineTopDifferentialMap (k := k) (R := R) (A := S) n := by
  apply (LinearMap.liftBaseChangeEquiv S).symm.injective
  apply LinearMap.ext_on (_root_.exteriorPower.ιMulti_span_of_span R n Ω[R⁄k]
    (KaehlerDifferential.span_range_derivation k R))
  rintro _ ⟨m, hm, rfl⟩
  have ha (i : Fin n) : ∃ t : R, D k R t = m i := hm ⟨i, rfl⟩
  choose a ha using ha
  have he : m = D k R ∘ a := (funext ha).symm
  rw [he]
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChange_one_tmul,
    affineCanonicalSpecAdjointOnForms_wedge_d, affineTopDifferentialMap_tmul_D]
/-- The pullback of the affine canonical sheaf is the associated sheaf of the
base change of its top differential module. -/
def affineCanonicalPullbackSheafIso (n : ℕ) :
    (Scheme.Modules.pullback (affineCanonicalSpecMap R S)).obj
        ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj ((Spec R).relativeDifferentials k)) ≅
      tilde ((ModuleCat.extendScalars (algebraMap R S)).obj ((ModuleCat.of R Ω[R⁄k]).exteriorPower n)) :=
  (Scheme.Modules.pullback (affineCanonicalSpecMap R S)).mapIso
      (affineCanonicalSheafIso k R n).symm ≪≫
    (tildeFunctorCompPullbackIso (show R ⟶ S from CommRingCat.ofHom (algebraMap R S))).app
      ((ModuleCat.of R Ω[R⁄k]).exteriorPower n)

omit [Algebra k S] [IsScalarTower k R S] in
set_option backward.isDefEq.respectTransparency false in
/-- The affine pullback comparison sends the adjunction unit on a top form
to the associated section of its tensor with one. -/
theorem affineCanonicalPullbackSheafIso_hom_unit (n : ℕ) (m : ⋀[R]^n Ω[R⁄k]) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (affineCanonicalSpecMap R S)).unit.app
        ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj ((Spec R).relativeDifferentials k)) ≫
      (Scheme.Modules.pushforward (affineCanonicalSpecMap R S)).map
        (affineCanonicalPullbackSheafIso k R S n).hom).app (⊤ : (Spec R).Opens)
        ((affineCanonicalSectionsIso k R n).hom m) =
      tilde.toOpen ((ModuleCat.extendScalars (algebraMap R S)).obj ((ModuleCat.of R Ω[R⁄k]).exteriorPower n)) ⊤ ((1 : S) ⊗ₜ[R, algebraMap R S] m) := by
  let f := affineCanonicalSpecMap R S
  let M := (ModuleCat.of R Ω[R⁄k]).exteriorPower n
  let e := affineCanonicalSheafIso k R n
  let t := (tildeFunctorCompPullbackIso (show R ⟶ S from CommRingCat.ofHom (algebraMap R S))).app M
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have he : adj.unit.app ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj ((Spec R).relativeDifferentials k)) ≫
      (Scheme.Modules.pushforward f).map (affineCanonicalPullbackSheafIso k R S n).hom =
      e.inv ≫ adj.unit.app (tilde M) ≫ (Scheme.Modules.pushforward f).map t.hom := by
    change adj.unit.app _ ≫ (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullback f).map e.inv ≫ t.hom) = _
    rw [Functor.map_comp, ← Category.assoc]
    exact (NatTrans.naturality_assoc adj.unit e.inv _).symm
  rw [he]
  change t.hom.val.app (op ⊤) ((adj.unit.app (tilde M)).val.app (op ⊤)
    (e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) (tilde.toOpen M ⊤ m)))) = _
  have hinv : e.inv.val.app (op ⊤) (e.hom.val.app (op ⊤) (tilde.toOpen M ⊤ m)) =
      tilde.toOpen M ⊤ m :=
    ModuleCat.inv_hom_apply ((SheafOfModules.evaluation (Spec R).ringCatSheaf (op ⊤)).mapIso e) _
  rw [hinv]
  exact tildeFunctorCompPullbackIso_hom_app_unit_toOpen (CommRingCat.ofHom (algebraMap R S)) M m
set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical morphism on an affine scheme is obtained by
sheafifying the affine top-differential map over the target ring. -/
theorem affineCanonicalSpecMap_eq_tilde (n : ℕ) :
    canonicalPullbackMap k (affineCanonicalSpecMap R S) n =
      (affineCanonicalPullbackSheafIso k R S n).hom ≫
        tilde.map ((ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S)
          ((ModuleCat.of R Ω[R⁄k]).exteriorPower n)).hom ≫
          ModuleCat.ofHom (affineTopDifferentialMap (k := k) (R := R) (A := S) n)) ≫
        (affineCanonicalSheafIso k S n).hom := by
  let f := affineCanonicalSpecMap R S
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let ΩS := (SheafOfModules.exteriorPower (Spec S).sheaf n).obj ((Spec S).relativeDifferentials k)
  let ψ := (adj.homEquiv _ _) (canonicalPullbackMap k f n)
  let e := affineCanonicalSheafIso k R n
  let e' := affineCanonicalSheafIso k S n
  let α := affineCanonicalSectionsIso k S n
  let β := affineCanonicalSectionsIso k R n
  let τ := affineCanonicalPullbackSheafIso k R S n
  let M := (ModuleCat.of R Ω[R⁄k]).exteriorPower n
  let eT := ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M
  let m₀ := eT.hom ≫ ModuleCat.ofHom (affineTopDifferentialMap (k := k) (R := R) (A := S) n)
  apply (adj.homEquiv _ _).injective
  rw [← cancel_epi e.hom]
  apply tilde_hom_ext
  intro m
  have hm : α.hom (affineCanonicalSpecAdjointOnForms k R S n m) =
      ψ.app (⊤ : (Spec R).Opens) (β.hom m) := by
    change α.hom (α.inv (((pushforwardCompModuleSpecΓFunctorIso
        (CommRingCat.ofHom (algebraMap R S))).hom.app ΩS).hom
          (((moduleSpecΓFunctor (R := R)).map ψ).hom (β.hom m)))) = _
    rw [ModuleCat.hom_inv_apply]
    exact pushforwardCompModuleSpecΓFunctorIso_hom_app_apply
      (CommRingCat.ofHom (algebraMap R S)) ΩS _
  have hl : m₀ ((1 : S) ⊗ₜ[R, algebraMap R S] m) = affineCanonicalSpecAdjointOnForms k R S n m := by
    change affineTopDifferentialMap (k := k) (R := R) (A := S) n
      (eT.hom ((1 : S) ⊗ₜ[R, algebraMap R S] m)) = _
    rw [show eT.hom ((1 : S) ⊗ₜ[R, algebraMap R S] m) = (1 : S) ⊗ₜ[R] m from
      ModuleCat.extendScalarsAlgebraMapIso_hom_tmul M 1 m]
    rw [← affineCanonicalSpecAdjointOnForms_liftBaseChange k R S n, LinearMap.liftBaseChange_one_tmul]
  change ψ.app (⊤ : (Spec R).Opens) (β.hom m) =
    ((adj.homEquiv _ _) (τ.hom ≫ tilde.map m₀ ≫ e'.hom)).app (⊤ : (Spec R).Opens) (β.hom m)
  rw [Adjunction.homEquiv_apply, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  change _ = e'.hom.val.app (op ⊤)
    ((tilde.map m₀).val.app (op ⊤)
      (((adj.unit.app _ ≫ (Scheme.Modules.pushforward f).map τ.hom).app (⊤ : (Spec R).Opens)) (β.hom m)))
  rw [affineCanonicalPullbackSheafIso_hom_unit]
  have hu := tilde_map_val_app_toOpen m₀ (⊤ : (Spec S).Opens) ((1 : S) ⊗ₜ[R, algebraMap R S] m)
  rw [hl] at hu
  exact hm.symm.trans (congrArg (fun x ↦ e'.hom.val.app (op ⊤) x) hu).symm
end Map
end

end DKInequality