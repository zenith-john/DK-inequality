module

public import DKInequality.ThreefoldCanonicalMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! Multiplication of differential forms pulled back from the two factors. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Opposite MonoidalCategory Functor.LaxMonoidal

namespace DKInequality

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem unit_tensor_mul {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {L : C ⥤ D} {R : D ⥤ C}
    [L.Monoidal] (a : L ⊣ R) {A B T : C} (f : A ⊗ B ⟶ T) :
    letI := a.rightAdjointLaxMonoidal
    (a.unit.app A ⊗ₘ a.unit.app B) ≫ μ R _ _ ≫ R.map (μ L _ _) ≫ R.map (L.map f) =
      f ≫ a.unit.app T := by
  let := a.rightAdjointLaxMonoidal
  have h := NatTrans.IsMonoidal.tensor (τ := a.unit) A B
  dsimp at h
  rw [Category.id_comp] at h
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ (μ R _ _), ← h]
  exact (a.unit.naturality f).symm

variable {Z : Scheme.{u}}

private abbrev wedgeUnit (M : Z.Modules) (i : ℕ) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)).unit.app
    ((PresheafOfModulesOfCommRing.exteriorPower (R := Z.sheaf.obj) i).obj M.val) ≫
    (SheafOfModules.exteriorPowerIso i M).inv.val

set_option maxHeartbeats 800000 in
private theorem wedgeUnit_mul (M : Z.Modules) (i j : ℕ) :
    (wedgeUnit M i ⊗ₘ wedgeUnit M j) ≫
      μ (SheafOfModules.forget Z.ringCatSheaf) _ _ ≫
        (SheafOfModules.exteriorPowerMul M i j).val =
      PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j ≫ wedgeUnit M (i + j) := by
  let F := SheafOfModules.forget Z.ringCatSheaf
  let G := PresheafOfModules.sheafification (𝟙 Z.ringCatSheaf.obj)
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)
  let e := fun n ↦ SheafOfModules.exteriorPowerIso n M
  let P := fun n ↦ (PresheafOfModulesOfCommRing.exteriorPower (R := Z.sheaf.obj) n).obj M.val
  let f := PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j
  erw [SheafOfModules.exteriorPowerMul_def M i j]
  change ((a.unit.app (P i) ≫ F.map (e i).inv) ⊗ₘ (a.unit.app (P j) ≫ F.map (e j).inv)) ≫
    μ F _ _ ≫ F.map (((e i).hom ⊗ₘ (e j).hom) ≫ μ G _ _ ≫ G.map f ≫ (e (i+j)).inv) =
      f ≫ a.unit.app (P (i+j)) ≫ F.map (e (i+j)).inv
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ← F.map_comp]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id,
    id_whiskerRight, Category.id_comp]
  simp only [Category.assoc, F.map_comp]
  have h := unit_tensor_mul a f
  erw [SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (R := Z.sheaf)] at h
  rw [← Category.assoc f, ← h]
  simp only [Category.assoc]
  rfl

set_option maxHeartbeats 800000 in
theorem exteriorPowerMul_wedgeSection (M : Z.Modules) {i j : ℕ} (U : Z.Opens)
    (x : Fin i → Γ(M, U)) (y : Fin j → Γ(M, U)) :
    (SheafOfModules.exteriorPowerMul M i j).val.app (op U)
      (Scheme.Modules.tmulRight _ (wedgeSection M U y) (wedgeSection M U x)) =
      wedgeSection M U (Fin.append x y) := by
  let N := PresheafOfModulesOfCommRing.obj (R := Z.sheaf.obj) M.val (op U)
  have h := congrArg (fun g ↦ g.app (op U)
    (ModuleCat.exteriorPower.mk (M := N) x ⊗ₜ[Γ(Z,U)] ModuleCat.exteriorPower.mk (M := N) y))
    (wedgeUnit_mul M i j)
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at h
  erw [PresheafOfModulesOfCommRing.Monoidal.tensorHom_app, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  rw [Scheme.Modules.tmulRight_apply]
  erw [PresheafOfModulesOfCommRing.exteriorPowerMul_app, ModuleCat.exteriorPower.mul_mk] at h
  exact h

open Scheme.Modules

private theorem tensorHom_tmulRight {A B C D : Z.Modules} (f : A ⟶ C) (g : B ⟶ D)
    (V : Z.Opens) (x : Γ(A, V)) (y : Γ(B, V)) :
    (f ⊗ₘ g).app V (tmulRight A y x) = tmulRight C (g.app V y) (f.app V x) := by
  have h := congrArg (fun t ↦ t (x ⊗ₜ[Γ(Z,V)] y)) (μ_natural (sectionsFunctor V) f g).symm
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  rw [tmulRight_apply, tmulRight_apply]
  exact h

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]

abbrev forms (X : Scheme.{u}) [X.Over (Spec (.of k))] (n : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials k)

/-- Exterior multiplication after pulling back the forms on each factor. -/
def productFormsMap (i j : ℕ) :
    (Scheme.Modules.pullback p).obj (forms k X i) ⊗
      (Scheme.Modules.pullback q).obj (forms k Y j) ⟶ forms k Z (i+j) :=
  (canonicalPullbackMap k p i ⊗ₘ canonicalPullbackMap k q j) ≫
    SheafOfModules.exteriorPowerMul (Z.relativeDifferentials k) i j

theorem canonicalPullbackMap_wedge_mem_range {i : ℕ} (U : X.Opens) (V : Z.Opens)
    (h : V ≤ p ⁻¹ᵁ U) (x : Fin i → Γ(X,U)) :
    ∃ v, (canonicalPullbackMap k p i).app V v =
      wedgeSection (Z.relativeDifferentials k) V
        (fun l ↦ (Z.universalDerivation k).d (p.appLE U V h (x l))) := by
  let s := wedgeSection (X.relativeDifferentials k) U (fun l ↦ (X.universalDerivation k).d (x l))
  let u := ((pullbackPushforwardAdjunction p).unit.app (forms k X i)).app U s
  refine ⟨((Scheme.Modules.pullback p).obj (forms k X i)).presheaf.map (homOfLE h).op u, ?_⟩
  have ht := PresheafOfModulesOfCommRing.naturality_apply
    (canonicalPullbackMap k p i).val (homOfLE h).op u
  refine ht.trans ?_
  change (forms k Z i).val.map (homOfLE h).op
    ((((pullbackPushforwardAdjunction p).homEquiv _ _) (canonicalPullbackMap k p i)).app U
      (wedgeSection (X.relativeDifferentials k) U (fun l ↦ (X.universalDerivation k).d (x l)))) = _
  rw [canonicalPullbackMap_adjunct_app_wedge_d, wedgeSection_restrict]
  exact congrArg (wedgeSection (Z.relativeDifferentials k) V)
    (funext fun l ↦ ((Z.universalDerivation k).d_map (homOfLE h).op (p.app U (x l))).symm)

theorem productFormsMap_wedge_mem_range {i j : ℕ} (U : X.Opens) (T : Y.Opens) (V : Z.Opens)
    (hp : V ≤ p ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ T) (x : Fin i → Γ(X,U)) (y : Fin j → Γ(Y,T)) :
    ∃ v, (productFormsMap k p q i j).app V v =
      wedgeSection (Z.relativeDifferentials k) V
        (Fin.append (fun l ↦ (Z.universalDerivation k).d (p.appLE U V hp (x l)))
          (fun l ↦ (Z.universalDerivation k).d (q.appLE T V hq (y l)))) := by
  obtain ⟨v, hv⟩ := canonicalPullbackMap_wedge_mem_range k p U V hp x
  obtain ⟨w, hw⟩ := canonicalPullbackMap_wedge_mem_range k q T V hq y
  refine ⟨tmulRight _ w v, ?_⟩
  change (SheafOfModules.exteriorPowerMul (Z.relativeDifferentials k) i j).val.app (op V)
    ((canonicalPullbackMap k p i ⊗ₘ canonicalPullbackMap k q j).app V (tmulRight _ w v)) = _
  rw [tensorHom_tmulRight, hv, hw, exteriorPowerMul_wedgeSection]

end
end DKInequality
