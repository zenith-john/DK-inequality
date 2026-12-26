module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic

/-! The canonical differential map for the threefold resolution morphism. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Opposite

namespace DKInequality

universe u

noncomputable section

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

/-- Pullback of functions followed by universal differentiation gives the
adjoint of the pullback map on differential sheaves. -/
def differentialPushforwardMap :
    Y.relativeDifferentials k ⟶ (Scheme.Modules.pushforward f).obj (X.relativeDifferentials k) :=
  (Y.relativeDifferentialsHomEquiv k _).symm
    (pushforwardDerivation k f (X.universalDerivation k))

theorem differentialPushforwardMap_app_d (U : Y.Opens) (a : Γ(Y, U)) :
    (differentialPushforwardMap k f).app U ((Y.universalDerivation k).d a) =
      (X.universalDerivation k).d (f.app U a) := by
  rw [← pushforwardDerivation_d k f (X.universalDerivation k) U a]
  change ((Y.universalDerivation k).postcomp (differentialPushforwardMap k f).val).d a = _
  exact congrArg (fun d ↦ d.d a) (Y.relativeDifferentialsHomEquiv_symm_fac k
    (pushforwardDerivation k f (X.universalDerivation k)))

/-- Functorial pullback of relative Kähler differential sheaves. -/
def differentialPullbackMap :
    (Scheme.Modules.pullback f).obj (Y.relativeDifferentials k) ⟶ X.relativeDifferentials k :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (differentialPushforwardMap k f)

@[simp]
theorem differentialPullbackMap_adjunct :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (differentialPullbackMap k f) = differentialPushforwardMap k f :=
  Equiv.apply_symm_apply _ _

/-- The pullback map on top exterior powers of differential sheaves. -/
def canonicalPullbackMap (n : ℕ) :
    (Scheme.Modules.pullback f).obj
        ((SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)) ⟶
      (SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials k) :=
  (Scheme.Modules.pullbackExteriorPowerComparison f n).app (Y.relativeDifferentials k) ≫
    (SheafOfModules.exteriorPower X.sheaf n).map (differentialPullbackMap k f)

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of the top differential map is the exterior power of the
differential map followed by the pushforward comparison for exterior powers. -/
theorem canonicalPullbackMap_adjunct (n : ℕ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (canonicalPullbackMap k f n) =
    (SheafOfModules.exteriorPower Y.sheaf n).map (differentialPushforwardMap k f) ≫
      (SheafOfModules.pushforwardExteriorPowerComparison f.toRingCatSheafHom n).app
        (X.relativeDifferentials k) := by
  rw [Adjunction.homEquiv_apply, canonicalPullbackMap, Functor.map_comp, ← Category.assoc,
    Scheme.Modules.unit_comp_pushforward_map_pullbackExteriorPowerComparison_app, Category.assoc]
  have h := (SheafOfModules.pushforwardExteriorPowerComparison f.toRingCatSheafHom n).naturality
    (differentialPullbackMap k f)
  change (SheafOfModules.exteriorPower Y.sheaf n).map
      ((Scheme.Modules.pushforward f).map (differentialPullbackMap k f)) ≫ _ =
    _ ≫ (Scheme.Modules.pushforward f).map
      ((SheafOfModules.exteriorPower X.sheaf n).map (differentialPullbackMap k f)) at h
  have hd := differentialPullbackMap_adjunct k f
  rw [Adjunction.homEquiv_apply] at hd
  rw [← h, ← Category.assoc, ← Functor.map_comp, hd]
section Wedges

variable {Z : Scheme.{u}}

/-- Form the exterior product of sections and pass it to the sheaf exterior power. -/
def wedgeSection (M : Z.Modules) {n : ℕ} (U : Z.Opens) (m : Fin n → Γ(M, U)) :
    Γ((SheafOfModules.exteriorPower Z.sheaf n).obj M, U) :=
  (SheafOfModules.exteriorPowerIso n M).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := Z.sheaf.obj) n).obj M.val)).app (op U)
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := Z.sheaf.obj) M.val (op U)) m))

set_option backward.isDefEq.respectTransparency false in
/-- Wedges of sections are natural for module-sheaf morphisms. -/
theorem exteriorPower_map_app_wedgeSection {M N : Z.Modules} (g : M ⟶ N) {n : ℕ}
    (U : Z.Opens) (m : Fin n → Γ(M, U)) :
    ((SheafOfModules.exteriorPower Z.sheaf n).map g).val.app (op U) (wedgeSection M U m) =
      wedgeSection N U (fun i ↦ g.app U (m i)) :=
  SheafOfModules.exteriorPower_map_val_app_mk n g (op U) m

set_option backward.isDefEq.respectTransparency false in
/-- The pushforward exterior-power comparison preserves wedges of sections. -/
theorem pushforwardExteriorPowerComparison_app_wedgeSection (M : X.Modules) {n : ℕ}
    (U : Y.Opens) (m : Fin n → Γ(M, f ⁻¹ᵁ U)) :
    ((SheafOfModules.pushforwardExteriorPowerComparison f.toRingCatSheafHom n).app M).val.app (op U)
        (wedgeSection ((Scheme.Modules.pushforward f).obj M) U m) =
      wedgeSection M (f ⁻¹ᵁ U) m :=
  SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk f.toRingCatSheafHom n M (op U) m

set_option backward.isDefEq.respectTransparency false in
/-- The actual top differential map carries a wedge of differentials to the
wedge of differentials of the pulled-back functions. -/
theorem canonicalPullbackMap_adjunct_app_wedge_d (n : ℕ) (U : Y.Opens)
    (a : Fin n → Γ(Y, U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (canonicalPullbackMap k f n)).app U
        (wedgeSection (Y.relativeDifferentials k) U (fun i ↦ (Y.universalDerivation k).d (a i))) =
      wedgeSection (X.relativeDifferentials k) (f ⁻¹ᵁ U)
        (fun i ↦ (X.universalDerivation k).d (f.app U (a i))) := by
  rw [canonicalPullbackMap_adjunct]
  change ((SheafOfModules.pushforwardExteriorPowerComparison f.toRingCatSheafHom n).app
      (X.relativeDifferentials k)).val.app (op U)
      (((SheafOfModules.exteriorPower Y.sheaf n).map (differentialPushforwardMap k f)).val.app (op U)
        (wedgeSection (Y.relativeDifferentials k) U (fun i ↦ (Y.universalDerivation k).d (a i)))) = _
  rw [exteriorPower_map_app_wedgeSection, pushforwardExteriorPowerComparison_app_wedgeSection]
  congr 1
  funext i
  exact differentialPushforwardMap_app_d k f U (a i)

set_option backward.isDefEq.respectTransparency false in
/-- If one coordinate is replaced by a product a*v and another by a, the
wedge of differentials gains factor a. All remaining coordinates are retained. -/
theorem wedgeSection_D_mul {n : ℕ} (U : X.Opens) (a v : Γ(X, U))
    (m : Fin (n + 2) → Γ(X.relativeDifferentials k, U))
    (hm : m 0 = (X.universalDerivation k).d a) :
    wedgeSection (X.relativeDifferentials k) U
        (Function.update m 1 ((X.universalDerivation k).d (a * v))) =
      a • wedgeSection (X.relativeDifferentials k) U
        (Function.update m 1 ((X.universalDerivation k).d v)) := by
  let M := X.relativeDifferentials k
  let F :=
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val (op U)) (n := n + 2)).postcomp
      ((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) (n + 2)).obj M.val)).app (op U)) ≫
        (SheafOfModules.exteriorPowerIso (n + 2) M).inv.val.app (op U))
  change F _ = a • F _
  have hz : F (Function.update m 1 ((X.universalDerivation k).d a)) = 0 := by
    apply F.map_eq_zero_of_eq _ (i := 0) (j := 1) _ Fin.zero_ne_one
    rw [Function.update_of_ne Fin.zero_ne_one, Function.update_self]
    exact hm
  rw [(X.universalDerivation k).d_mul, F.map_update_add m 1, F.map_update_smul m 1,
    F.map_update_smul m 1, hz, smul_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A local relation expressing a coordinate as the product of the
exceptional coordinate and the slope gives the corresponding factor in the
actual map of canonical sheaves. -/
theorem canonicalPullbackMap_adjunct_app_wedge_factor {n : ℕ}
    (U : Y.Opens) (a : Fin (n + 2) → Γ(Y, U)) (v : Γ(X, f ⁻¹ᵁ U))
    (h : f.app U (a 1) = f.app U (a 0) * v) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (canonicalPullbackMap k f (n + 2))).app U
        (wedgeSection (Y.relativeDifferentials k) U (fun i ↦ (Y.universalDerivation k).d (a i))) =
      f.app U (a 0) • wedgeSection (X.relativeDifferentials k) (f ⁻¹ᵁ U)
        (Function.update (fun i ↦ (X.universalDerivation k).d (f.app U (a i))) 1
          ((X.universalDerivation k).d v)) := by
  rw [canonicalPullbackMap_adjunct_app_wedge_d]
  let m := fun i ↦ (X.universalDerivation k).d (f.app U (a i))
  have hm : Function.update m 1 ((X.universalDerivation k).d (f.app U (a 0) * v)) = m := by
    rw [← h]
    exact Function.update_eq_self _ _
  rw [← wedgeSection_D_mul k (f ⁻¹ᵁ U) (f.app U (a 0)) v m rfl, hm]
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a sheaf wedge restricts each of its entries. -/
theorem wedgeSection_restrict (M : Z.Modules) {n : ℕ} {U V : Z.Opens} (h : V ≤ U)
    (m : Fin n → Γ(M, U)) :
    ((SheafOfModules.exteriorPower Z.sheaf n).obj M).val.map (homOfLE h).op
        (wedgeSection M U m) =
      wedgeSection M V (fun i ↦ M.presheaf.map (homOfLE h).op (m i)) := by
  let E := (PresheafOfModulesOfCommRing.exteriorPower (R := Z.sheaf.obj) n).obj M.val
  let t := ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)).unit.app E) ≫
    (SheafOfModules.forget Z.ringCatSheaf).map (SheafOfModules.exteriorPowerIso n M).inv
  let g := (homOfLE h).op
  let w := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := Z.sheaf.obj) M.val (op U)) m
  have ht := ConcreteCategory.congr_hom (t.naturality g) w
  have hm := PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M.val g m
  change _ = ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := Z.sheaf.obj) M.val (op V))
    (fun i ↦ M.presheaf.map g (m i)) at hm
  exact ht.symm.trans (congrArg (fun w' ↦ t.app (op V) w') hm)
set_option backward.isDefEq.respectTransparency false in
/-- The factor calculation applies on any open inside the inverse image of
the source open. This is the restriction of the global canonical map. -/
theorem canonicalPullbackMap_adjunct_restrict_wedge_factor {n : ℕ}
    (U : Y.Opens) {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (a : Fin (n + 2) → Γ(Y, U)) (v : Γ(X, V))
    (h : f.appLE U V e (a 1) = f.appLE U V e (a 0) * v) :
    ((SheafOfModules.exteriorPower X.sheaf (n + 2)).obj (X.relativeDifferentials k)).val.map
        (homOfLE e).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
          (canonicalPullbackMap k f (n + 2))).app U
          (wedgeSection (Y.relativeDifferentials k) U (fun i ↦ (Y.universalDerivation k).d (a i)))) =
      f.appLE U V e (a 0) • wedgeSection (X.relativeDifferentials k) V
        (Function.update (fun i ↦ (X.universalDerivation k).d (f.appLE U V e (a i))) 1
          ((X.universalDerivation k).d v)) := by
  rw [canonicalPullbackMap_adjunct_app_wedge_d, wedgeSection_restrict]
  have hw (i : Fin (n + 2)) :
      (X.relativeDifferentials k).presheaf.map (homOfLE e).op
          ((X.universalDerivation k).d (f.app U (a i))) =
        (X.universalDerivation k).d (f.appLE U V e (a i)) :=
    ((X.universalDerivation k).d_map (homOfLE e).op (f.app U (a i))).symm
  simp_rw [hw]
  let m := fun i ↦ (X.universalDerivation k).d (f.appLE U V e (a i))
  have hm : Function.update m 1 ((X.universalDerivation k).d (f.appLE U V e (a 0) * v)) = m := by
    rw [← h]
    exact Function.update_eq_self _ _
  rw [← wedgeSection_D_mul k V (f.appLE U V e (a 0)) v m rfl, hm]
end Wedges
end

end DKInequality