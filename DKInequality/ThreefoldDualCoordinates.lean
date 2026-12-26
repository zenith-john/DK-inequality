module

public import DKInequality.ThreefoldKernelGluing
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-! Affine coordinates of the dual elementary-transform inclusion. -/

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Limits (kernel)
open TauCeti TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality

universe u

section AffineDual

open FiniteLocallyFreeSheaf

variable (R : CommRingCat.{u})

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On a spectrum, the dual of the module of sections is the module of
sections of the dual bundle. This is TauCeti's affine dual comparison,
transported along the unit and counit of the affine equivalence. -/
def affineDualSectionsIso (E : FiniteLocallyFreeSheaf (Spec R)) :
    ModuleCat.of R (Module.Dual R (moduleSpecΓFunctor.obj E.obj)) ≅
      moduleSpecΓFunctor.obj (dual E).obj := by
  let e := finiteProjectiveEquiv R
  let M := e.inverse.obj E
  let c : e.functor.obj M ≅ E := e.counitIso.app E
  let cd := (dualFunctor (X := Spec R)).mapIso c.symm.op
  let a := (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapIso (finiteProjectiveEquivDualIso R M)
  let b := (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapIso cd
  let D := ModuleCat.of R (Module.Dual R (moduleSpecΓFunctor.obj E.obj))
  let G := moduleSpecΓFunctor (R := R)
  have h : (tilde.functor R).obj D = ((e.functor.obj (FiniteProjectiveModules.dual R M))).obj := rfl
  exact (tilde.toTildeΓNatIso.app D) ≪≫ G.mapIso (eqToIso h ≪≫ a ≪≫ b)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
theorem affineDualSectionsIso_naturality {E F : FiniteLocallyFreeSheaf (Spec R)} (f : E ⟶ F) :
    ModuleCat.ofHom ((moduleSpecΓFunctor (R := R)).map f.hom).hom.dualMap ≫
        (affineDualSectionsIso R E).hom =
      (affineDualSectionsIso R F).hom ≫
        (moduleSpecΓFunctor (R := R)).map ((dualFunctor (X := Spec R)).map f.op).hom := by
  let e := finiteProjectiveEquiv R
  let m := e.inverse.map f
  let DE := ModuleCat.of R (Module.Dual R (moduleSpecΓFunctor.obj E.obj))
  let DF := ModuleCat.of R (Module.Dual R (moduleSpecΓFunctor.obj F.obj))
  let d : DF ⟶ DE := ModuleCat.ofHom (moduleSpecΓFunctor.map f.hom).hom.dualMap
  let G := moduleSpecΓFunctor (R := R)
  let a := (finiteProjectiveEquivDualIso R (e.inverse.obj E)).hom
  let b := (finiteProjectiveEquivDualIso R (e.inverse.obj F)).hom
  let dual := dualFunctor (X := Spec R)
  let cE := dual.map (e.counitIso.app E).inv.op
  let cF := dual.map (e.counitIso.app F).inv.op
  have h₁ : d ≫ (tilde.toTildeΓNatIso.app DE).hom =
      (tilde.toTildeΓNatIso.app DF).hom ≫ G.map ((tilde.functor R).map d) :=
    tilde.toTildeΓNatIso.hom.naturality d
  have h₂ : (tilde.functor R).map d ≫ a.hom =
      b.hom ≫ (dual.map (e.functor.map m).op).hom := by
    rw [dualFunctor_map_hom]
    exact finiteProjectiveEquivDualIso_naturality R m
  have h₃ : (dual.map (e.functor.map m).op).hom ≫ cE.hom =
      cF.hom ≫ (dual.map f.op).hom := by
    have h : f ≫ (e.counitIso.app F).inv = (e.counitIso.app E).inv ≫ e.functor.map m :=
      e.counitIso.inv.naturality f
    simpa only [cE, cF, ← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp, ← op_comp]
      using congrArg (fun g : E ⟶ e.functor.obj (e.inverse.obj F) ↦ (dual.map g.op).hom) h.symm
  change d ≫ (tilde.toTildeΓNatIso.app DE).hom ≫ G.map (a.hom ≫ cE.hom) =
    (tilde.toTildeΓNatIso.app DF).hom ≫ G.map (b.hom ≫ cF.hom) ≫ G.map (dual.map f.op).hom
  simp only [← Category.assoc, h₁]
  simp only [Category.assoc, ← G.map_comp, ← Category.assoc ((tilde.functor R).map d), h₂]
  simp only [h₃]

end AffineDual

section AffineOpen

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

/-- Sections over an affine open identified with global sections of the
pullback of a vector bundle to its affine chart. -/
def affineOpenBundleSectionsIso (E : FiniteLocallyFreeSheaf X) :
    (Scheme.Modules.sectionsFunctor U).obj E.obj ≅
      moduleSpecΓFunctor.obj ((pullback hU.fromSpec).obj E).obj :=
  (hU.restrictFromSpecCompModuleSpecΓFunctorIso.symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec)
      moduleSpecΓFunctor).app E.obj ≪≫
    moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj hU.fromSpec E).symm)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem affineOpenBundleSectionsIso_naturality {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    (Scheme.Modules.sectionsFunctor U).map f.hom ≫ (affineOpenBundleSectionsIso hU F).hom =
      (affineOpenBundleSectionsIso hU E).hom ≫ moduleSpecΓFunctor.map ((pullback hU.fromSpec).map f).hom := by
  let e := hU.restrictFromSpecCompModuleSpecΓFunctorIso.symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec)
      moduleSpecΓFunctor
  let G := moduleSpecΓFunctor (R := Γ(X, U))
  have h := e.hom.naturality_assoc f.hom
    (G.map (eqToHom (pullback_obj_obj hU.fromSpec F).symm))
  change (Scheme.Modules.sectionsFunctor U).map f.hom ≫
    (e.hom.app F.obj ≫ G.map (eqToHom (pullback_obj_obj hU.fromSpec F).symm)) = _
  rw [h]
  change e.hom.app E.obj ≫ G.map ((Scheme.Modules.pullback hU.fromSpec).map f.hom) ≫
      G.map (eqToHom (pullback_obj_obj hU.fromSpec F).symm) =
    (e.hom.app E.obj ≫ G.map (eqToHom (pullback_obj_obj hU.fromSpec E).symm)) ≫
      G.map ((pullback hU.fromSpec).map f).hom
  simp only [Category.assoc, ← G.map_comp, pullback_map_hom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- Linear functionals on the sections of a bundle on an affine open correspond
to sections of its internal-Hom dual on that open. -/
def affineOpenDualSectionsIso (E : FiniteLocallyFreeSheaf X) :
    ModuleCat.of Γ(X, U) (Module.Dual Γ(X, U) Γ(E.obj, U)) ≅
      (Scheme.Modules.sectionsFunctor U).obj (dual E).obj :=
  let g := hU.fromSpec
  let e := (affineOpenBundleSectionsIso hU E).toLinearEquiv
  let d := (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U))).ι.mapIso
    (pullbackDualIso g E).symm
  e.symm.dualMap.toModuleIso ≪≫ affineDualSectionsIso Γ(X, U) ((pullback g).obj E) ≪≫
    moduleSpecΓFunctor.mapIso d ≪≫ (affineOpenBundleSectionsIso hU (dual E)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem affineOpenDualSectionsIso_naturality {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    ModuleCat.ofHom ((Scheme.Modules.sectionsFunctor U).map f.hom).hom.dualMap ≫
        (affineOpenDualSectionsIso hU E).hom =
      (affineOpenDualSectionsIso hU F).hom ≫
        (Scheme.Modules.sectionsFunctor U).map (dualFunctor.map f.op).hom := by
  let g := hU.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U))
  let m := (pullback g).map f
  let eE := affineOpenBundleSectionsIso hU E
  let eF := affineOpenBundleSectionsIso hU F
  let S := Scheme.Modules.sectionsFunctor U
  let fd : dual F ⟶ dual E := dualFunctor.map f.op
  have hInv : eE.inv ≫ S.map f.hom = G.map m.hom ≫ eF.inv := by
    have hn : S.map f.hom ≫ eF.hom = eE.hom ≫ G.map m.hom :=
      affineOpenBundleSectionsIso_naturality hU f
    apply (cancel_mono eF.hom).mp
    rw [Category.assoc, hn, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ : ModuleCat.ofHom (S.map f.hom).hom.dualMap ≫ eE.toLinearEquiv.symm.dualMap.toModuleIso.hom =
      eF.toLinearEquiv.symm.dualMap.toModuleIso.hom ≫ ModuleCat.ofHom (G.map m.hom).hom.dualMap := by
    ext φ z
    change φ ((eE.inv ≫ S.map f.hom) z) = φ ((G.map m.hom ≫ eF.inv) z)
    rw [hInv]
  have h₂ : (dualFunctor.map m.op) ≫ (pullbackDualIso g E).inv =
      (pullbackDualIso g F).inv ≫ (pullback g).map fd := by
    apply (cancel_mono (pullbackDualIso g E).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      show fd = dualFunctor.map f.op from rfl, pullbackDualIso_naturality, Iso.inv_hom_id_assoc]
  have h₂' : G.map (dualFunctor.map m.op).hom ≫ G.map (pullbackDualIso g E).inv.hom =
      G.map (pullbackDualIso g F).inv.hom ≫ G.map ((pullback g).map fd).hom := by
    simpa only [ObjectProperty.FullSubcategory.comp_hom, G.map_comp] using
      congrArg (fun h : dual ((pullback g).obj F) ⟶ (pullback g).obj (dual E) ↦ G.map h.hom) h₂
  have h₃ : G.map ((pullback g).map fd).hom ≫
        (affineOpenBundleSectionsIso hU (dual E)).inv =
      (affineOpenBundleSectionsIso hU (dual F)).inv ≫ S.map fd.hom := by
    have hn : S.map fd.hom ≫ (affineOpenBundleSectionsIso hU (dual E)).hom =
        (affineOpenBundleSectionsIso hU (dual F)).hom ≫ G.map ((pullback g).map fd).hom :=
      affineOpenBundleSectionsIso_naturality hU fd
    apply (cancel_mono (affineOpenBundleSectionsIso hU (dual E)).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hAffine : ModuleCat.ofHom (G.map m.hom).hom.dualMap ≫
        (affineDualSectionsIso Γ(X, U) ((pullback g).obj E)).hom =
      (affineDualSectionsIso Γ(X, U) ((pullback g).obj F)).hom ≫ G.map (dualFunctor.map m.op).hom :=
    affineDualSectionsIso_naturality Γ(X, U) m
  change ModuleCat.ofHom (S.map f.hom).hom.dualMap ≫
      (eE.toLinearEquiv.symm.dualMap.toModuleIso.hom ≫
        (affineDualSectionsIso Γ(X, U) ((pullback g).obj E)).hom ≫
        G.map (pullbackDualIso g E).inv.hom ≫ (affineOpenBundleSectionsIso hU (dual E)).inv) =
    (eF.toLinearEquiv.symm.dualMap.toModuleIso.hom ≫
      (affineDualSectionsIso Γ(X, U) ((pullback g).obj F)).hom ≫
      G.map (pullbackDualIso g F).inv.hom ≫ (affineOpenBundleSectionsIso hU (dual F)).inv) ≫
        S.map fd.hom
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% hAffine, reassoc_of% h₂', h₃]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The dual of the actual kernel inclusion multiplies the second coefficient
by the local Cartier equation and preserves the first coefficient in the
adapted bases. -/
theorem ElementaryKernelChart.dual_inclusion {M N : X.Modules} {f : M ⟶ N}
    (c : ElementaryKernelChart f U)
    (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hK : Scheme.Modules.isFiniteLocallyFree X (kernel f)) :
    let B : FiniteLocallyFreeSheaf X := ⟨M, hM⟩
    let K : FiniteLocallyFreeSheaf X := ⟨kernel f, hK⟩
    let m : K ⟶ B := ObjectProperty.homMk (kernel.ι f)
    ∀ s : Γ((dual B).obj, U),
      let ψ := (affineOpenDualSectionsIso hU B).inv.hom s
      let φ := (affineOpenDualSectionsIso hU K).inv.hom
        (((Scheme.Modules.sectionsFunctor U).map (dualFunctor.map m.op).hom).hom s)
      let e := elementaryKernelSectionsEquiv f U c.t c.a c.regular c.domainEquiv c.quotientEquiv c.row
      φ (e.symm (1, 0)) = ψ (c.domainEquiv.symm (1, -c.a)) ∧
        φ (e.symm (0, 1)) = c.t * ψ (c.domainEquiv.symm (0, 1)) := by
  intro B K m s ψ φ e
  let l := (Scheme.Modules.sectionsFunctor U).map (kernel.ι f)
  have hφ : φ = l.hom.dualMap ψ := by
    let eK := affineOpenDualSectionsIso hU K
    let eB := affineOpenDualSectionsIso hU B
    let r := (Scheme.Modules.sectionsFunctor U).map (dualFunctor.map m.op).hom
    let d := ModuleCat.ofHom l.hom.dualMap
    have hn : d ≫ eK.hom = eB.hom ≫ r := affineOpenDualSectionsIso_naturality hU m
    have hh : r ≫ eK.inv = eB.inv ≫ d := by
      apply (cancel_mono eK.hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hn, Iso.inv_hom_id_assoc]
    have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) s
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, d, ModuleCat.hom_ofHom] at hv
    exact hv
  have h₀ := elementaryKernelSectionsEquiv_inclusion f U c.t c.a c.regular
    c.domainEquiv c.quotientEquiv c.row 1 0
  have h₁ := elementaryKernelSectionsEquiv_inclusion f U c.t c.a c.regular
    c.domainEquiv c.quotientEquiv c.row 0 1
  have hfirst : l (e.symm (1, 0)) = c.domainEquiv.symm (1, -c.a) := by
    apply c.domainEquiv.injective
    simpa only [mul_one, mul_zero, add_zero, LinearEquiv.apply_symm_apply] using h₀
  have hsecond : l (e.symm (0, 1)) = c.t • c.domainEquiv.symm (0, 1) := by
    apply c.domainEquiv.injective
    simpa only [map_smul, LinearEquiv.apply_symm_apply, Prod.smul_mk, smul_eq_mul, mul_zero,
      mul_one, neg_zero, zero_add] using h₁
  rw [hφ]
  change ψ (l (e.symm (1, 0))) = _ ∧ ψ (l (e.symm (0, 1))) = _
  rw [hfirst, hsecond, map_smul, smul_eq_mul]
  exact ⟨rfl, rfl⟩

end AffineOpen

end DKInequality
