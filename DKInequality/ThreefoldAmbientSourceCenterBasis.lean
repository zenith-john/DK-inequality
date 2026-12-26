module

public import DKInequality.ThreefoldAmbientSourceCenter
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! The signed source section in the same bases as the elementary transformation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed FiniteLocallyFreeSheaf Polynomial

public section
noncomputable section
namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

set_option quotPrecheck false

section Free
variable (X : Scheme.{u})
local notation "O" => (𝟙_ X.Modules)

private def summand (i : Fin 2) : O ⟶ O ⊞ O :=
  if i = 0 then biprod.inl else biprod.inr

private theorem summand_trivialization (i : Fin 2) :
    summand X i ≫ (unitBiprodIsoFree X).hom = SheafOfModules.ιFree (ULift.up i : ULift.{u} (Fin 2)) := by
  fin_cases i <;>
    simp [summand, unitBiprodIsoFree, TauCeti.SheafOfModules.freePUnitIsoUnit_inv,
      SheafOfModules.freeFunctor_map]
  · erw [SheafOfModules.inl_freeSumIso_hom_assoc, SheafOfModules.ιFree_freeMap_assoc,
      SheafOfModules.ιFree_freeMap]
    rfl
  · erw [SheafOfModules.inr_freeSumIso_hom_assoc, SheafOfModules.ιFree_freeMap_assoc,
      SheafOfModules.ιFree_freeMap]
    rfl

private def readUnit : (ihom O).obj O ⟶ O :=
  (λ_ _).inv ≫ (ihom.ev O).app O

private def dualCoord (i : Fin 2) : (ihom (O ⊞ O)).obj O ⟶ O :=
  (pre (summand X i)).app O ≫ readUnit X

private theorem read_eval {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {A : C} (g : 𝟙_ C ⟶ A) (f : 𝟙_ C ⟶ (ihom A).obj (𝟙_ C)) :
    (f ≫ (pre g).app (𝟙_ C)) ≫ (λ_ _).inv ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) =
      (λ_ _).inv ≫ (g ⊗ₘ f) ≫ (ihom.ev A).app (𝟙_ C) := by
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← uncurry_eq,
    uncurry_pre_app, uncurry_eq, tensorHom_def, Category.assoc]

private theorem read_dualFree (i l : (ULift.{u} (Fin 2))) :
    TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) i ≫
        (pre (SheafOfModules.ιFree l)).app O ≫ readUnit X =
      if l = i then 𝟙 O else 0 := by
  let f := TauCeti.SheafOfModules.dualFreeι (R := X.sheaf) i
  let g := SheafOfModules.ιFree (R := X.ringCatSheaf) l
  have h : (f ≫ (pre g).app O) ≫ readUnit X =
      (λ_ O).inv ≫ (g ⊗ₘ f) ≫ (ihom.ev _).app O := by
    exact read_eval (C := X.Modules) g f
  rw [← Category.assoc, h]
  by_cases hi : l = i
  · subst l
    rw [ite_eq_left rfl]
    refine (congrArg ((λ_ O).inv ≫ ·)
      (TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev (R := X.sheaf) i)).trans ?_
    exact (congrArg ((λ_ O).inv ≫ ·) (unitors_equal (C := X.Modules)).symm).trans (Iso.inv_hom_id _)
  · rw [ite_eq_right hi]
    exact (congrArg ((λ_ O).inv ≫ ·)
      (TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev_of_ne (R := X.sheaf) hi)).trans
      Limits.comp_zero

end Free

section Pullback
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private def ambientGenerator (F : QuasicoherentSheaf X)
    (e : F ≅ QuasicoherentSheaf.free X (ULift.{u} (Fin 2))) (i : Fin 2) :
    𝟙_ X.Modules ⟶ F.obj :=
  SheafOfModules.ιFree (ULift.up i : ULift.{u} (Fin 2)) ≫ eqToHom (QuasicoherentSheaf.free_obj X (ULift.{u} (Fin 2))).symm ≫ e.inv.hom

private theorem signedRow_generator (F : QuasicoherentSheaf X)
    (e : F ≅ QuasicoherentSheaf.free X (ULift.{u} (Fin 2))) (L : InvertibleSheaf Y)
    (s : Fin 2 → Γ(L.obj, ⊤)) (i : Fin 2) :
    let q := projectiveLineSectionRow L s
    let ep : (QuasicoherentSheaf.pullback f).obj F ≅ QuasicoherentSheaf.free Y (ULift.{u} (Fin 2)) := (QuasicoherentSheaf.pullback f).mapIso e ≪≫
      ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free X (ULift.{u} (Fin 2)))) ≪≫
        (Scheme.Modules.pullback f).mapIso (eqToIso (QuasicoherentSheaf.free_obj X (ULift.{u} (Fin 2)))) ≪≫
        SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin 2)) ≪≫
        eqToIso (QuasicoherentSheaf.free_obj Y (ULift.{u} (Fin 2))).symm)
    (Scheme.Modules.pullback f).map (ambientGenerator F e i) ≫
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm ≫ (ep.hom ≫ q).hom =
    (Scheme.Modules.pullbackObjUnitIso f).hom ≫ L.obj.unitHomEquivTop.symm (s i) := by
  intro q ep
  let G := Scheme.Modules.pullback f
  let v := SheafOfModules.ιFree (R := X.ringCatSheaf) (ULift.up i : ULift.{u} (Fin 2))
  let r : SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 2)) ⟶ L.obj :=
    (SheafOfModules.freeHomEquiv L.obj).symm fun l ↦ L.obj.sectionsEquivTop.symm (s l.down)
  have hr : SheafOfModules.ιFree (ULift.up i : ULift.{u} (Fin 2)) ≫ r = L.obj.unitHomEquivTop.symm (s i) := by
    apply L.obj.unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_comp]
    have hx : Scheme.Modules.unitHomEquivTop (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 2)))
        (SheafOfModules.ιFree (ULift.up i)) = Scheme.Modules.sectionsEquivTop (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 2)))
          (SheafOfModules.freeSection (ULift.up i)) := by
      rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.sectionsEquivTop_apply]
      rfl
    erw [hx, ← Scheme.Modules.sectionsEquivTop_sectionsMap, ← SheafOfModules.freeHomEquiv_apply]
    dsimp only [r]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv : G.map v ≫ (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin 2))).hom =
      (Scheme.Modules.pullbackObjUnitIso f).hom ≫ SheafOfModules.ιFree (ULift.up i : ULift.{u} (Fin 2)) := by
    rw [Scheme.Modules.pullbackObjUnitIso_hom]
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ _
  have he : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (·.hom) e.inv_hom_id
  simp only [ambientGenerator, ep, q, projectiveLineSectionRow, ObjectProperty.FullSubcategory.comp_hom,
    Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    QuasicoherentSheaf.pullback_map_hom, eqToIso.hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp]
  erw [← G.map_comp_assoc e.inv.hom e.hom.hom, he, G.map_id, Category.id_comp,
    Category.id_comp, reassoc_of% hv, hr]

end Pullback

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)
local notation "B" => threefoldBlownUpBase o
local notation "E" => threefoldExceptional o
local notation "j" => threefoldExceptionalι o
local notation "Q" => threefoldAmbientDual o
local notation "O" => (𝟙_ (B).Modules)

private theorem ambientGenerator_coord (i l : Fin 2) :
    ambientGenerator Q (threefoldAmbientDualIsoFree o) i ≫ dualCoord B l =
      if l = i then 𝟙 O else 0 := by
  let e := unitBiprodIsoFree B
  have h : ambientGenerator Q (threefoldAmbientDualIsoFree o) i =
      TauCeti.SheafOfModules.dualFreeι (R := (B).sheaf) (ULift.up i : ULift.{u} (Fin 2)) ≫
        (pre e.hom).app O := by
    dsimp only [ambientGenerator, threefoldAmbientDualIsoFree, dualQuasicoherentIsoFree,
      Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv, Iso.symm_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, toQuasicoherent_map_hom,
      freeIsoDual_hom_hom, dualFunctor_map_hom]
    simp only [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, Iso.trans_inv, eqToIso.inv,
      freeIsoDual_hom_hom, dualFunctor_map_hom, Category.assoc,
      eqToHom_refl, Category.id_comp]
    erw [Category.id_comp, ← Category.assoc]
    have hi := TauCeti.SheafOfModules.dualFreeι_comp_dualFreeIso_hom
      (R := (B).sheaf) (ULift.up i : ULift.{u} (Fin 2))
    erw [← hi, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  rw [h, dualCoord, Category.assoc, ← Category.assoc _ _ (readUnit B),
    ← NatTrans.comp_app, ← pre_map, summand_trivialization]
  simpa only [ULift.up.injEq] using read_dualFree B (ULift.up i : ULift.{u} (Fin 2)) (ULift.up l : ULift.{u} (Fin 2))

variable {L : InvertibleSheaf (threefoldExceptional o)} (a b : Γ(L.obj, ⊤))

private def pushSignedRow : (Q).obj ⟶ threefoldExceptionalQuotient o L :=
  (Scheme.Modules.pullbackPushforwardAdjunction (j)).homEquiv _ _
    (eqToHom (QuasicoherentSheaf.pullback_obj_obj (j) Q).symm ≫
      (threefoldAmbientCenterRow o a b).hom)

private theorem pushSignedRow_eq :
    pushSignedRow o a b =
      dualCoord B 0 ≫ threefoldExceptionalSectionMap o L b +
        dualCoord B 1 ≫ threefoldExceptionalSectionMap o L (-a) := by
  let e := threefoldAmbientDualIsoFree o
  let r := threefoldCenterCoordinates o a b
  let h := Scheme.Modules.pullbackPushforwardAdjunction (j)
  have hgen (i : Fin 2) :
      ambientGenerator Q e i ≫ pushSignedRow o a b = threefoldExceptionalSectionMap o L (r i) := by
    rw [pushSignedRow, ← Adjunction.homEquiv_naturality_left]
    erw [signedRow_generator (j) Q e L r i]
    apply (Scheme.Modules.unitHomEquivTop (threefoldExceptionalQuotient o L)).injective
    rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
    change Scheme.Modules.Hom.app (h.homEquiv O L.obj ((Scheme.Modules.pullbackObjUnitIso (j)).hom ≫
      L.obj.unitHomEquivTop.symm (r i))) ⊤ (1 : Γ(B, ⊤)) =
      Scheme.Modules.Hom.app (threefoldExceptionalSectionMap o L (r i)) ⊤ (1 : Γ(B, ⊤))
    rw [threefoldExceptionalSectionMap_app_one, Adjunction.homEquiv_naturality_right,
      Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change Scheme.Modules.Hom.app (L.obj.unitHomEquivTop.symm (r i)) ((j) ⁻¹ᵁ ⊤)
      ((j).app ⊤ 1) = _
    rw [map_one]
    exact (L.obj.unitHomEquivTop_symm_val_app (r i) _ 1).trans (one_smul _ _)
  have he : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  apply (cancel_epi (eqToHom (QuasicoherentSheaf.free_obj B (ULift.{u} (Fin 2))).symm ≫ e.inv.hom)).mp
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (ULift.{u} (Fin 2)))
  rintro ⟨i⟩
  rw [SheafOfModules.freeCofan_inj, ← Category.assoc, ← Category.assoc _ (_ ≫ _) (_ + _)]
  change ambientGenerator Q e i ≫ _ = ambientGenerator Q e i ≫ _
  rw [hgen, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
  fin_cases i <;> simp [ambientGenerator_coord, e, r, threefoldCenterCoordinates]

private theorem kernelSection {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) (hx : Scheme.Modules.Hom.app f U x = 0) :
    ∃ z : Γ(kernel f, U), Scheme.Modules.Hom.app (kernel.ι f) U z = x := by
  let F := Scheme.Modules.sectionsFunctor U
  have : PreservesFiniteLimits F := by
    change PreservesFiniteLimits ((_root_.SheafOfModules.forget X.ringCatSheaf) ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.obj (Opposite.op U))
    infer_instance
  let d := PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)
  let y : LinearMap.ker (F.map f).hom := ⟨x, hx⟩
  refine ⟨d.inv y, ?_⟩
  have h : d.hom ≫ ModuleCat.ofHom (LinearMap.ker (F.map f).hom).subtype = F.map (kernel.ι f) := by
    dsimp only [d, Iso.trans_hom]
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have h' : d.inv ≫ F.map (kernel.ι f) = ModuleCat.ofHom (LinearMap.ker (F.map f).hom).subtype := by
    rw [← h, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h' y

private theorem dualCoord_pairing (U : (B).affineOpens)
    (s : Γ((Q).obj, U.val)) (r t : Γ(B, U.val)) :
    let F := Scheme.Modules.sectionsFunctor U.val
    let d := affineOpenDualSectionsIso U.property (threefoldAmbientBundle o)
    let ψ := d.inv.hom s
    let u := F.map (summand B 0) r - F.map (summand B 1) t
    ∃ g : Γ(B, U.val) →ₗ[Γ(B, U.val)] Γ(B, U.val),
      r * (show Γ(B, U.val) from F.map (dualCoord B 0) s) - t * (show Γ(B, U.val) from F.map (dualCoord B 1) s) = g (ψ u) := by
  intro F d ψ u
  let μ := affineOpenDualSectionsIso U.property (𝟙_ (FiniteLocallyFreeSheaf B))
  let R := Γ(B, U.val)
  let α : R →ₗ[R] Module.Dual R R := LinearMap.toSpanSingleton R _ (LinearMap.id : R →ₗ[R] R)
  let g : R →ₗ[R] R := ((F.map (readUnit B)).hom.comp μ.hom.hom).comp α
  have hc (i : Fin 2) (z : R) : z * (show Γ(B, U.val) from F.map (dualCoord B i) s) =
      g (ψ (F.map (summand B i) z)) := by
    let f : 𝟙_ (FiniteLocallyFreeSheaf B) ⟶ threefoldAmbientBundle o :=
      ObjectProperty.homMk (summand B i)
    have hn := affineOpenDualSectionsIso_naturality U.property f
    have hi : d.hom ψ = s := d.toLinearEquiv.apply_symm_apply s
    have hv : μ.hom ((F.map (summand B i)).hom.dualMap ψ) =
        F.map ((pre (summand B i)).app O) s := by
      exact (ConcreteCategory.congr_hom hn ψ).trans
        (congrArg (F.map ((pre (summand B i)).app O)) hi)
    have ha : α (ψ (F.map (summand B i) z)) = z • (F.map (summand B i)).hom.dualMap ψ := by
      apply LinearMap.ext
      intro y
      change ψ (F.map (summand B i) z) * y = z * ψ (F.map (summand B i) y)
      have h (x : R) : ψ (F.map (summand B i) x) = x * ψ (F.map (summand B i) (1 : R)) := by
        have he : x = x • (1 : R) := (mul_one _).symm
        exact (congrArg (fun a : R ↦ ψ (F.map (summand B i) a)) he).trans (by rw [map_smul, map_smul]; rfl)
      rw [h z, h y]
      ring
    change _ = F.map (readUnit B) (μ.hom (α _))
    erw [ha, map_smul, map_smul, hv, dualCoord, F.map_comp, ConcreteCategory.comp_apply]
    rfl
  refine ⟨g, ?_⟩
  dsimp only [u]
  rw [hc, hc, map_sub, map_sub]

/-- If a functional becomes divisible by the Cartier equation on the elementary
kernel, then its reduction annihilates the signed kernel line. -/
theorem threefoldAmbientCenterRow_annihilates (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o L a b) U.val)
    (hV : Scheme.Modules.isFiniteLocallyFree _ (threefoldElementaryKernel o L a b))
    (s : Γ((Q).obj, U.val))
    (v : Γ((dual (⟨_, hV⟩ : FiniteLocallyFreeSheaf B)).obj, U.val))
    (hv : Scheme.Modules.Hom.app (dualFunctor.map
      (threefoldKernelBundleInclusion o L a b hV).op).hom U.val s = c.t • v) :
    Scheme.Modules.Hom.app (threefoldAmbientCenterRow o a b).hom ((j) ⁻¹ᵁ U.val)
      (pullbackQuasicoherentSection (j) Q s) = 0 := by
  let F := Scheme.Modules.sectionsFunctor U.val
  let f := threefoldExceptionalSectionRow o L a b
  let R := Γ(B, U.val)
  let q := Ideal.Quotient.mk (Ideal.span ({c.t} : Set R))
  let x := F.map (summand B 0) (1 : R)
  let y := F.map (summand B 1) (1 : R)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c.quotientEquiv (F.map f y))
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (c.quotientEquiv (F.map f x))
  let z := F.map (summand B 0) r - F.map (summand B 1) t
  have hz : F.map f z = 0 := by
    have he : z = r • x - t • y := by
      dsimp only [z,x,y]
      rw [← map_smul, ← map_smul]
      exact congrArg₂ (· - ·) (congrArg _ (mul_one r).symm) (congrArg _ (mul_one t).symm)
    apply c.quotientEquiv.injective
    rw [he, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ← ht, ← hr, map_zero]
    exact sub_eq_zero.mpr (mul_comm (q r) (q t))
  obtain ⟨w, hw⟩ := kernelSection f U.val z hz
  obtain ⟨g, hg⟩ := dualCoord_pairing o U s r t
  let e := affineOpenDualSectionsIso U.property (threefoldAmbientBundle o)
  let d := affineOpenDualSectionsIso U.property (⟨_, hV⟩ : FiniteLocallyFreeSheaf B)
  have hd : e.inv.hom s z = c.t * d.inv.hom v w := by
    let l := threefoldKernelBundleInclusion o L a b hV
    have hn := affineOpenDualSectionsIso_naturality U.property l
    have hp : d.hom ((F.map (kernel.ι f)).hom.dualMap (e.inv.hom s)) = c.t • v := by
      refine (ConcreteCategory.congr_hom hn (e.inv.hom s)).trans ?_
      change F.map (dualFunctor.map l.op).hom (e.hom (e.inv s)) = _
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
      exact hv
    have hm : (F.map (kernel.ι f)).hom.dualMap (e.inv.hom s) = c.t • d.inv.hom v := by
      apply d.toLinearEquiv.injective
      rw [map_smul]
      exact hp.trans (congrArg (c.t • ·) (d.toLinearEquiv.apply_symm_apply v).symm)
    rw [← hw]
    exact LinearMap.congr_fun hm w
  let u : R := F.map (dualCoord B 0) s
  let u' : R := F.map (dualCoord B 1) s
  have hzero : q (r * u - t * u') = 0 := by
    change r * u - t * u' = g (e.inv.hom s z) at hg
    rw [hg, hd, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨g (d.inv.hom v w), g.map_smul c.t _⟩
  have hneg : F.map (threefoldExceptionalSectionMap o L (-a)) (1 : R) = - F.map f x := by
    dsimp only [x, summand, f]
    erw [ite_eq_left rfl, ← ConcreteCategory.comp_apply, ← F.map_comp, threefoldExceptionalSectionRow,
      biprod.inl_desc]
    erw [Scheme.Modules.sectionsFunctor_map, Scheme.Modules.sectionsFunctor_map,
      threefoldExceptionalSectionMap_app_one, threefoldExceptionalSectionMap_app_one, map_neg]
  have hy : F.map (threefoldExceptionalSectionMap o L b) (1 : R) = F.map f y := by
    dsimp only [y, summand, f]
    erw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ← ConcreteCategory.comp_apply,
      ← F.map_comp, threefoldExceptionalSectionRow, biprod.inr_desc]
    rfl
  have hval (σ : Γ(L.obj, ⊤)) (z' : R) :
      F.map (threefoldExceptionalSectionMap o L σ) z' =
        z' • F.map (threefoldExceptionalSectionMap o L σ) (1 : R) := by
    rw [← map_smul]
    exact congrArg _ (mul_one z').symm
  have hrow : F.map (pushSignedRow o a b) s = 0 := by
    erw [pushSignedRow_eq, F.map_add, F.map_comp, F.map_comp]
    change F.map (threefoldExceptionalSectionMap o L b) u +
      F.map (threefoldExceptionalSectionMap o L (-a)) u' = 0
    rw [hval b u, hval (-a) u', hy, hneg,
      smul_neg, ← sub_eq_add_neg]
    apply c.quotientEquiv.injective
    rw [map_sub, map_smul, map_smul, ← hr, ← ht, map_zero]
    change q u * q r - q u' * q t = 0
    rw [map_sub, map_mul, map_mul] at hzero
    rw [mul_comm (q u), mul_comm (q u'), hzero]
  rw [pushSignedRow, Adjunction.homEquiv_unit] at hrow
  unfold pullbackQuasicoherentSection
  erw [Scheme.Hom.pullbackSections_apply]
  exact hrow

section Charts
variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
local notation "V" => (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ :
  FiniteLocallyFreeSheaf B)

/-- The signed source section is cut out by `(t,X)` and by the unit ideal
in the same two charts used for the rational transformation. -/
theorem threefoldAmbientSourceCenterIdeal_of_bases
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t})
    (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val))
    (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((dual V).obj, U.val))
    (hv₁ : Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1) :
    let R := Γ(B, U.val)
    let θ := fun i ↦ projectiveLine.polynomialChartι R i ≫
      threefoldAmbientProjectiveChart o ⟨U.val, U.property⟩ v₀
    let J := threefoldAmbientSourceCenterIdeal o a b hab
    J.comap (θ 0) = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span ({C c.t, Polynomial.X} : Set R[X])).map (Scheme.ΓSpecIso (.of R[X])).inv.hom) ∧
      J.comap (θ 1) = ⊤ := by
  let w := pullbackQuasicoherentBasis (j) Q U.property (U.property.preimage (j)) v₀
  have hw := pullbackQuasicoherentBasis_apply (j) Q U.property (U.property.preimage (j)) v₀
  apply threefoldAmbientSourceCenterIdeal_charts o a b hab ⟨U.val, U.property⟩ c.t hI v₀ w hw
  erw [hw 1]
  exact threefoldAmbientCenterRow_annihilates o a b U c hV (v₀ 1) (v 1) hv₁

end Charts
end DKInequality
