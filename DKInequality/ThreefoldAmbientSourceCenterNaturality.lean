module

public import DKInequality.ThreefoldAmbientSourceCenter
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Compatibility of the signed section with the product presentation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section
noncomputable section
namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace AmbientComparison

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

private abbrev sym {T : Scheme.{u}} (F : QuasicoherentSheaf T) :=
  (gradedSymmetricAlgebra T).obj F

private def comparison {F : QuasicoherentSheaf Y} {G : QuasicoherentSheaf X}
    (e : (QuasicoherentSheaf.pullback f).obj F ≅ G) :
    sym G ≅ (GradedQuasicoherentAlgebra.pullback f).obj (sym F) :=
  (gradedSymmetricAlgebra X).mapIso e.symm ≪≫ gradedSymmetricAlgebraPullbackIso f F

private def linearPart {F : QuasicoherentSheaf Y} {G : QuasicoherentSheaf X}
    (e : (QuasicoherentSheaf.pullback f).obj F ≅ G) :
    (Scheme.Modules.pullback f).obj F.obj ⟶ G.obj :=
  eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm ≫ e.hom.hom

private abbrev chartMap {F : QuasicoherentSheaf Y} {G : QuasicoherentSheaf X}
    (e : (QuasicoherentSheaf.pullback f).obj F ≅ G)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) :=
  (CommMon.gradedSectionsGradedHom (comparison f e).inv.hom V).comp
    ((sym F).pullbackGradedSectionsGradedHom f h)

private theorem chartMap_scalar {F : QuasicoherentSheaf Y} {G : QuasicoherentSheaf X}
    (e : (QuasicoherentSheaf.pullback f).obj F ≅ G)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y, U)) :
    chartMap f e h (algebraMap Γ(Y, U) _ r) = algebraMap Γ(X, V) _ (f.appLE U V h r) := by
  dsimp only [chartMap, GradedRingHom.comp_apply]
  rw [pullbackGradedSectionsGradedHom_apply, pullbackGradedSections_algebraMap,
    CommMon.gradedSectionsGradedHom_apply, AlgHom.commutes]

private theorem chartMap_linear {F : QuasicoherentSheaf Y} {G : QuasicoherentSheaf X}
    (e : (QuasicoherentSheaf.pullback f).obj F ≅ G)
    {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    chartMap f e h (gradedSymmetricAlgebraSectionsEquiv F hU
        (_root_.SymmetricAlgebra.ι Γ(Y, U) _ s)) =
      gradedSymmetricAlgebraSectionsEquiv G hV (_root_.SymmetricAlgebra.ι Γ(X, V) _
        (Scheme.Modules.Hom.app (linearPart f e) V (f.pullbackSectionsLE F.obj U V h s))) := by
  let F' := (QuasicoherentSheaf.pullback f).obj F
  let A := sym F
  let A' := sym F'
  let ι := ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F).hom ≫ eqToHom (degree_obj_obj A 1)
  let ι' := ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F').hom ≫ eqToHom (degree_obj_obj A' 1)
  let d := gradedSymmetricAlgebraPullbackIso f F
  let v := f.pullbackSectionsLE F.obj U V h s
  let a := eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm
  let b := eqToHom (pullback_obj_obj_X f A 1).symm
  let s' := Scheme.Modules.Hom.app a V v
  have hh : a ≫ ι' ≫ d.hom.hom.hom.hom 1 = (Scheme.Modules.pullback f).map ι ≫ b := by
    have hc : ι' ≫ d.hom.hom.hom.hom 1 = eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
        (Scheme.Modules.pullback f).map ι ≫ b :=
      (Category.assoc _ _ _).trans (gradedSymmetricAlgebraPullbackIso_hom_degreeOne f F)
    rw [hc, ← Category.assoc a, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hp : A.pullbackGradedSectionsGradedHom f h (gradedSymmetricAlgebraSectionsEquiv F hU
        (_root_.SymmetricAlgebra.ι Γ(Y, U) _ s)) =
      CommMon.gradedSectionsGradedHom d.hom.hom V
        (gradedSymmetricAlgebraSectionsEquiv F' hV (_root_.SymmetricAlgebra.ι Γ(X, V) _ s')) := by
    rw [gradedSymmetricAlgebraSectionsEquiv_ι, gradedSymmetricAlgebraSectionsEquiv_ι,
      pullbackGradedSectionsGradedHom_apply, pullbackGradedSections_of,
      CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of]
    apply congrArg (DirectSum.of _ 1)
    erw [← f.pullbackSectionsLE_naturality F.obj U V h ι s]
    have H := ConcreteCategory.congr_hom (congrArg (fun g ↦ Scheme.Modules.Hom.app g V) hh) v
    erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at H
    exact H.symm
  have he : d.hom.hom ≫ (comparison f e).inv.hom = ((gradedSymmetricAlgebra X).map e.hom).hom := by
    apply congrArg (fun t : A' ⟶ sym G ↦ t.hom)
    change d.hom ≫ d.inv ≫ (gradedSymmetricAlgebra X).map e.hom = _
    rw [Iso.hom_inv_id_assoc]
  dsimp only [chartMap, GradedRingHom.comp_apply]
  erw [hp, ← GradedRingHom.comp_apply, ← CommMon.gradedSectionsGradedHom_comp, he,
    CommMon.gradedSectionsGradedHom_apply, gradedSymmetricAlgebraSectionsEquiv_naturality,
    _root_.SymmetricAlgebra.map_apply_ι]
  rfl

/-- Checking scalars and degree-one sections suffices to identify the graded
homomorphisms obtained from successive base changes. -/
private theorem chartMap_comp {F : QuasicoherentSheaf Z} {G : QuasicoherentSheaf Y}
    {H : QuasicoherentSheaf X} (e : (QuasicoherentSheaf.pullback g).obj F ≅ G)
    (d : (QuasicoherentSheaf.pullback f).obj G ≅ H)
    (b : (QuasicoherentSheaf.pullback (f ≫ g)).obj F ≅ H)
    (hb : (Scheme.Modules.pullbackComp f g).inv.app F.obj ≫
        (Scheme.Modules.pullback f).map (linearPart g e) ≫ linearPart f d = linearPart (f ≫ g) b)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (h : V ≤ g ⁻¹ᵁ U) (l : W ≤ f ⁻¹ᵁ V) :
    (chartMap f d l).comp (chartMap g e h) =
      chartMap (f ≫ g) b (show W ≤ (f ≫ g) ⁻¹ᵁ U from l.trans (Set.preimage_mono h)) := by
  ext x : 1
  obtain ⟨z, rfl⟩ := (gradedSymmetricAlgebraSectionsEquiv F hU).surjective x
  induction z using _root_.SymmetricAlgebra.induction with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | algebraMap r =>
    rw [AlgEquiv.commutes, GradedRingHom.comp_apply, chartMap_scalar, chartMap_scalar,
      chartMap_scalar, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  | ι s =>
    rw [GradedRingHom.comp_apply, chartMap_linear g e hU hV h, chartMap_linear f d hV hW l,
      chartMap_linear (f ≫ g) b hU hW]
    erw [← f.pullbackSectionsLE_naturality _ V W l (linearPart g e),
      ← g.pullbackSectionsLE_comp F.obj U f V h l, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, hb]

private def preimageCover [IsAffineHom f] (H : QuasicoherentSheaf X) :
    (sym H).obj.relativeProj.OpenCover where
  I₀ := Y.AffineZariskiSite
  X U := (sym H).obj.relativeProjCover.X (affinePreimageChart f U)
  f U := (sym H).obj.relativeProjCover.f (affinePreimageChart f U)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y ↦ ?_, fun U ↦ (sym H).obj.relativeProjCover.map_prop _⟩
    obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f ((sym H).obj.relativeProjToBase y) ∈ ⊤ from trivial)
    let U' : Y.AffineZariskiSite := ⟨U, hU⟩
    have h : y ∈ ((sym H).obj.relativeProjCover.f (affinePreimageChart f U')).opensRange := by
      rw [← (sym H).obj.relativeProjToBase_preimage]
      exact hy
    exact ⟨U', Scheme.Hom.mem_opensRange.mp h⟩


/-- Glue the comparison over affine preimages of base charts. -/
private theorem proj_comp [IsAffine Z] [IsAffineHom f]
    {F : QuasicoherentSheaf Z} {G : QuasicoherentSheaf Y}
    {H : QuasicoherentSheaf X} (e : (QuasicoherentSheaf.pullback g).obj F ≅ G)
    (d : (QuasicoherentSheaf.pullback f).obj G ≅ H)
    (b : (QuasicoherentSheaf.pullback (f ≫ g)).obj F ≅ H)
    (hb : (Scheme.Modules.pullbackComp f g).inv.app F.obj ≫
        (Scheme.Modules.pullback f).map (linearPart g e) ≫ linearPart f d = linearPart (f ≫ g) b) :
    (relativeProjIsoOfGradedIso (comparison f d)).hom ≫ relativeProjMapOfAffine (sym G) f ≫
      (relativeProjIsoOfGradedIso (comparison g e)).hom ≫ relativeProjBaseChangeMap (sym F) g =
    (relativeProjIsoOfGradedIso (comparison (f ≫ g) b)).hom ≫ relativeProjBaseChangeMap (sym F) (f ≫ g) := by
  apply Scheme.Cover.hom_ext (preimageCover f H)
  intro U
  let V := affinePreimageChart f U
  obtain ⟨_, hd⟩ := relativeProjIsoOfGradedIso_chart (comparison f d) V
  obtain ⟨_, hf⟩ := relativeProjMapOfAffine_chart (sym G) f U
  obtain ⟨_, he⟩ := relativeProjIsoOfGradedIso_chart (comparison g e) U
  obtain ⟨_, hg⟩ := relativeProjBaseChangeMap_chart (sym F) g U
  obtain ⟨_, hb'⟩ := relativeProjIsoOfGradedIso_chart (comparison (f ≫ g) b) V
  obtain ⟨_, hfg⟩ := relativeProjBaseChangeMap_chart (sym F) (f ≫ g) V
  change (sym H).obj.relativeProjCover.f V ≫ _ = (sym H).obj.relativeProjCover.f V ≫ _
  erw [reassoc_of% hd, reassoc_of% hf, reassoc_of% he, hg, reassoc_of% hb', hfg]
  rw [← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp]
  apply Proj.map_congr
  exact chartMap_comp f g e d b hb (isAffineOpen_top Z) U.property V.property
    (show U.toOpens ≤ g ⁻¹ᵁ ⊤ by simp) le_rfl

private def freeComparison (ι : Type u) [Finite ι] :
    (QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free Y ι) ≅ QuasicoherentSheaf.free X ι :=
  ObjectProperty.isoMk _
    (eqToIso (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free Y ι)) ≪≫
      (Scheme.Modules.pullback f).mapIso (eqToIso (QuasicoherentSheaf.free_obj Y ι)) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι ≪≫
      eqToIso (QuasicoherentSheaf.free_obj X ι).symm)

set_option maxHeartbeats 800000 in
open Scheme.Modules in
/-- The canonical trivializations for the two pullbacks agree on the free generators. -/
private theorem free_comp (ι : Type u) :
    (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.free (R := Z.ringCatSheaf) ι) ≫
        (Scheme.Modules.pullback f).map (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom ι).hom ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι).hom =
      (SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom ι).hom := by
  let a := SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom ι
  let b := SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι
  let c := SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom ι
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let α := Scheme.Modules.pullbackComp f g
  have basis (i : ι) : F.map (SheafOfModules.ιFree i) ≫ b.hom =
      (pullbackObjUnitIso f).hom ≫ SheafOfModules.ιFree i := by
    rw [pullbackObjUnitIso_hom]
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ _
  have basis' (i : ι) : G.map (SheafOfModules.ιFree i) ≫ c.hom =
      (pullbackObjUnitIso g).hom ≫ SheafOfModules.ιFree i := by
    rw [pullbackObjUnitIso_hom]
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ _
  apply (cancel_epi a.inv).mp
  erw [Iso.inv_hom_id]
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan ι)
  intro i
  have hn : (Scheme.Modules.pullback (f ≫ g)).map (SheafOfModules.ιFree i) ≫ α.inv.app _ =
      α.inv.app _ ≫ F.map (G.map (SheafOfModules.ιFree i)) := α.inv.naturality _
  have hgen : F.map (G.map (SheafOfModules.ιFree i)) ≫ F.map c.hom ≫ b.hom =
      F.map (pullbackObjUnitIso g).hom ≫ (pullbackObjUnitIso f).hom ≫ SheafOfModules.ιFree i := by
    rw [← F.map_comp_assoc, basis', F.map_comp, Category.assoc]
    exact congrArg (F.map (pullbackObjUnitIso g).hom ≫ ·) (basis i)
  have hunit := pullbackObjUnitIso_comp_assoc f g (SheafOfModules.ιFree i)
  erw [SheafOfModules.freeCofan_inj, Category.comp_id, ιFree_pullbackObjFreeIso_inv_assoc,
    Category.assoc _ ((Scheme.Modules.pullback (f ≫ g)).map _) _, reassoc_of% hn, hgen]
  exact (congrArg ((pullbackObjUnitIso (f ≫ g)).inv ≫ ·) hunit).trans (Iso.inv_hom_id_assoc _ _)

private theorem linearPart_comp (ι : Type u) [Finite ι] {G : QuasicoherentSheaf Y}
    (e : G ≅ QuasicoherentSheaf.free Y ι) :
    (Scheme.Modules.pullbackComp f g).inv.app (QuasicoherentSheaf.free Z ι).obj ≫
      (Scheme.Modules.pullback f).map (linearPart g (freeComparison g ι ≪≫ e.symm)) ≫
      linearPart f (Iso.refl ((QuasicoherentSheaf.pullback f).obj G)) =
    linearPart (f ≫ g) (freeComparison (f ≫ g) ι ≪≫
      ((QuasicoherentSheaf.pullback f).mapIso e ≪≫ freeComparison f ι).symm) := by
  simp only [linearPart, freeComparison, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.refl_hom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    ObjectProperty.isoMk_hom, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom,
    eqToIso.hom, eqToIso.inv, Functor.mapIso_hom, Functor.mapIso_inv,
    QuasicoherentSheaf.pullback_map_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp,
    CategoryTheory.Functor.map_id, ← free_comp f g ι, Iso.hom_inv_id_assoc]

variable {k : Type u} [Field k]

private theorem product_snd (p : X ⟶ Spec (.of k)) {F : QuasicoherentSheaf X}
    (e : F ≅ QuasicoherentSheaf.free X (ULift.{u} (Fin 2))) :
    let M := QuasicoherentSheaf.free (Spec (.of k)) (ULift.{u} (Fin 2))
    (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra X).mapIso e)).hom ≫
      (freeRankTwoRelativeProjIsoThreefoldProduct p).val.hom ≫
        pullback.snd p (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) =
    (relativeProjIsoOfGradedIso (comparison p (freeComparison p (ULift.{u} (Fin 2)) ≪≫ e.symm))).hom ≫
      relativeProjBaseChangeMap (sym M) p ≫ (sym M).obj.relativeProjIsoProj.inv ≫
        (freeRankTwoRelativeProjIsoProjectiveLine k).val.hom := by
  intro M
  dsimp only [comparison, Iso.trans_symm, freeRankTwoRelativeProjIsoThreefoldProduct,
    freeRelativeProjPullbackIso, symmetricRelativeProjPullbackIso, Iso.trans_hom, asIso_hom]
  simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id,
    Functor.mapIso_trans, relativeProjIsoOfGradedIso_trans, Iso.trans_hom]
  erw [reassoc_of% (relativeProjPullbackIso (sym M) p).property.2]
  rfl

/-- The second component of the product presentation is unchanged after
pulling the trivialization back along an affine morphism. -/
private theorem product_naturality [IsAffineHom f] (p : Y ⟶ Spec (.of k))
    {F : QuasicoherentSheaf Y} (e : F ≅ QuasicoherentSheaf.free Y (ULift.{u} (Fin 2))) :
    let e' := (QuasicoherentSheaf.pullback f).mapIso e ≪≫ freeComparison f (ULift.{u} (Fin 2))
    let π := TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)
    (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso f F)).hom ≫
      relativeProjMapOfAffine (sym F) f ≫
      (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra Y).mapIso e)).hom ≫
      (freeRankTwoRelativeProjIsoThreefoldProduct p).val.hom ≫ pullback.snd p π =
    (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra X).mapIso e')).hom ≫
      (freeRankTwoRelativeProjIsoThreefoldProduct (f ≫ p)).val.hom ≫ pullback.snd (f ≫ p) π := by
  intro e' π
  let r := Iso.refl ((QuasicoherentSheaf.pullback f).obj F)
  have hr : comparison f r = gradedSymmetricAlgebraPullbackIso f F := by
    apply Iso.ext
    change (gradedSymmetricAlgebra X).map (𝟙 _) ≫ _ = _
    rw [(gradedSymmetricAlgebra X).map_id, Category.id_comp]
  have hc := proj_comp f p (freeComparison p (ULift.{u} (Fin 2)) ≪≫ e.symm) r
    (freeComparison (f ≫ p) (ULift.{u} (Fin 2)) ≪≫ e'.symm)
    (linearPart_comp f p (ULift.{u} (Fin 2)) e)
  rw [hr] at hc
  rw [product_snd p e, product_snd (f ≫ p) e', reassoc_of% hc]

private theorem quotient_comp {F G H : QuasicoherentSheaf X} (e : F ≅ G)
    (q : G ⟶ H) [Epi q.hom] [Epi (e.hom ≫ q).hom] :
    (symmetricRelativeProjClosedImmersion (e.hom ≫ q)).val ≫
      (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra X).mapIso e)).hom =
    (symmetricRelativeProjClosedImmersion q).val := by
  apply Scheme.Cover.hom_ext (sym H).obj.relativeProjCover
  intro U
  obtain ⟨_, h₁⟩ := symmetricRelativeProjClosedImmersion_chart (e.hom ≫ q) U
  obtain ⟨_, h₂⟩ := symmetricRelativeProjClosedImmersion_chart q U
  obtain ⟨_, h₃⟩ := relativeProjIsoOfGradedIso_chart ((gradedSymmetricAlgebra X).mapIso e) U
  rw [reassoc_of% h₁, h₃, h₂, ← Category.assoc, ← Proj.map_comp]
  apply congrArg (· ≫ (sym G).obj.relativeProjCover.f U)
  apply Proj.map_congr
  have h : ((gradedSymmetricAlgebra X).mapIso e).inv.hom ≫
      ((gradedSymmetricAlgebra X).map (e.hom ≫ q)).hom = ((gradedSymmetricAlgebra X).map q).hom := by
    apply congrArg (fun t : sym G ⟶ sym H ↦ t.hom)
    change (gradedSymmetricAlgebra X).map e.inv ≫ (gradedSymmetricAlgebra X).map (e.hom ≫ q) = _
    rw [← Functor.map_comp, Iso.inv_hom_id_assoc]
  rw [← CommMon.gradedSectionsGradedHom_comp, h]

end AmbientComparison

open AmbientComparison

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (a b : Γ(L.obj, ⊤))
variable (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)

/-- The signed section constructed in the actual dual projectivization
is exactly the original center in the product presentation. -/
theorem threefoldAmbientSourceCenterι_comp_iso :
    threefoldAmbientSourceCenterι o a b hab ≫ (threefoldAmbientProjectiveIsoIntermediate o).val.hom =
      threefoldCenterι o a b hab := by
  let E := threefoldExceptional o
  let B := threefoldBlownUpBase o
  let j := threefoldExceptionalι o
  let bMap := threefoldBaseBlowupMap o ≫ p
  let π := TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)
  let q := projectiveLineSectionRow L (threefoldCenterCoordinates o a b)
  let e := threefoldAmbientExceptionalDualIsoFree o
  have hq : Epi q.hom := projectiveLineSectionRow_epi L _ (threefoldCenterCoordinates_cover o a b hab)
  have hr : Epi (e.hom ≫ q).hom := threefoldAmbientCenterRow_epi o a b hab
  have hn := product_naturality j bMap (threefoldAmbientDualIsoFree o)
  have hq' := quotient_comp e q
  apply pullback.hom_ext
  · rw [Category.assoc, (threefoldAmbientProjectiveIsoIntermediate o).property,
      threefoldAmbientSourceCenterι_over, threefoldCenterι_fst]
  · have hi : threefoldExceptionalProductι o ≫ pullback.snd bMap π = pullback.snd (j ≫ bMap) π :=
      pullback.lift_snd _ _ _
    rw [threefoldCenterι, Category.assoc (threefoldCenterSection o a b hab), hi]
    let P := sym (invertibleQuasicoherent L)
    have hp := isIso_relativeProjToBase_invertible L
    change ((inv P.obj.relativeProjToBase ≫ (symmetricRelativeProjClosedImmersion (e.hom ≫ q)).val ≫
      (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j (threefoldAmbientDual o))).hom ≫
      relativeProjMapOfAffine (sym (threefoldAmbientDual o)) j) ≫
      (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra B).mapIso (threefoldAmbientDualIsoFree o))).hom ≫
      (freeRankTwoRelativeProjIsoThreefoldProduct bMap).val.hom) ≫ pullback.snd bMap π =
      (inv P.obj.relativeProjToBase ≫ (symmetricRelativeProjClosedImmersion q).val ≫
        (freeRankTwoRelativeProjIsoThreefoldProduct (j ≫ bMap)).val.hom) ≫ pullback.snd (j ≫ bMap) π
    simp only [Category.assoc]
    erw [hn, reassoc_of% hq']

end DKInequality