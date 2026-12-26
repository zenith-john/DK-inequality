module

public import DKInequality.SymmetricProjCoordinates
public import DKInequality.RelativeProjAffineMorphism
public import DKInequality.ProjectiveBundles
public import DKInequality.ProjectiveLineScaledChart

/-! Polynomial coordinates for compatible bases under affine base change. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry DirectSum Polynomial
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section
noncomputable section

namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The projective comparison in the basis `v` over an affine open. -/
@[expose] def symmetricBasisProjIso {Y : Scheme.{u}} (F : QuasicoherentSheaf Y)
    (U : Y.AffineZariskiSite) (v : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(F.obj, U.toOpens)) :
    Proj (((gradedSymmetricAlgebra Y).obj F).obj.gradedSectionsGrading U.toOpens) ≅
      projectiveLine (Y.presheaf.obj (.op U.toOpens)) :=
  symmetricSectionsProjIso F U.property ≪≫ Proj.symmetricAlgebraMapIso _ v.equivFun.symm

set_option backward.isDefEq.respectTransparency false in
private theorem symmetricBasisProjIso_hom_eq_map {Y : Scheme.{u}} (F : QuasicoherentSheaf Y)
    (U : Y.AffineZariskiSite) (v : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(F.obj, U.toOpens)) :
    let R := Y.presheaf.obj (.op U.toOpens)
    let a := (symmetricSectionsGradedHom F U.property).comp
      (_root_.SymmetricAlgebra.gradedMap R v.equivFun.symm.toLinearMap)
    ∃ ha, (symmetricBasisProjIso F U v).hom = Proj.map a ha := by
  dsimp only [symmetricBasisProjIso, Iso.trans_hom]
  rw [symmetricSectionsProjIso, Proj.mapIso_hom, Proj.symmetricAlgebraMapIso_hom, ← Proj.map_comp]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem symmetricBasisProjIso_inv_eq_map {Y : Scheme.{u}} (F : QuasicoherentSheaf Y)
    (U : Y.AffineZariskiSite) (v : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(F.obj, U.toOpens)) :
    let R := Y.presheaf.obj (.op U.toOpens)
    let a := (_root_.SymmetricAlgebra.gradedMap R v.equivFun.toLinearMap).comp
      (symmetricSectionsGradedInv F U.property)
    ∃ ha, (symmetricBasisProjIso F U v).inv = Proj.map a ha := by
  dsimp only [symmetricBasisProjIso, Iso.trans_inv]
  rw [symmetricSectionsProjIso, Proj.mapIso_inv, Proj.symmetricAlgebraMapIso_inv, ← Proj.map_comp]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- If an isomorphism of rank-two modules is diagonal in affine bases, the
actual relative projective map is given by the unit ratio in these charts. -/
theorem symmetricBasisProjIso_iso_polynomialChart {Y : Scheme.{u}}
    {F G : QuasicoherentSheaf Y} (q : F ≅ G) (U : Y.AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(F.obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(G.obj, U.toOpens))
    (c : Fin 2 → Γ(Y, U.toOpens)ˣ)
    (hc : ∀ i, Scheme.Modules.Hom.app q.hom.hom U.toOpens (v i) =
      (c i : Γ(Y, U.toOpens)) • w i) (j : Fin 2) :
    let R := Y.presheaf.obj (.op U.toOpens)
    let A := (gradedSymmetricAlgebra Y).obj F
    let B := (gradedSymmetricAlgebra Y).obj G
    projectiveLine.polynomialChartι R j ≫ (symmetricBasisProjIso G U w).inv ≫
      B.obj.relativeProjCover.f U ≫ (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra Y).mapIso q).symm).hom =
    Spec.map (CommRingCat.ofHom (eval₂RingHom (C : R →+* R[X])
      (C ((c j.rev : R) * ↑(c j)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R j ≫
        (symmetricBasisProjIso F U v).inv ≫ A.obj.relativeProjCover.f U := by
  intro R A B
  let eQ := (Scheme.Modules.sectionsFunctor U.toOpens).mapIso
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapIso q)
  let e := (v.equivFun.symm.trans eQ.toLinearEquiv).trans w.equivFun
  have hv (i : Fin 2) : v.equivFun.symm (Pi.single i 1) = v i := by
    apply v.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext l
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases h : i = l <;> simp [h, eq_comm]
  have hw (i : Fin 2) : w.equivFun (w i) = Pi.single i 1 := by
    ext l
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases h : i = l <;> simp [h, eq_comm]
  have he (i : Fin 2) : e (Pi.single i 1) = (c i : R) • (Pi.single i 1 : Fin 2 → R) := by
    change w.equivFun (eQ.hom (v.equivFun.symm (Pi.single i 1))) = _
    rw [hv]
    change w.equivFun (Scheme.Modules.Hom.app q.hom.hom U.toOpens (v i)) = _
    rw [hc, map_smul, hw]
  let dF := symmetricSectionsProjIso F U.property
  let dG := symmetricSectionsProjIso G U.property
  obtain ⟨h, hchart⟩ := relativeProjIsoOfGradedIso_chart ((gradedSymmetricAlgebra Y).mapIso q).symm U
  let t := Proj.symmetricAlgebraMapIso R eQ.toLinearEquiv
  have hn : Proj.map (CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra Y).map q.hom).hom
      U.toOpens) h ≫ dF.hom = dG.hom ≫ t.hom := by
    rw [Proj.symmetricAlgebraMapIso_hom]
    exact symmetricSectionsProjIso_hom_map F U.property q.hom h _
  have hg : (symmetricBasisProjIso G U w).inv ≫
      Proj.map (CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra Y).map q.hom).hom U.toOpens) h =
      (Proj.symmetricAlgebraMapIso R e).hom ≫ (symmetricBasisProjIso F U v).inv := by
    apply (cancel_mono dF.hom).mp
    simp only [symmetricBasisProjIso, Iso.trans_inv, Category.assoc, hn, dF, dG,
      Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
    change (Proj.symmetricAlgebraMapIso R w.equivFun.symm).inv ≫ t.hom =
      (Proj.symmetricAlgebraMapIso R e).hom ≫ (Proj.symmetricAlgebraMapIso R v.equivFun.symm).inv
    dsimp only [e]
    rw [Proj.symmetricAlgebraMapIso_trans, Proj.symmetricAlgebraMapIso_trans,
      Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Iso.symm_hom, ← Proj.symmetricAlgebraMapIso_symm]
    rfl
  dsimp only [A, B]
  rw [hchart]
  simp only [Iso.symm_inv, Functor.mapIso_hom]
  rw [reassoc_of% hg,
    reassoc_of% projectiveLine_polynomialChartι_comp_linearIso e c he j]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- In polynomial coordinates induced by compatible dual bases, the actual
relative `Proj` comparison is induced by the coefficient map on each chart. -/
theorem symmetricBasisProjIso_affinePullback_polynomialChart {X Y : Scheme.{u}}
    (g : X ⟶ Y) [IsAffineHom g] (F : QuasicoherentSheaf Y) (U : Y.AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(F.obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(X, (affinePreimageChart g U).toOpens)
      Γ(((QuasicoherentSheaf.pullback g).obj F).obj, (affinePreimageChart g U).toOpens))
    (hw : ∀ i, w i = Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm)
      (affinePreimageChart g U).toOpens (g.pullbackSections F.obj U.toOpens (v i))) (j : Fin 2) :
    let U' := affinePreimageChart g U
    let R := Y.presheaf.obj (.op U.toOpens)
    let T := X.presheaf.obj (.op U'.toOpens)
    let F' := (QuasicoherentSheaf.pullback g).obj F
    let A := (gradedSymmetricAlgebra Y).obj F
    let A' := (gradedSymmetricAlgebra X).obj F'
    let d := symmetricBasisProjIso F U v
    let d' := symmetricBasisProjIso F' U' w
    projectiveLine.polynomialChartι T j ≫ d'.inv ≫ A'.obj.relativeProjCover.f U' ≫
        (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso g F)).hom ≫
        relativeProjMapOfAffine A g =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (g.app U.toOpens).hom)) ≫
        projectiveLine.polynomialChartι R j ≫ d.inv ≫ A.obj.relativeProjCover.f U := by
  intro U' R T F' A A' d d'
  let e := gradedSymmetricAlgebraPullbackIso g F
  let p := A.pullbackGradedSectionsGradedHom g (V := U'.toOpens) le_rfl
  let q := CommMon.gradedSectionsGradedHom e.inv.hom U'.toOpens
  let s := CommMon.gradedSectionsGradedHom e.hom.hom U'.toOpens
  let a := (symmetricSectionsGradedHom F U.property).comp
    (_root_.SymmetricAlgebra.gradedMap R v.equivFun.symm.toLinearMap)
  let b := (_root_.SymmetricAlgebra.gradedMap T w.equivFun.toLinearMap).comp
    (symmetricSectionsGradedInv F' U'.property)
  obtain ⟨ha, ha'⟩ := symmetricBasisProjIso_hom_eq_map F U v
  obtain ⟨hb, hb'⟩ := symmetricBasisProjIso_inv_eq_map F' U' w
  obtain ⟨hp, hp'⟩ := relativeProjMapOfAffine_chart A g U
  obtain ⟨hq, hq'⟩ := relativeProjIsoOfGradedIso_chart e U'
  let r := b.comp (q.comp (p.comp a))
  have hr : ∃ hr, Proj.map r hr = d'.inv ≫ Proj.map q hq ≫ Proj.map p hp ≫ d.hom := by
    change ∃ hr, Proj.map r hr = (symmetricBasisProjIso F' U' w).inv ≫ _ ≫ _ ≫
      (symmetricBasisProjIso F U v).hom
    rw [hb', ha', ← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp]
    exact ⟨_, rfl⟩
  obtain ⟨hr, hr'⟩ := hr
  have hqs (z : ⨁ n, Γ(A'.obj.X n, U'.toOpens)) : q (s z) = z := by
    have h : e.hom.hom ≫ e.inv.hom = 𝟙 A'.obj :=
      congrArg (fun (t : A' ⟶ A') ↦ t.hom) e.hom_inv_id
    change (q.comp s) z = z
    dsimp only [q, s]
    erw [← CommMon.gradedSectionsGradedHom_comp, h, CommMon.gradedSectionsGradedHom_id]
    rfl
  have hcoord (i : Fin 2) : r (projectiveLine.coord R i) = projectiveLine.coord T i := by
    have hι (C : Type u) [CommRing C] (l : Fin 2) :
        _root_.SymmetricAlgebra.ι C (Fin 2 → C) (Pi.single l 1) = projectiveLine.coord C l := by
      fin_cases l <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord C 0]
    have hv (l : Fin 2) : v.equivFun.symm (Pi.single l 1) = v l := by
      apply v.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      erw [Module.Basis.equivFun_self, Pi.single_apply]
      by_cases h : i = l
      · simp [h]
      · simp [h, Ne.symm h]
    have hw' (l : Fin 2) : w.equivFun (w l) = Pi.single l 1 := by
      funext i
      erw [Module.Basis.equivFun_self, Pi.single_apply]
      by_cases h : i = l
      · simp [h]
      · simp [h, Ne.symm h]
    have hgen : p (gradedSymmetricAlgebraSectionsEquiv F U.property
        (_root_.SymmetricAlgebra.ι R _ (v i))) =
        s (gradedSymmetricAlgebraSectionsEquiv F' U'.property
          (_root_.SymmetricAlgebra.ι T _ (w i))) := by
      rw [gradedSymmetricAlgebraSectionsEquiv_ι, gradedSymmetricAlgebraSectionsEquiv_ι, hw i]
      exact gradedSymmetricAlgebraPullbackIso_pullbackSections_degreeOne g F (v i)
    rw [← hι R, ← hι T]
    change b (q (p ((symmetricSectionsGradedHom F U.property)
      ((_root_.SymmetricAlgebra.gradedMap R v.equivFun.symm.toLinearMap)
        (_root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1)))))) = _
    have hR : (_root_.SymmetricAlgebra.gradedMap R v.equivFun.symm.toLinearMap)
        (_root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1)) =
        _root_.SymmetricAlgebra.ι R _ (v i) := by
      rw [_root_.SymmetricAlgebra.gradedMap_apply]
      exact (_root_.SymmetricAlgebra.map_apply_ι R v.equivFun.symm.toLinearMap _).trans
        (congrArg (_root_.SymmetricAlgebra.ι R _) (hv i))
    rw [hR]
    change b (q (p (gradedSymmetricAlgebraSectionsEquiv F U.property
      (_root_.SymmetricAlgebra.ι R _ (v i))))) = _
    rw [hgen, hqs]
    change (_root_.SymmetricAlgebra.gradedMap T w.equivFun.toLinearMap)
      ((gradedSymmetricAlgebraSectionsEquiv F' U'.property).symm
        (gradedSymmetricAlgebraSectionsEquiv F' U'.property (_root_.SymmetricAlgebra.ι T _ (w i)))) = _
    rw [AlgEquiv.symm_apply_apply, _root_.SymmetricAlgebra.gradedMap_apply]
    exact (_root_.SymmetricAlgebra.map_apply_ι T w.equivFun.toLinearMap _).trans
      (congrArg (_root_.SymmetricAlgebra.ι T _) (hw' i))
  have hscalar (c : R) : r (algebraMap R _ c) = algebraMap T _ (g.app U.toOpens c) := by
    have ha₀ : a (algebraMap R _ c) = algebraMap R _ c := by
      change gradedSymmetricAlgebraSectionsEquiv F U.property
        (_root_.SymmetricAlgebra.gradedMap R v.equivFun.symm.toLinearMap (algebraMap R _ c)) = _
      rw [_root_.SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
      exact (gradedSymmetricAlgebraSectionsEquiv F U.property).commutes c
    have hb₀ (z : T) : b (algebraMap T _ z) = algebraMap T _ z := by
      change (_root_.SymmetricAlgebra.gradedMap T w.equivFun.toLinearMap)
        ((gradedSymmetricAlgebraSectionsEquiv F' U'.property).symm (algebraMap T _ z)) = _
      rw [AlgEquiv.commutes, _root_.SymmetricAlgebra.gradedMap_apply]
      exact (_root_.SymmetricAlgebra.map T w.equivFun.toLinearMap).commutes z
    have hp₀ : p (algebraMap R _ c) = algebraMap T _ (g.app U.toOpens c) := by
      have h := pullbackGradedSections_algebraMap g A (V := U'.toOpens) le_rfl c
      have he : g.appLE U.toOpens U'.toOpens le_rfl = g.app U.toOpens := by
        change g.appLE U.toOpens (g ⁻¹ᵁ U.toOpens) le_rfl = _
        simp [Scheme.Hom.appLE]
      rw [he] at h
      dsimp only [p]
      rw [pullbackGradedSectionsGradedHom_apply]
      exact h
    have hq₀ (z : T) : q (algebraMap T _ z) = algebraMap T _ z := by
      dsimp only [q]
      rw [CommMon.gradedSectionsGradedHom_apply]
      exact AlgHom.commutes _ z
    change b (q (p (a (algebraMap R _ c)))) = _
    erw [ha₀, hp₀, hq₀, hb₀]
  have h := projectiveLine_polynomialChartι_comp_map (g.app U.toOpens).hom r hr hcoord hscalar j
  rw [hr'] at h
  have h' := congrArg (· ≫ d.inv ≫ A.obj.relativeProjCover.f U) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
  have hcharts : A'.obj.relativeProjCover.f U' ≫ (relativeProjIsoOfGradedIso e).hom ≫
      relativeProjMapOfAffine A g = Proj.map q hq ≫ Proj.map p hp ≫ A.obj.relativeProjCover.f U := by
    rw [← Category.assoc]
    erw [hq', Category.assoc, hp']
  erw [hcharts]
  exact h'

end DKInequality
