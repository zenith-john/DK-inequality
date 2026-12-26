module

public import DKInequality.SectionZeroLocus
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-! Formation of a section zero scheme commutes with base change. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality

universe u
variable {X Y : Scheme.{u}}

theorem imageIdealSheaf_comp_epi {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : M ⟶ N) [Epi e] (φ : N ⟶ 𝟙_ X.Modules) :
    (e ≫ φ).imageIdealSheaf = φ.imageIdealSheaf := by
  ext U r
  simp only [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨e.app U z, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := e.app_surjective_of_epi_of_isAffineOpen U U.property z
    refine ⟨w, ?_⟩
    change φ.app U (e.app U w) = r
    exact (congrArg (φ.app U) hw).trans hz

theorem imageIdealSheaf_sheafι (I : X.IdealSheafData) :
    I.sheafι.imageIdealSheaf = I := by
  ext U r
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal,
    ← Scheme.IdealSheafData.sections_eq_ideal]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ I.sheafι_app_mem U t,
    fun hr ↦ ⟨I.sectionMk _ hr, I.sheafι_app_sectionMk _ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem imageIdealSheaf_comap (f : X ⟶ Y)
    {M : Y.Modules} [M.IsQuasicoherent] (φ : M ⟶ 𝟙_ Y.Modules) :
    φ.imageIdealSheaf.comap f =
      Scheme.Modules.Hom.imageIdealSheaf
        ((Scheme.Modules.pullback f).map φ ≫ (Scheme.Modules.pullbackObjUnitIso f).hom) := by
  let I := φ.imageIdealSheaf
  have : Epi φ.toImageIdealSheaf := by
    apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    intro U hU y
    have hy := I.sheafι_app_mem U y
    rw [Scheme.IdealSheafData.sections_eq_ideal I ⟨U, hU⟩,
      Scheme.Modules.Hom.imageIdealSheaf_ideal] at hy
    obtain ⟨z, hz⟩ := (Scheme.Modules.Hom.mem_imageIdeal φ).mp hy
    exact ⟨z, I.sheafι_app_injective _ ((φ.toImageIdealSheaf_app_sheafι U z).trans hz)⟩
  let e := (Scheme.Modules.pullback f).map φ.toImageIdealSheaf ≫ I.pullbackSheafHom f
  have : Epi e := inferInstanceAs (Epi (_ ≫ _))
  have h : e ≫ (I.comap f).sheafι =
      (Scheme.Modules.pullback f).map φ ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
    dsimp only [e]
    rw [Category.assoc, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
    erw [← Functor.map_comp_assoc, Scheme.Modules.Hom.toImageIdealSheaf_ι]
  rw [← h, imageIdealSheaf_comp_epi, imageIdealSheaf_sheafι]

set_option backward.isDefEq.respectTransparency false in
theorem sectionZeroIdeal_comap (f : X ⟶ Y) (L : InvertibleSheaf Y) (s : LineSection L) :
    (sectionZeroIdeal L s).comap f =
      sectionZeroIdeal ((InvertibleSheaf.pullback f).obj L) (pullbackLineSection f s) := by
  let P := Scheme.Modules.pullback f
  let K := (InvertibleSheaf.pullback f).obj L
  let eL : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ Y.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let eK : (InvertibleSheaf.dual K).obj ≅ (ihom K.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj K)
  have : ExactPairing ((ihom L.obj).obj (𝟙_ Y.Modules)) L.obj := exactPairingOfIsIsoDualTensorIhom
  have hD : ((ihom L.obj).obj (𝟙_ Y.Modules)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso eL inferInstance
  have : IsIso (pullbackIhomComparison L.obj f) :=
    isIso_pullbackIhomComparison_of_exactPairing L.obj f ((ihom L.obj).obj (𝟙_ Y.Modules))
  have : IsIso ((pullbackIhomComparison L.obj f).app (𝟙_ Y.Modules)) := inferInstance
  have : IsIso (P.map eL.hom) := inferInstance
  have : IsIso ((ihom K.obj).map (Scheme.Modules.pullbackObjUnitIso f).hom) := inferInstance
  let e : P.obj (InvertibleSheaf.dual L).obj ⟶ (InvertibleSheaf.dual K).obj :=
    P.map eL.hom ≫ (pullbackIhomComparison L.obj f).app (𝟙_ Y.Modules) ≫
      (ihom K.obj).map (Scheme.Modules.pullbackObjUnitIso f).hom ≫ eK.inv
  have : IsIso e := inferInstanceAs (IsIso (_ ≫ _))
  change ((eL.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s).imageIdealSheaf).comap f =
    (eK.hom ≫ (Scheme.Modules.dualHomUnitEquiv K.obj).symm (pullbackLineSection f s)).imageIdealSheaf
  rw [imageIdealSheaf_comap]
  have h : P.map (eL.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s) ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom =
      e ≫ eK.hom ≫ (Scheme.Modules.dualHomUnitEquiv K.obj).symm
        (pullbackLineSection f s) := by
    simp only [e, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [Scheme.Modules.dualHomUnitEquiv_symm_apply, Scheme.Modules.dualHomUnitEquiv_symm_apply]
    exact f.pullback_map_evaluation_comp_pullbackObjUnitIso_hom L.obj s
  rw [h, imageIdealSheaf_comp_epi]

theorem sectionZeroIdeal_eq_bot_iff (L : InvertibleSheaf X) (s : LineSection L) :
    sectionZeroIdeal L s = ⊥ ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sectionZeroIdeal_zero L⟩
  let e : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let φ := e.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  have hz : φ = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    ext t
    have hm := φ.app_mem_imageIdealSheaf_sections U t
    change φ.imageIdealSheaf = ⊥ at h
    rw [h, Scheme.IdealSheafData.sections_bot] at hm
    have hh : (φ.app U t : Γ(X, U)) = 0 :=
      (Ideal.mem_bot (R := Γ(X, U))).mp hm
    exact hh
  have hz' : (Scheme.Modules.dualHomUnitEquiv L.obj).symm s = 0 := by
    apply (cancel_epi e.hom).mp
    simpa only [comp_zero] using hz
  calc
    s = (Scheme.Modules.dualHomUnitEquiv L.obj) ((Scheme.Modules.dualHomUnitEquiv L.obj).symm s) :=
      (Equiv.apply_symm_apply _ _).symm
    _ = 0 := by rw [hz', Scheme.Modules.dualHomUnitEquiv_zero]

set_option backward.isDefEq.respectTransparency false in
theorem sectionZeroIdeal_comap_eq_bot_iff (f : X ⟶ Y)
    {L : InvertibleSheaf Y} (s : LineSection L) :
    (sectionZeroIdeal L s).comap f = ⊥ ↔ (Scheme.Modules.pullback f).map s = 0 := by
  rw [sectionZeroIdeal_comap, sectionZeroIdeal_eq_bot_iff, pullbackLineSection]
  constructor
  · intro h
    rw [← cancel_epi (Scheme.Modules.pullbackObjUnitIso f).inv, comp_zero]
    exact h
  · intro h
    rw [h, comp_zero]

theorem pullback_map_comp_eq_zero_of_map_eq_zero {Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {M N : Z.Modules} {s : M ⟶ N}
    (hs : (Scheme.Modules.pullback (f ≫ g)).map s = 0) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map s) = 0 := by
  let e := (Scheme.Modules.pullbackComp f g).symm
  apply (cancel_epi (e.hom.app M)).mp
  have h := e.hom.naturality s
  change (Scheme.Modules.pullback (f ≫ g)).map s ≫ e.hom.app N =
    e.hom.app M ≫ (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map s) at h
  rw [hs, zero_comp] at h
  simpa only [comp_zero] using h.symm

set_option backward.isDefEq.respectTransparency false in
theorem pullback_map_tensorLineSection_eq_zero_left (f : X ⟶ Y)
    {L K : InvertibleSheaf Y} {s : LineSection L} (t : LineSection K)
    (hs : (Scheme.Modules.pullback f).map s = 0) :
    (Scheme.Modules.pullback f).map (tensorLineSection s t) = 0 := by
  let P := Scheme.Modules.pullback f
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : IsIso (Functor.OplaxMonoidal.δ P L.obj K.obj) :=
    Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent f L.obj K.obj
  have h : P.map (s ⊗ₘ t) = 0 := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ P L.obj K.obj)).mp
    rw [← Functor.OplaxMonoidal.δ_natural, hs, MonoidalPreadditive.zero_tensor,
      comp_zero, zero_comp]
  simp only [tensorLineSection, Functor.map_comp]
  change P.map ((λ_ (𝟙_ Y.Modules)).inv) ≫
    P.map (s ⊗ₘ t) ≫ P.map (InvertibleSheaf.tensorProductObjIso L K).inv = 0
  simp [h]

end DKInequality
