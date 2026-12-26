module

public import DKInequality.ThreefoldExceptionalFiber
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-! Generating the conormal line bundle from the two parameters of the blowup center. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

public section
namespace DKInequality

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false in
private theorem ofIdealTop_generatingPair {X : Scheme.{u}} [IsAffine X] (a b : Γ(X, ⊤)) :
    ∃ σ : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a, b})).sheaf.GeneratingSections,
      σ.I = ULift.{u} (Fin 2) := by
  let J := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a, b})
  let T := ULift.{u} (Fin 2)
  let r (i : T) : Γ(X, ⊤) := ![a, b] i.down
  have hr (i : T) : r i ∈ J.sections ⊤ := by
    change r i ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a, b})).sections ⊤
    rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨⊤, ?_⟩]
    · simp [Scheme.IdealSheafData.ofIdealTop_ideal]
      obtain ⟨i⟩ := i
      fin_cases i <;> exact Ideal.subset_span (by simp [r])
    · exact isAffineOpen_top X
  let s (i : T) := J.sheaf.sectionsEquivTop.symm (J.sectionMk (r i) (hr i))
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) T
  let f : F ⟶ J.sheaf := J.sheaf.freeHomEquiv.symm s
  have hf : Epi f := by
    apply f.epi_of_surjective_on_affineOpens
    intro U hU y
    let d := X.presheaf.map U.leTop.op
    have hJ : J.ideal ⟨U, hU⟩ = Ideal.span {d a, d b} := by
      change (Ideal.span {a, b}).map d.hom = Ideal.span {d a, d b}
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    let yR : Γ(X, U) := J.sheafι.app U y
    have hy := J.sheafι_app_mem U y
    change yR ∈ J.sections U at hy
    rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨U, hU⟩, hJ] at hy
    obtain ⟨c, e, hc⟩ := Ideal.mem_span_pair.mp hy
    let q (i : T) := F.presheaf.map U.leTop.op
      (F.sectionsEquivTop (SheafOfModules.freeSection i))
    have hq (i : T) : J.sheafι.app U (f.app U (q i)) = d (r i) := by
      change (f ≫ J.sheafι).app U
        (F.presheaf.map U.leTop.op (F.sectionsEquivTop (SheafOfModules.freeSection i))) = _
      have hn := (f ≫ J.sheafι).mapPresheaf.naturality_apply U.leTop.op
        (F.sectionsEquivTop (SheafOfModules.freeSection i))
      change (f ≫ J.sheafι).app U
        (F.presheaf.map U.leTop.op (F.sectionsEquivTop (SheafOfModules.freeSection i))) =
        d ((f ≫ J.sheafι).app ⊤ (F.sectionsEquivTop (SheafOfModules.freeSection i))) at hn
      rw [hn]
      change d (J.sheafι.app ⊤ (f.app ⊤
        (F.sectionsEquivTop (SheafOfModules.freeSection i)))) = _
      have h := Scheme.Modules.sectionsEquivTop_sectionsMap F f (SheafOfModules.freeSection i)
      change J.sheaf.sectionsEquivTop
        (SheafOfModules.sectionsMap (J.sheaf.freeHomEquiv.symm s)
          (SheafOfModules.freeSection i)) = _ at h
      rw [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection] at h
      rw [← h]
      change d (J.sheafι.app ⊤ (J.sheaf.sectionsEquivTop
        (J.sheaf.sectionsEquivTop.symm (J.sectionMk (r i) (hr i))))) = _
      rw [Equiv.apply_symm_apply, J.sheafι_app_sectionMk]
    refine ⟨c • q ⟨0⟩ + e • q ⟨1⟩, J.sheafι_app_injective U ?_⟩
    let φ := (f ≫ J.sheafι).val.app (Opposite.op U)
    change φ.hom (c • q ⟨0⟩ + e • q ⟨1⟩) = yR
    rw [φ.hom.map_add, φ.hom.map_smul, φ.hom.map_smul]
    change c • J.sheafι.app U (f.app U (q ⟨0⟩)) +
      e • J.sheafι.app U (f.app U (q ⟨1⟩)) = _
    rw [hq, hq]
    exact hc
  exact ⟨⟨T, s, hf⟩, rfl⟩

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p)

set_option backward.isDefEq.respectTransparency false in
/-- Two parameters of the surface at the center give a generating pair for
the actual exceptional conormal line bundle. -/
theorem threefoldExceptionalConormal_generatingPair [SmoothOfRelativeDimension 2 p] :
    ∃ σ : (threefoldExceptionalConormal o).obj.GeneratingSections,
      σ.I = ULift.{u} (Fin 2) := by
  let x := threefoldCenterPoint o
  let R := S.presheaf.stalk x
  let j := S.fromSpecStalk x
  let J := threefoldPointIdeal o
  let q := threefoldBaseBlowupMap o
  let i := threefoldExceptionalι o
  let f := (threefoldExceptionalFiberIso o).hom
  let g := f ≫ pullback.snd _ _ ≫ Spec.map (Scheme.stalkClosedPointTo o.left)
  have hg : g ≫ j = i ≫ q := by
    change (f ≫ pullback.snd _ _ ≫ Spec.map (Scheme.stalkClosedPointTo o.left)) ≫ j = _
    simp only [Category.assoc]
    rw [show Spec.map (Scheme.stalkClosedPointTo o.left) ≫ j = o.left from
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk o.left]
    rw [← pullback.condition, ← Category.assoc, threefoldExceptionalFiberIso_hom_fst]
  obtain ⟨a, b, hab, _⟩ := threefoldCenterPoint_exists_regularPair o
  let c := (Scheme.ΓSpecIso R).inv
  have hJ : J.comap j = Scheme.IdealSheafData.ofIdealTop (Ideal.span {c a, c b}) := by
    change (threefoldPointIdeal o).comap j = _
    rw [Blowup.comap_fromSpecStalk, threefoldCenterPoint_stalkIdeal, ← hab,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hG : ∃ σ : (J.comap j).sheaf.GeneratingSections, σ.I = ULift.{u} (Fin 2) :=
    hJ ▸ ofIdealTop_generatingPair (c a) (c b)
  obtain ⟨σ, hσ⟩ := hG
  have : Flat j := Blowup.flat_fromSpecStalk x
  let F : SheafOfModules (Spec R).ringCatSheaf ⥤
      SheafOfModules (threefoldExceptional o).ringCatSheaf := Scheme.Modules.pullback g
  have : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  let F' : SheafOfModules (threefoldBlownUpBase o).ringCatSheaf ⥤
      SheafOfModules (threefoldExceptional o).ringCatSheaf := Scheme.Modules.pullback i
  have : PreservesColimitsOfSize.{u, u} F' :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).leftAdjoint_preservesColimits
  have : Epi (J.pullbackSheafHom q) := Scheme.IdealSheafData.epi_pullbackSheafHom J q
  let t := F'.map (J.pullbackSheafHom q)
  have : Epi t := Functor.map_epi _ _
  let e : F.obj (J.comap j).sheaf ≅
      (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback q).obj J.sheaf) :=
    F.mapIso (asIso (J.pullbackSheafHom j)).symm ≪≫
    (Scheme.Modules.pullbackComp g j).app J.sheaf ≪≫
    (Scheme.Modules.pullbackCongr hg).app J.sheaf ≪≫
    ((Scheme.Modules.pullbackComp i q).app J.sheaf).symm
  have hL : (threefoldExceptionalConormal o).obj =
      (Scheme.Modules.pullback i).obj (J.comap q).sheaf := by
    exact threefoldExceptionalConormal_obj o
  rw [hL]
  let σ' := σ.map F (Scheme.Modules.pullbackObjUnitIso g).symm
  exact ⟨(SheafOfModules.GeneratingSections.equivOfIso e σ').ofEpi t, hσ⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pair_nonvanishing {X : Scheme.{u}} (L : InvertibleSheaf X)
    (σ : L.obj.GeneratingSections) (hσ : σ.I = ULift.{u} (Fin 2)) :
    ∃ a b : Γ(L.obj, ⊤), (let _ := L.property;
      L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) := by
  let _ := L.property
  let e : ULift.{u} (Fin 2) ≃ σ.I := Equiv.cast hσ.symm
  let v (i : ULift.{u} (Fin 2)) := L.obj.sectionsEquivTop (σ.s (e i))
  refine ⟨v ⟨0⟩, v ⟨1⟩, top_unique fun x _ => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_skyscraperResidueFieldHom_ne_zero (M := L.obj) x
  by_contra hx
  have hzero (i : σ.I) : φ.app ⊤ (L.obj.sectionsEquivTop (σ.s i)) = 0 := by
    obtain ⟨⟨j⟩, rfl⟩ := e.surjective i
    by_contra hz
    have hv := mem_nonvanishingLocus_of_app_ne_zero
      (TopologicalSpace.Opens.mem_top x) φ (v ⟨j⟩) hz
    fin_cases j
    · exact hx (TopologicalSpace.Opens.mem_sup.mpr (Or.inl hv))
    · exact hx (TopologicalSpace.Opens.mem_sup.mpr (Or.inr hv))
  apply hφ
  have : Epi σ.π := σ.epi
  apply (cancel_epi σ.π).mp
  apply (Scheme.skyscraperResidueField x).freeHomEquiv.injective
  funext i
  rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_comp_apply,
    Equiv.apply_symm_apply]
  apply (Scheme.skyscraperResidueField x).sectionsEquivTop.injective
  rw [Scheme.Modules.sectionsEquivTop_sectionsMap, Scheme.Modules.sectionsEquivTop_sectionsMap,
    hzero, Scheme.Modules.Hom.zero_app]
  rfl

/-- The actual exceptional twist admits two sections with no common zero for
every positive parameter. -/
theorem threefoldExceptionalTwist_sections [SmoothOfRelativeDimension 2 p]
    {m : ℕ} (hm : 0 < m) :
    ∃ a b : Γ((threefoldExceptionalTwist o m).obj, ⊤),
      (let L := threefoldExceptionalTwist o m; let _ := L.property;
        L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨σ, hσ⟩ := threefoldExceptionalConormal_generatingPair o
  obtain ⟨a, b, hab⟩ := pair_nonvanishing _ σ hσ
  obtain ⟨c, hc⟩ := exists_tensorPow_succ_section a n
  obtain ⟨d, hd⟩ := exists_tensorPow_succ_section b n
  rw [threefoldExceptionalTwist_def]
  refine ⟨c, d, ?_⟩
  dsimp only at hc hd hab ⊢
  rw [hc, hd, hab]

/-- In particular, the sections exist for the paper's choice `m = 1`. -/
theorem threefoldExceptionalTwist_one_sections [SmoothOfRelativeDimension 2 p] :
    ∃ a b : Γ((threefoldExceptionalTwist o 1).obj, ⊤),
      (let L := threefoldExceptionalTwist o 1; let _ := L.property;
        L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :=
  threefoldExceptionalTwist_sections o Nat.one_pos

end
end DKInequality
