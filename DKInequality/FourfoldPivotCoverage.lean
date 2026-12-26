module

public import DKInequality.FourfoldImagePivotAt
public import DKInequality.SectionZeroLocusBaseChange
import DKInequality.FourfoldImageDualFrame
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! Unit pivot entries force the matching projective coordinate to be nonzero. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {X Y : Scheme}

/-- The open where a global line section generates its line bundle. -/
@[expose] def lineSectionOpen {L : InvertibleSheaf X} (s : LineSection L) : X.Opens :=
  L.obj.nonvanishingLocus (s.app ⊤ (1 : Γ(X, ⊤)))

set_option backward.isDefEq.respectTransparency false in
theorem lineSectionOpen_restrict {L : InvertibleSheaf X} (s : LineSection L) (U : X.Opens) :
    L.obj.nonvanishingLocus (s.app U (1 : Γ(X, U))) = U ⊓ lineSectionOpen s := by
  rw [← LineSection.restrict_app_one, Scheme.Modules.nonvanishingLocus_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem lineSectionOpen_eq_support_compl {L : InvertibleSheaf X} (s : LineSection L) :
    lineSectionOpen s = (sectionZeroIdeal L s).support.compl := by
  let _ : SheafOfModules.isInvertible X L.obj := L.property
  ext x
  obtain ⟨W, e, hxW⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨U, hU, hxU, hUW'⟩ := exists_isAffineOpen_mem_and_subset hxW
  have hUW : U ≤ W := hUW'
  let V : X.affineOpens := ⟨U, hU⟩
  let v := L.obj.presheaf.map (homOfLE hUW).op (Scheme.Modules.trivializationGenerator L.obj e)
  have hv : L.obj.nonvanishingLocus v = U := by
    dsimp only [v]
    rw [Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_trivializationGenerator,
      inf_eq_left.mpr hUW]
  have hw (T : _) (i : T ⟶ U) :
      Function.Bijective fun r : Γ(X, T) ↦ r • L.obj.presheaf.map i.op v := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff v (𝟙 U)).mp hv.ge T i
  obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hv.ge
    (s.app U (1 : Γ(X, U)))
  let frame := normalizedDualFrameOfGenerator L V v hw
  have hc : sectionCoefficient L s V frame = r :=
    sectionCoefficient_eq_of_app_one L s V frame v r
      (normalizedDualFrameOfGenerator_pairing L V v hw) hr.symm
  have hD := lineSectionOpen_restrict s U
  rw [← hr, Scheme.Modules.nonvanishingLocus_smul, hv,
    inf_eq_left.mpr (X.basicOpen_le r)] at hD
  change (x ∈ lineSectionOpen s) ↔ x ∉ (sectionZeroIdeal L s).support
  rw [(sectionZeroIdeal L s).mem_support_iff_of_mem (U := V) hxU,
    sectionZeroIdeal_ideal_eq_span_coefficient L s V frame, hc,
    Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not, hD]
  exact ⟨fun h ↦ ⟨hxU, h⟩, fun h ↦ h.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem lineSectionOpen_pullback (f : X ⟶ Y) {L : InvertibleSheaf Y} (s : LineSection L) :
    lineSectionOpen (pullbackLineSection f s) = f ⁻¹ᵁ lineSectionOpen s := by
  have h := nonvanishingLocus_pullbackGlobal f L (s.app ⊤ (1 : Γ(Y, ⊤)))
  change ((InvertibleSheaf.pullback f).obj L).obj.nonvanishingLocus
    (pullbackGlobal f (s.app ⊤ (1 : Γ(Y, ⊤)))) = _ at h
  unfold lineSectionOpen
  erw [pullbackLineSection_app_one_of_le f s ⊤ ⊤ (by simp)]
  rw [pullbackGlobal_eq_pullbackSectionsLE] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem lineSectionOpen_tensor {L K : InvertibleSheaf X} (s : LineSection L) (t : LineSection K) :
    lineSectionOpen (tensorLineSection s t) = lineSectionOpen s ⊓ lineSectionOpen t := by
  let e := InvertibleSheaf.tensorProductObjIso L K
  have h := tensorLineSection_app_one s t (⊤ : X.Opens)
  have he := congrArg (e.inv.app ⊤) h
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at he
  unfold lineSectionOpen
  erw [he]
  exact nonvanishingLocus_tensorSectionOn (L := L) (M := K) _ _

set_option backward.isDefEq.respectTransparency false in
theorem le_lineSectionOpen_of_unit_coefficient {L : InvertibleSheaf X}
    (s : LineSection L) (V : X.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val) (r : Γ(X, V)ˣ)
    (hs : s.app V (1 : Γ(X, V)) = (r : Γ(X, V)) • v) :
    V.val ≤ lineSectionOpen s := by
  have h := Scheme.Modules.nonvanishingLocus_map V.val.leTop
    (s.app ⊤ (1 : Γ(X, ⊤)))
  rw [LineSection.restrict_app_one, hs, Scheme.Modules.nonvanishingLocus_smul, hv] at h
  have hbasic : X.basicOpen (r : Γ(X, V)) = V.val := X.basicOpen_of_isUnit r.isUnit
  rw [hbasic, inf_idem] at h
  exact h.le.trans inf_le_right

set_option backward.isDefEq.respectTransparency false in
theorem lineSectionOpen_projectiveCoordinate (k : Type) [Field k] (m : ℕ) (j : Fin (m + 1)) :
    lineSectionOpen (projectiveCoordinate k m j) = (projectiveChartAt k m j).val := by
  let F := Fin (m + 1) → k
  let b := SymmetricAlgebra.ι k F
  have hb := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k F
  have hc := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k F id (by simp)
  let z := projectiveHomogeneousCoordinate k m j
  have h := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf b hb hc 1 z
  unfold lineSectionOpen
  erw [← Scheme.Modules.unitHomEquivTop_apply, projectiveCoordinate, Equiv.apply_symm_apply]
  exact h

variable {k : Type} [Field k] (a : X ⟶ Spec (.of k)) {L : InvertibleSheaf X}

set_option backward.isDefEq.respectTransparency false in
theorem lineSectionOpen_incidenceMonomial (m : ℕ) (s : LineSection L) (i : Fin (m + 1)) :
    lineSectionOpen (incidenceMonomial a m s i) =
      incidenceBaseProjection a m ⁻¹ᵁ lineSectionOpen s ⊓
        incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m i).val := by
  erw [incidenceMonomial, lineSectionOpen_tensor, lineSectionOpen_pullback,
    lineSectionOpen_pullback, lineSectionOpen_projectiveCoordinate]

set_option backward.isDefEq.respectTransparency false in
theorem preimage_lineSectionOpen_eq_of_sub_le {K : InvertibleSheaf Y}
    (I : Y.IdealSheafData) (s t : LineSection K) (h : sectionZeroIdeal K (s - t) ≤ I) :
    I.subschemeι ⁻¹ᵁ lineSectionOpen s = I.subschemeι ⁻¹ᵁ lineSectionOpen t := by
  have hI : I.comap I.subschemeι = ⊥ :=
    (congrArg (fun J ↦ J.comap I.subschemeι) I.ker_subschemeι).symm.trans
      I.subschemeι.comap_ker_self
  have hz : (sectionZeroIdeal K (s - t)).comap I.subschemeι = ⊥ :=
    le_bot_iff.mp ((Scheme.IdealSheafData.comap_mono I.subschemeι h).trans hI.le)
  have hzero := (sectionZeroIdeal_comap_eq_bot_iff I.subschemeι (s - t)).mp hz
  rw [Functor.map_sub, sub_eq_zero] at hzero
  rw [← lineSectionOpen_pullback, ← lineSectionOpen_pullback]
  exact congrArg lineSectionOpen (congrArg ((Scheme.Modules.pullbackObjUnitIso I.subschemeι).inv ≫ ·) hzero)

theorem iSup_projectiveChartAt (k : Type) [Field k] (m : ℕ) :
    (⨆ i : Fin (m + 1), (projectiveChartAt k m i).val) = ⊤ := by
  let b := Pi.basisFun k (Fin (m + 1))
  exact TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k _ b b.span_eq

theorem preimage_projectiveChartAt_of_incidenceRelation (m : ℕ)
    (I : (projectiveSpaceProduct a m).IdealSheafData) (c d : Fin (m + 1))
    (s t : LineSection L)
    (h : sectionZeroIdeal (incidenceLineBundle a L m)
      (incidenceMonomial a m s d - incidenceMonomial a m t c) ≤ I)
    (x : I.subscheme)
    (hs : incidenceBaseProjection a m (I.subschemeι x) ∈ lineSectionOpen s)
    (hd : incidenceProjectiveProjection a m (I.subschemeι x) ∈ (projectiveChartAt k m d).val) :
    incidenceProjectiveProjection a m (I.subschemeι x) ∈ (projectiveChartAt k m c).val := by
  have h' := preimage_lineSectionOpen_eq_of_sub_le I _ _ h
  rw [lineSectionOpen_incidenceMonomial, lineSectionOpen_incidenceMonomial] at h'
  have hx : x ∈ I.subschemeι ⁻¹ᵁ (incidenceBaseProjection a m ⁻¹ᵁ lineSectionOpen s ⊓
      incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m d).val) := ⟨hs, hd⟩
  rw [h'] at hx
  exact hx.2

/-- Every row-incidence point above the nonvanishing locus of an entry lies in
the projective chart corresponding to that entry's column. -/
theorem rowIncidence_unitPivot_projective
    (f : SectionMatrix L) (i : Fin 2) (c : Fin 3) (x : rowIncidence a f)
    (hx : rowIncidenceToBase a f x ∈ lineSectionOpen (f i c)) :
    incidenceProjectiveProjection a 2 ((rowIncidenceIdeal a f).subschemeι x) ∈
      (projectiveChartAt k 2 c).val := by
  let y := incidenceProjectiveProjection a 2 ((rowIncidenceIdeal a f).subschemeι x)
  have hy : y ∈ ⨆ j : Fin 3, (projectiveChartAt k 2 j).val := by
    rw [iSup_projectiveChartAt]
    trivial
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact preimage_projectiveChartAt_of_incidenceRelation a 2 (rowIncidenceIdeal a f) c d
    (f i c) (f i d) (le_iSup_of_le i (le_iSup_of_le c (le_iSup_of_le d le_rfl))) x hx hd

/-- Every image-incidence point above the nonvanishing locus of an entry lies
in the projective chart corresponding to that entry's row. -/
theorem imageIncidence_unitPivot_projective
    (f : SectionMatrix L) (c : Fin 2) (j : Fin 3) (x : imageIncidence a f)
    (hx : imageIncidenceToBase a f x ∈ lineSectionOpen (f c j)) :
    incidenceProjectiveProjection a 1 ((imageIncidenceIdeal a f).subschemeι x) ∈
      (projectiveChartAt k 1 c).val := by
  let I := imageIncidenceIdeal a f
  let y := incidenceProjectiveProjection a 1 (I.subschemeι x)
  have hy : y ∈ ⨆ d : Fin 2, (projectiveChartAt k 1 d).val := by
    rw [iSup_projectiveChartAt]
    trivial
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  have h := preimage_lineSectionOpen_eq_of_sub_le I (incidenceMonomial a 1 (f 1 j) 0)
    (incidenceMonomial a 1 (f 0 j) 1) (le_iSup (fun l ↦
      sectionZeroIdeal (incidenceLineBundle a L 1)
        (incidenceMonomial a 1 (f 1 l) 0 - incidenceMonomial a 1 (f 0 l) 1)) j)
  rw [lineSectionOpen_incidenceMonomial, lineSectionOpen_incidenceMonomial] at h
  fin_cases c <;> fin_cases d
  · exact hd
  · have hx' : x ∈ I.subschemeι ⁻¹ᵁ
        (incidenceBaseProjection a 1 ⁻¹ᵁ lineSectionOpen (f 0 j) ⊓
          incidenceProjectiveProjection a 1 ⁻¹ᵁ (projectiveChartAt k 1 1).val) := ⟨hx, hd⟩
    rw [← h] at hx'
    exact hx'.2
  · have hx' : x ∈ I.subschemeι ⁻¹ᵁ
        (incidenceBaseProjection a 1 ⁻¹ᵁ lineSectionOpen (f 1 j) ⊓
          incidenceProjectiveProjection a 1 ⁻¹ᵁ (projectiveChartAt k 1 0).val) := ⟨hx, hd⟩
    rw [h] at hx'
    exact hx'.2
  · exact hd

/-- On the row incidence scheme the entire preimage of a unit-pivot base
open is the affine chart cut out by that pivot's projective coordinate. -/
theorem rowIncidence_unitPivot_preimage_eq
    (f : SectionMatrix L) (i : Fin 2) (c : Fin 3) (V : X.affineOpens)
    (hV : V.val ≤ lineSectionOpen (f i c)) :
    rowIncidenceToBase a f ⁻¹ᵁ V.val =
      (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c a V).val := by
  ext x
  unfold rowIncidenceToBase
  change _ ↔ x ∈ (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 2 c a V).val
  rw [incidenceAmbientChartAt_eq]
  exact ⟨fun hx ↦ ⟨hx, rowIncidence_unitPivot_projective a f i c x (hV hx)⟩, fun hx ↦ hx.1⟩

/-- On the image incidence scheme the entire preimage of a unit-pivot base
open is the affine chart cut out by that pivot's projective coordinate. -/
theorem imageIncidence_unitPivot_preimage_eq
    (f : SectionMatrix L) (c : Fin 2) (j : Fin 3) (V : X.affineOpens)
    (hV : V.val ≤ lineSectionOpen (f c j)) :
    imageIncidenceToBase a f ⁻¹ᵁ V.val =
      (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 1 c a V).val := by
  ext x
  unfold imageIncidenceToBase
  rw [incidenceAmbientChartAt_eq]
  exact ⟨fun hx ↦ ⟨hx, imageIncidence_unitPivot_projective a f c j x (hV hx)⟩, fun hx ↦ hx.1⟩

end DKInequality.ProjectiveFourfold
