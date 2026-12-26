module

public import DKInequality.FourfoldVertexChart
public import DKInequality.FourfoldChartBlowup
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Flat base change of the actual first image chart and its blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}

abbrev firstImageIncidenceOpen (f : SectionMatrix L) (V : A.affineOpens) :=
  (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val

/-- The first image chart's map into the local polynomial model, on rings. -/
def localImageCoefficientMap (V : A.affineOpens) (r : Fin 2 → Fin 3 → Γ(A, V)) :
    DKInequality.LocalFourfold.ImageChartRing k →+* ImageChartQuotient r :=
  (imageChartCoefficientMap (incidenceBaseAlgebraMap k a V) r).comp
    (universalImageChartEquivLocal k).symm.toRingHom

theorem localImageCoefficientMap_center (V : A.affineOpens) (r : Fin 2 → Fin 3 → Γ(A, V)) :
    (DKInequality.LocalFourfold.centerIdealS k).map (localImageCoefficientMap k a V r) =
      centerImageChartIdeal r := by
  rw [← universalCenterImageChartIdeal_map_local k, Ideal.map_map]
  have h : (localImageCoefficientMap k a V r).comp (universalImageChartEquivLocal k).toRingHom =
      imageChartCoefficientMap (incidenceBaseAlgebraMap k a V) r := by
    apply RingHom.ext
    intro p
    change imageChartCoefficientMap (incidenceBaseAlgebraMap k a V) r
      ((universalImageChartEquivLocal k).symm (universalImageChartEquivLocal k p)) = _
    rw [RingEquiv.symm_apply_apply]
  rw [h, universalCenterImageChartIdeal_map]

/-- The morphism from the actual first image chart to the local polynomial chart. -/
def firstImageToLocalModel (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    (firstImageIncidenceOpen k a f V).toScheme ⟶ Spec (.of (DKInequality.LocalFourfold.ImageChartRing k)) :=
  (firstImageChartIsoOverBase k a f V v hv r hr).val.hom ≫
    Spec.map (CommRingCat.ofHom (localImageCoefficientMap k a V r))

set_option backward.isDefEq.respectTransparency false in
theorem firstImageToLocalModel_center (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    (DKInequality.LocalFourfold.centerSheafS k).comap (firstImageToLocalModel k a f V v hv r hr) =
      (centerIdeal a f).comap (firstImageIncidenceOpen k a f V).ι := by
  let e := (firstImageChartIsoOverBase k a f V v hv r hr).val
  let q := Spec.map (CommRingCat.ofHom (localImageCoefficientMap k a V r))
  have hq : (DKInequality.LocalFourfold.centerSheafS k).comap q =
      (centerIdeal a f).comap (e.inv ≫ (firstImageIncidenceOpen k a f V).ι) := by
    rw [DKInequality.LocalFourfold.centerSheafS,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
      CommRingCat.hom_ofHom, localImageCoefficientMap_center, firstImageCenterIdeal_on_chart]
    rw [centerImageChartIdeal, Ideal.map_map]
  change (DKInequality.LocalFourfold.centerSheafS k).comap (e.hom ≫ q) = _
  rw [Scheme.IdealSheafData.comap_comp, hq, ← Scheme.IdealSheafData.comap_comp,
    Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem flat_firstImageToLocalModel (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    [Flat (Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))] :
    Flat (firstImageToLocalModel k a f V v hv r hr) := by
  have h : Flat (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap
      (incidenceBaseAlgebraMap k a V) r))) :=
    MorphismProperty.of_isPullback (imageChart_isPullback (incidenceBaseAlgebraMap k a V) r)
      (inferInstance : Flat (Spec.map (CommRingCat.ofHom
        (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r))))
  unfold firstImageToLocalModel localImageCoefficientMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  change Flat (_ ≫ Spec.map (CommRingCat.ofHom (imageChartCoefficientMap
    (incidenceBaseAlgebraMap k a V) r)) ≫
      Spec.map (universalImageChartEquivLocal k).toCommRingCatIso.inv)
  infer_instance

private def blowupComparisonOfComapEq {B T : Scheme} (J : B.IdealSheafData) (g : T ⟶ B)
    (I : T.IdealSheafData) (h : J.comap g = I) [Flat g] :
    { m : I.blowup ⟶ J.blowup // IsPullback I.blowupToBase m g J.blowupToBase } := by
  subst I
  exact ⟨J.blowupMap g, J.isPullback_blowupMap_of_flat g⟩

/-- Under flatness of the matrix classifying map, the blowup of the actual
center on the first image chart is the pullback of the local model blowup. -/
def firstImageCenterBlowupComparison (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    [Flat (Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))] :
    let g := firstImageToLocalModel k a f V v hv r hr
    let I := (centerIdeal a f).comap (firstImageIncidenceOpen k a f V).ι
    let J := DKInequality.LocalFourfold.centerSheafS k
    { m : I.blowup ⟶ J.blowup // IsPullback I.blowupToBase m g J.blowupToBase } := by
  letI := flat_firstImageToLocalModel k a f V v hv r hr
  exact blowupComparisonOfComapEq _ _ _ (firstImageToLocalModel_center k a f V v hv r hr)

abbrev firstImageBlowupOpen (f : SectionMatrix L) (V : A.affineOpens) :=
  (centerIdeal a f).blowupToBase ⁻¹ᵁ firstImageIncidenceOpen k a f V

/-- The open of the actual global blowup over the first incidence chart is
the blowup of the restricted center. -/
def firstImageBlowupRestrictIso (f : SectionMatrix L) (V : A.affineOpens) :
    (firstImageBlowupOpen k a f V).toScheme ≅
      ((centerIdeal a f).comap (firstImageIncidenceOpen k a f V).ι).blowup := by
  have h : (firstImageBlowupOpen k a f V).ι.opensRange =
      ((centerIdeal a f).blowupMap (firstImageIncidenceOpen k a f V).ι).opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.IdealSheafData.opensRange_blowupMap, Scheme.Opens.opensRange_ι]
  exact IsOpenImmersion.isoOfRangeEq (firstImageBlowupOpen k a f V).ι
    ((centerIdeal a f).blowupMap (firstImageIncidenceOpen k a f V).ι) (congrArg SetLike.coe h)

theorem firstImageBlowupRestrictIso_over_incidence (f : SectionMatrix L) (V : A.affineOpens) :
    (firstImageBlowupRestrictIso k a f V).hom ≫
        ((centerIdeal a f).comap (firstImageIncidenceOpen k a f V).ι).blowupToBase ≫
          (firstImageIncidenceOpen k a f V).ι =
      (firstImageBlowupOpen k a f V).ι ≫ (centerIdeal a f).blowupToBase := by
  rw [← Scheme.IdealSheafData.blowupMap_blowupToBase, ← Category.assoc]
  unfold firstImageBlowupRestrictIso
  erw [IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- The corresponding open of the paper's actual global blowup is the
Cartesian base change of the local model blowup. -/
def firstImageBlowupOpenUniversalIso (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    [Flat (Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))] :
    (firstImageBlowupOpen k a f V).toScheme ≅
      pullback (firstImageToLocalModel k a f V v hv r hr)
        (DKInequality.LocalFourfold.centerSheafS k).blowupToBase :=
  firstImageBlowupRestrictIso k a f V ≪≫
    (firstImageCenterBlowupComparison k a f V v hv r hr).property.isoPullback

theorem firstImageBlowupOpenUniversalIso_over_incidence (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    [Flat (Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))] :
    (firstImageBlowupOpenUniversalIso k a f V v hv r hr).hom ≫ pullback.fst _ _ ≫
        (firstImageIncidenceOpen k a f V).ι =
      (firstImageBlowupOpen k a f V).ι ≫ (centerIdeal a f).blowupToBase := by
  unfold firstImageBlowupOpenUniversalIso
  simp only [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst_assoc]
  exact firstImageBlowupRestrictIso_over_incidence k a f V

/-- Étaleness of the matrix classifying map gives an étale map from the
actual blowup chart to the local model blowup. -/
theorem etale_firstImageBlowupOpen_toLocalModel (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    [Etale (Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))] :
    Etale ((firstImageBlowupOpenUniversalIso k a f V v hv r hr).hom ≫ pullback.snd _ _) := by
  have h : Etale (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap
      (incidenceBaseAlgebraMap k a V) r))) :=
    MorphismProperty.of_isPullback (imageChart_isPullback (incidenceBaseAlgebraMap k a V) r)
      (inferInstance : Etale (Spec.map (CommRingCat.ofHom
        (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r))))
  have h' : Etale (firstImageToLocalModel k a f V v hv r hr) := by
    have hc : Spec.map (CommRingCat.ofHom (localImageCoefficientMap k a V r)) =
        Spec.map (CommRingCat.ofHom (imageChartCoefficientMap (incidenceBaseAlgebraMap k a V) r)) ≫
          Spec.map (universalImageChartEquivLocal k).toCommRingCatIso.inv := by
      unfold localImageCoefficientMap
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      rfl
    unfold firstImageToLocalModel
    erw [hc]
    infer_instance
  infer_instance

end DKInequality.ProjectiveFourfold
