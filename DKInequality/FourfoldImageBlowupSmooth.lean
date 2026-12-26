module

public import DKInequality.FourfoldPlaneBlowup
public import DKInequality.FourfoldImageCenterDerivations
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The image-side center is locally a smooth inverse image of the plane origin. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A : Scheme} {L : InvertibleSheaf A}

theorem planeModelAt_of_independent_chart {R : Type} [CommRing R] [Algebra ℚ R]
    (s : A ⟶ Spec (.of ℂ)) [Smooth s] (I : A.IdealSheafData)
    (l : Spec (.of R) ⟶ A) [IsOpenImmersion l] (a b : R)
    (hab : IndependentPair a b) (hI : I.comap l = flagSpecIdeal (Ideal.span {a, b}))
    (x : A) (hx : x ∈ I.support) (hl : x ∈ Set.range l) : PlaneModelAt s I x := by
  obtain ⟨y, rfl⟩ := hl
  let φ := Spec.preimage (l ≫ s)
  let _ : Algebra ℂ R := φ.hom.toAlgebra
  have hs : l ≫ s = Spec.algebraMap ℂ R := (Spec.map_preimage _).symm
  have : Smooth (Spec.algebraMap ℂ R) := hs ▸ inferInstanceAs (Smooth (l ≫ s))
  have : Algebra.Smooth ℂ R := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp ‹Smooth (Spec.algebraMap ℂ R)›)
  apply PlaneModelAt.openChart l y
  rw [hs, hI]
  apply hab.planeModelAt
  rw [← hI, support_comap]
  exact hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem HasDualEntryDerivations.image_planeModel
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f)
    (x : imageIncidence a f) (hx : x ∈ (centerIdeal a f).support) :
    PlaneModelAt (imageIncidenceToBase a f ≫ a) (centerIdeal a f) x := by
  have := (h.smooth_incidence a).1
  have : Smooth (imageIncidenceToBase a f ≫ a) := SmoothOfRelativeDimension.smooth 4 _
  obtain ⟨V, hxV, v, r, hv, hr, hQ, d, hd⟩ := h (imageIncidenceToBase a f x)
  obtain ⟨c, hc⟩ := exists_projective_coordinate a 1 ((imageIncidenceIdeal a f).subschemeι x)
  let ρ := projectivePivotIndex c
  let r' (i : Fin 2) (j : Fin 3) := r (ρ i, j)
  let d' (i : Fin 2) (j : Fin 3) := d (ρ i, j)
  have hd' (i j m n) : d' i j (r' m n) = if (m, n) = (i, j) then 1 else 0 := by
    simp only [d', r', hd, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]
  let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt ℂ 1 c a V).val
  let e := imageVertexChartIsoOverBase ℂ a c f V v hv r' (fun i j ↦ hr (ρ i) j)
  let l := e.val.inv ≫ U.ι
  have hl : x ∈ Set.range l := by
    dsimp only [l]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.val.inv.surjective, Set.image_univ, Scheme.Opens.range_ι]
    dsimp only [U]
    rw [incidenceAmbientChartAt_eq]
    exact ⟨hxV, hc⟩
  have hbase : imageChartProjection r' ≫ V.property.fromSpec = l ≫ imageIncidenceToBase a f := by
    dsimp only [l]
    rw [Category.assoc]
    exact (Iso.eq_inv_comp e.val).mpr e.property
  obtain ⟨b, t, hbt, hpair⟩ := imageChart_center_pair r' d' hd' c
  refine planeModelAt_of_independent_chart _ _ l b t hbt ?_ x hx hl
  have hV := flagModelCenter_comap ℂ ρ (Equiv.refl _) f V v hv
    (fun i j ↦ r (i,j)) (fun i j ↦ hr i j) (incidenceBaseAlgebraMap ℂ a V)
  rw [centerIdeal, ← comap_comp, ← hbase, comap_comp, hV,
    flagSpecIdeal, comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
    imageChartProjection, comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom]
  have hmap : (flagModelCenter ℂ ρ (Equiv.refl _)).map
      (matrixCoefficientMap (incidenceBaseAlgebraMap ℂ a V) r') =
      Ideal.span {r' (ρ.symm 0) 2, r' (ρ.symm 1) 2, r' (ρ.symm 0) 0 + r' (ρ.symm 1) 1} := by
    rw [flagModelCenter, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton, map_add]
    simp only [matrixCoefficientMap_entry, Equiv.refl_symm, Equiv.refl_apply]
  change flagSpecIdeal (((flagModelCenter ℂ ρ (Equiv.refl _)).map
    (matrixCoefficientMap (incidenceBaseAlgebraMap ℂ a V) r')).map
      (algebraMap _ (ImageChartQuotient r'))) = _
  rw [hmap, hpair]

theorem HasDualEntryDerivations.image_blowup_smooth
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    Smooth ((centerIdeal a f).blowupToBase ≫ imageIncidenceToBase a f ≫ a) := by
  have := (h.smooth_incidence a).1
  have : Smooth (imageIncidenceToBase a f ≫ a) := SmoothOfRelativeDimension.smooth 4 _
  exact smooth_blowup_of_planeModel _ _ (h.image_planeModel a)

end DKInequality.ProjectiveFourfold
