module

public import DKInequality.FourfoldRowRegularModel
import all DKInequality.FourfoldSimultaneousEtale
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Regularity of the equations of the chosen plane on its actual neighborhood. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "a₆" => fourfoldAbelianBase.toOver.hom
attribute [local instance] proper_base_for_plane
variable (B : AbelianFourfoldModel) (V : fourfoldAbelianBase.toScheme.affineOpens)
  (hV : V.val ≤ B.V)
  (v : Γ(fourfoldHyperplane.obj, V)) (hv : fourfoldHyperplane.obj.nonvanishingLocus v = V.val)
  (r : Fin 2 → Fin 3 → Γ(fourfoldAbelianBase.toScheme, V))
  (hr : ∀ i j, (B.f i j).app V (1 : Γ(fourfoldAbelianBase.toScheme, V)) = r i j • v)
  (he : Etale (Spec.map (CommRingCat.ofHom
    (matrixCoefficientMap (incidenceBaseAlgebraMap ℂ a₆ V) r))))

include hV hv hr he in
theorem localRowIdeal_chart (x : (B.planeNeighborhood V).toScheme) :
    ∃ (S : Scheme) (m : S ⟶ (B.planeNeighborhood V).toScheme)
      (l : S ⟶ Spec (.of (RowModel ℂ))), IsOpenImmersion m ∧ x ∈ Set.range m ∧ Etale l ∧
      ∀ i, (B.localRowIdeal V i).comap m = (rowDivisor ℂ i).comap l := by
  let q := rowIncidenceToBase a₆ B.f
  let U := q ⁻¹ᵁ B.V
  let j := (B.planeNeighborhood V).ι ≫ U.ι
  let y := j x
  obtain ⟨d, hd⟩ := exists_projective_coordinate a₆ 2 ((rowIncidenceIdeal a₆ B.f).subschemeι y)
  let σ := rowPivotColumn d
  let r' (i : Fin 2) (t : Fin 3) := r i (σ t)
  let W := (rowIncidenceIdeal a₆ B.f).subschemeι ⁻¹ᵁ (rowAmbientChartAt ℂ d a₆ V).val
  let e := rowVertexChartIsoOverBase ℂ a₆ d B.f V v hv r' (fun i t ↦ hr i (σ t))
  let n := e.val.inv ≫ W.ι
  have hn : n ≫ q = rowChartProjection r' ≫ V.property.fromSpec := by
    rw [show n = e.val.inv ≫ W.ι from rfl, Category.assoc]
    exact ((Iso.eq_inv_comp e.val).mpr e.property).symm
  have hW : y ∈ Set.range n := by
    dsimp only [n, W, rowAmbientChartAt]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.val.inv.surjective, Set.image_univ, Scheme.Opens.range_ι,
      incidenceAmbientChartAt_eq]
    exact ⟨x.property, hd⟩
  have hsub : Set.range n ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    have hz : q (n z) ∈ V.val := by
      change (n ≫ q) z ∈ (V.val : Set fourfoldAbelianBase.toScheme)
      rw [hn, ← V.property.range_fromSpec]
      exact ⟨_, rfl⟩
    exact ⟨⟨⟨n z, hV hz⟩, hz⟩, rfl⟩
  let m := IsOpenImmersion.lift j n hsub
  have hm : m ≫ j = n := IsOpenImmersion.lift_fac _ _ _
  let α := incidenceBaseAlgebraMap ℂ a₆ V
  have he' := etale_matrixCoefficientMap_reindex α r he (Equiv.refl _) σ
  refine ⟨_, m, rowLocal α r', inferInstance, ?_, MorphismProperty.of_isPullback
    (rowModel_isPullback α r') he', fun i ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hW
    exact ⟨z, j.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hm]; exact hz)⟩
  · have hq : m ≫ (B.planeNeighborhood V).ι ≫ B.rowToBase =
        rowChartProjection r' ≫ V.property.fromSpec := by
      rw [← hn, ← hm, Category.assoc, show j = _ from rfl, Category.assoc]
    rw [localRowIdeal, ← comap_comp, hq]
    exact B.rowIdeal_chart V v hv r hr σ i

include hV hv hr he in
theorem localRowIdeal_regular :
    (∀ i, (B.localRowIdeal V i).IsEffectiveCartier) ∧
      B.localRowIdeal V 0 ⊓ B.localRowIdeal V 1 = B.localRowIdeal V 0 * B.localRowIdeal V 1 := by
  have hc (i : Fin 2) : (B.localRowIdeal V i).IsEffectiveCartier := by
    apply isEffectiveCartier_of_forall_exists_isOpenImmersion
    intro x
    obtain ⟨S, m, l, hm, hx, hl, h⟩ := B.localRowIdeal_chart V hV v hv r hr he x
    exact ⟨S, m, hm, hx, by rw [h i]; exact (rowDivisor_effective ℂ i).comap l⟩
  refine ⟨hc, IdealPair.inf_eq_mul (hc 0) ?_⟩
  let J := B.localRowIdeal V 1
  apply isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro x
  obtain ⟨S, m, l, hm, hx, hl, h⟩ := B.localRowIdeal_chart V hV v hv r hr he (J.subschemeι x)
  have hb := flag_subscheme_pullback J m
  refine ⟨_, _, MorphismProperty.of_isPullback hb hm, ?_, ?_⟩
  · rw [Scheme.Pullback.range_snd_of_isPullback hb]
    exact hx
  · rw [← comap_comp (B.localRowIdeal V 0) _ J.subschemeι, ← hb.w, comap_comp, h 0]
    dsimp only [J]
    rw [h 1]
    exact rowDivisor_model_pullback l

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
