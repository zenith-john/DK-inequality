module

public import DKInequality.FourfoldRowRegular
public import DKInequality.FourfoldRowLine
public import DKInequality.DerivedObstructions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The exceptional plane in the projective fourfold over the abelian sixfold. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "a₆" => fourfoldAbelianBase.toOver.hom
attribute [local instance] proper_base_for_plane
variable (B : AbelianFourfoldModel)

theorem exists_regular_rows :
    ∃ (V : fourfoldAbelianBase.toScheme.affineOpens) (v : Γ(fourfoldHyperplane.obj, V))
      (hv : B.vertexBasePoint ∈ V.val),
      fourfoldHyperplane.obj.nonvanishingLocus v = V.val ∧
      (∀ i, (B.localRowIdeal V i).IsEffectiveCartier) ∧
      B.localRowIdeal V 0 ⊔ B.localRowIdeal V 1 = (B.planeInOpen V hv).ker ∧
      B.localRowIdeal V 0 ⊓ B.localRowIdeal V 1 = B.localRowIdeal V 0 * B.localRowIdeal V 1 := by
  have : Smooth a₆ := SmoothOfRelativeDimension.smooth 6 _
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a₆ B.f).mp
    (B.general.transverseVertices a₆)
  obtain ⟨U, hx, hU, hi⟩ := B.exists_isolated_plane_open B.V B.mem
  obtain ⟨W, w, s, b, hW, hw, hs, hz⟩ :=
    exists_affineMatrixJacobianOpen_of_reduced_vertex a₆ B.f B.z U.val hx
  let V := affineMatrixJacobianOpen ℂ a₆ W b s
  have hVU : V.val ≤ U.val := (affineMatrixJacobianOpen_le ℂ a₆ W b s).trans hW
  obtain ⟨v, r, hv, hr, he⟩ := exists_etale_frame_on_JacobianOpen ℂ a₆ W B.f w hw s hs b
  obtain ⟨hc, hm⟩ := B.localRowIdeal_regular V (hVU.trans hU) v hv r hr he
  refine ⟨V, v, hz, hv, hc, B.local_rows_cut_plane V hz ?_, hm⟩
  rw [← (vertexIdeal B.f).map_ideal (U := V) (V := U) hVU,
    ← B.vertexPoint.ker.map_ideal (U := V) (V := U) hVU, hi]

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules := HasDerivedCategory.standard X.Modules

theorem localPlaneKoszul : B.HasLocalPlaneKoszul := by
  obtain ⟨V, v, hx, hv, hc, hi, hm⟩ := B.exists_regular_rows
  let U := B.planeNeighborhood V
  have : B.X.scheme.IsProjectiveOver ℂ := B.X.projective
  have : IsProper B.X.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian B.X.scheme := LocallyOfFiniteType.isLocallyNoetherian B.X.toBase
  have : CompactSpace B.X.scheme := QuasiCompact.compactSpace_of_compactSpace B.X.toBase
  have : AlgebraicGeometry.IsNoetherian B.X.scheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : U.toScheme.IsSeparated := ⟨by
    rw [← terminal.comp_from U.ι, ← terminal.comp_from B.X.toBase]
    infer_instance⟩
  exact B.localPlaneKoszul_of_ideals U.ι (B.planeInOpen V hx) (B.planeInOpen_comp V hx)
    _ _ (hc 0) (hc 1) hi hm (B.localRowIdealIso V v hv 0 (hc 0))
    (B.localRowIdealIso V v hv 1 (hc 1))

theorem vertexPlane_exceptional :
    letI := schemeGroundFieldLinear B.X.toBase
    IsExceptional ℂ B.vertexPlaneObject := by
  exact B.vertexPlane_exceptional_of_local B.localPlaneKoszul

theorem source_exceptional : HasComplexExceptional B.X :=
  ⟨B.vertexPlaneObject, B.vertexPlane_exceptional⟩

theorem no_embedding_of_target_no_exceptional (h : ¬ HasComplexExceptional B.Y) :
    ¬ HasComplexDerivedEmbedding B.X B.Y :=
  no_complex_embedding_of_exceptional B.source_exceptional h

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
