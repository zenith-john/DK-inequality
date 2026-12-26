module

public import DKInequality.PlaneIdealSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The two equations of the vertex plane, grouped by matrix row. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "P₂" => Proj (projectiveGrading ℂ 2)
attribute [local instance] proper_base_for_plane
variable (B : AbelianFourfoldModel)

def rowIdeal (i : Fin 2) : fourfoldAbelianBase.toScheme.IdealSheafData :=
  ⨆ j, sectionZeroIdeal fourfoldHyperplane (B.f i j)

theorem vertex_rows : vertexIdeal B.f = B.rowIdeal 0 ⊔ B.rowIdeal 1 := by
  change (⨆ i, B.rowIdeal i) = _
  refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup _ _) (le_iSup _ _))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

theorem exists_isolated_plane_open (W : fourfoldAbelianBase.toScheme.Opens)
    (hw : B.vertexBasePoint ∈ W) :
    ∃ V : fourfoldAbelianBase.toScheme.affineOpens,
      B.vertexBasePoint ∈ V.val ∧ V.val ≤ W ∧
      (vertexIdeal B.f).ideal V = B.vertexPoint.ker.ideal V := by
  have : Smooth a₆ := SmoothOfRelativeDimension.smooth 6 _
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a₆ B.f).mp
    (B.general.transverseVertices a₆)
  obtain ⟨V, x, hV, hx, he, _⟩ := exists_affine_isolated_vertex (vertexIdeal B.f)
    ((vertexIdeal B.f).subschemeι ≫ a₆) B.z W hw
  have hm : B.vertexBasePoint ∈ V.val := by
    change _ ∈ (V.val : Set fourfoldAbelianBase.toScheme)
    rw [← V.property.range_fromSpec]
    exact ⟨x, hx⟩
  refine ⟨V, hm, hV, le_antisymm (B.vertexIdeal_le_vertexPoint_ker V) ?_⟩
  rw [he]
  change x ∈ PrimeSpectrum.zeroLocus (B.vertexPoint.ker.ideal V : Set _)
  rw [← B.vertexPoint.ker.fromSpec_preimage_support V.property]
  apply B.vertexPoint.range_subset_ker_support
  obtain ⟨y⟩ := (inferInstance : Nonempty (Spec (.of ℂ)))
  exact ⟨y, (B.vertexPoint_apply y).trans hx.symm⟩

variable (V : fourfoldAbelianBase.toScheme.affineOpens)

abbrev planeNeighborhood := B.rowToBase ⁻¹ᵁ V.val

abbrev localRowIdeal (i : Fin 2) :=
  (B.rowIdeal i).comap ((B.planeNeighborhood V).ι ≫ B.rowToBase)

theorem vertexPlane_range_subset (hv : B.vertexBasePoint ∈ V.val) :
    Set.range B.vertexPlane ⊆ Set.range (B.planeNeighborhood V).ι := by
  rw [B.vertexPlane_range, Scheme.Opens.range_ι]
  intro x hx
  change B.rowToBase x ∈ V.val
  rwa [show B.rowToBase x = B.vertexBasePoint from hx]

def planeInOpen (hv : B.vertexBasePoint ∈ V.val) : P₂ ⟶ (B.planeNeighborhood V).toScheme :=
  IsOpenImmersion.lift _ B.vertexPlane (B.vertexPlane_range_subset V hv)

theorem planeInOpen_comp (hv : B.vertexBasePoint ∈ V.val) :
    B.planeInOpen V hv ≫ (B.planeNeighborhood V).ι = B.vertexPlane :=
  IsOpenImmersion.lift_fac _ _ _

instance (hv : B.vertexBasePoint ∈ V.val) : IsClosedImmersion (B.planeInOpen V hv) := by
  have : IsClosedImmersion (B.planeInOpen V hv ≫ (B.planeNeighborhood V).ι) := by
    rw [planeInOpen_comp]; infer_instance
  exact IsClosedImmersion.of_comp _ (B.planeNeighborhood V).ι

theorem local_rows_cut_plane (hv : B.vertexBasePoint ∈ V.val)
    (he : (vertexIdeal B.f).ideal V = B.vertexPoint.ker.ideal V) :
    B.localRowIdeal V 0 ⊔ B.localRowIdeal V 1 = (B.planeInOpen V hv).ker := by
  let j := (B.planeNeighborhood V).ι
  have hk : (B.planeInOpen V hv).ker = B.vertexPlane.ker.comap j :=
    ker_eq_comap_of_isPullback _ (IsOpenImmersion.isPullback_lift_id B.vertexPlane j
      (B.vertexPlane_range_subset V hv))
  have hr : Set.range (j ≫ B.rowToBase) ⊆ Set.range V.property.fromSpec := by
    rw [V.property.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact y.property
  let g := IsOpenImmersion.lift V.property.fromSpec (j ≫ B.rowToBase) hr
  have hg : g ≫ V.property.fromSpec = j ≫ B.rowToBase := IsOpenImmersion.lift_fac _ _ _
  rw [localRowIdeal, localRowIdeal, ← comap_sup, ← vertex_rows, hk, vertexPlane_ker,
    ← comap_comp, ← hg, comap_comp, comap_comp, comap_fromSpec_eq_ofIdealTop,
    comap_fromSpec_eq_ofIdealTop, he]

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
