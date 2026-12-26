module

public import DKInequality.FourfoldModel
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Fiber
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The projective plane over the chosen complex vertex in the row component. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}
  (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
  (b : Spec (.of k) ⟶ A) (hab : b ≫ a = 𝟙 _) (h : vertexIdeal f ≤ b.ker)

/-- After imposing the row equations at a rational zero matrix the projective
coordinate remains free. This is the resulting map from the projective plane. -/
def rowPlaneLift : Proj (projectiveGrading k 2) ⟶ rowIncidence a f :=
  (rationalProjectiveSpaceProductIso b hab 2).inv ≫ rowIncidenceVertexLift a b f h

theorem rowPlaneLift_cartesian :
    IsPullback (rowPlaneLift a f b hab h) (projectiveSpaceMap k 2) (rowIncidenceToBase a f) b := by
  let e := rationalProjectiveSpaceProductIso b hab 2
  refine (rowIncidenceVertex_cartesian a b f h).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · change _ ≫ 𝟙 _ = e.hom ≫ e.inv ≫ _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · change _ ≫ 𝟙 _ = incidenceProjectiveProjection (b ≫ a) 2 ≫ projectiveSpaceMap k 2
    rw [Category.comp_id]
    let p := incidenceBaseProjection (b ≫ a) 2
    calc
      p = p ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = p ≫ b ≫ a := congrArg (fun v ↦ p ≫ v) hab.symm
      _ = _ := pullback.condition

theorem rowPlaneLift_direction :
    rowPlaneLift a f b hab h ≫ (rowIncidenceIdeal a f).subschemeι ≫
      incidenceProjectiveProjection a 2 = 𝟙 _ := by
  rw [rowPlaneLift, Category.assoc, rowIncidenceVertexLift,
    IsClosedImmersion.lift_fac_assoc, projectiveSpaceProductMap, incidenceProjectiveProjection,
    pullback.lift_snd]
  exact (rationalProjectiveSpaceProductIso b hab 2).inv_hom_id

namespace AbelianFourfoldModel

local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "P₂" => Proj (projectiveGrading ℂ 2)

theorem proper_base_for_plane : IsProper a₆ := by
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  exact Scheme.IsProjectiveOver.isProper ℂ

attribute [local instance] proper_base_for_plane

variable (B : AbelianFourfoldModel)

abbrev vertexBasePoint : fourfoldAbelianBase.toScheme := (vertexIdeal B.f).subschemeι B.z

theorem vertexBasePoint_closed : IsClosed ({B.vertexBasePoint} : Set fourfoldAbelianBase.toScheme) := by
  obtain ⟨hfin, _⟩ := (transverseVertices_iff_finite_reduced a₆ B.f).mp
    (B.general.transverseVertices a₆)
  have := finite_vertex_discrete (vertexIdeal B.f) ((vertexIdeal B.f).subschemeι ≫ a₆)
  simpa only [Set.image_singleton] using
    (vertexIdeal B.f).subschemeι.isClosedEmbedding.isClosedMap {B.z} isClosed_singleton

/-- The complex-valued point attached to the vertex chosen in the model. -/
def vertexPoint : Spec (.of ℂ) ⟶ fourfoldAbelianBase.toScheme :=
  pointOfClosedPoint a₆ B.vertexBasePoint B.vertexBasePoint_closed

theorem vertexPoint_apply (x : Spec (.of ℂ)) : B.vertexPoint x = B.vertexBasePoint :=
  pointOfClosedPoint_apply _ _ _ _

theorem vertexPoint_over : B.vertexPoint ≫ a₆ = 𝟙 _ :=
  pointOfClosedPoint_comp _ _ _

instance : IsClosedImmersion B.vertexPoint :=
  isClosedImmersion_of_comp_eq_id a₆ B.vertexPoint B.vertexPoint_over

theorem vertexIdeal_le_vertexPoint_ker : vertexIdeal B.f ≤ B.vertexPoint.ker := by
  apply (vertexIdeal B.f).le_radical.trans
  rw [← vanishingIdeal_support]
  apply vanishingIdeal_le_ker_of_range_subset
  rw [← (vertexIdeal B.f).range_subschemeι]
  rintro _ ⟨x, rfl⟩
  exact ⟨B.z, (B.vertexPoint_apply x).symm⟩

/-- The map to the abelian sixfold from the selected row component. -/
abbrev rowToBase : B.X.scheme ⟶ fourfoldAbelianBase.toScheme :=
  (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι ≫ rowIncidenceToBase a₆ B.f

/-- Universal row direction, including over the exceptional points. -/
abbrev rowDirection : B.X.scheme ⟶ P₂ :=
  (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι ≫ (rowIncidenceIdeal a₆ B.f).subschemeι ≫
    incidenceProjectiveProjection a₆ 2

abbrev fullPlane : P₂ ⟶ rowIncidence a₆ B.f :=
  rowPlaneLift a₆ B.f B.vertexPoint B.vertexPoint_over B.vertexIdeal_le_vertexPoint_ker

theorem fullPlane_cartesian :
    IsPullback B.fullPlane (projectiveSpaceMap ℂ 2) (rowIncidenceToBase a₆ B.f) B.vertexPoint :=
  rowPlaneLift_cartesian _ _ _ _ _

theorem fullPlane_range :
    Set.range B.fullPlane ⊆ Set.range (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change rowIncidenceToBase a₆ B.f (B.fullPlane x) ∈ B.V
  rw [← Scheme.Hom.comp_apply, B.fullPlane_cartesian.w, Scheme.Hom.comp_apply,
    B.vertexPoint_apply]
  exact B.mem

/-- The entire projective plane at the chosen vertex lies in the selected component. -/
def vertexPlane : P₂ ⟶ B.X.scheme :=
  IsOpenImmersion.lift (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι B.fullPlane B.fullPlane_range

theorem vertexPlane_to_row :
    B.vertexPlane ≫ (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι =
      rowPlaneLift a₆ B.f B.vertexPoint B.vertexPoint_over B.vertexIdeal_le_vertexPoint_ker :=
  IsOpenImmersion.lift_fac ..

/-- Scheme-theoretic fiber over the complex point, with the specified maps. -/
theorem vertexPlane_cartesian :
    IsPullback B.vertexPlane (projectiveSpaceMap ℂ 2) B.rowToBase B.vertexPoint := by
  have hu : IsPullback B.vertexPlane (𝟙 _) (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι B.fullPlane :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp]; exact B.vertexPlane_to_row⟩
  simpa only [Category.id_comp] using hu.paste_vert B.fullPlane_cartesian

instance : IsClosedImmersion B.vertexPlane :=
  MorphismProperty.of_isPullback B.vertexPlane_cartesian.flip
    (inferInstance : IsClosedImmersion B.vertexPoint)

theorem vertexPlane_ker : B.vertexPlane.ker = B.vertexPoint.ker.comap B.rowToBase :=
  ker_eq_comap_of_isPullback _ B.vertexPlane_cartesian

theorem vertexPlane_over : B.vertexPlane ≫ B.X.toBase = projectiveSpaceMap ℂ 2 := by
  have he : B.rowToBase ≫ a₆ = B.X.toBase := Category.assoc _ _ _
  rw [← he, ← Category.assoc, B.vertexPlane_cartesian.w, Category.assoc, B.vertexPoint_over,
    Category.comp_id]

theorem rowDirection_over : B.rowDirection ≫ projectiveSpaceMap ℂ 2 = B.X.toBase := by
  rw [rowDirection, Category.assoc, Category.assoc, incidenceProjectiveProjection,
    ← pullback.condition]
  change _ = (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι ≫ rowIncidenceToBase a₆ B.f ≫ a₆
  exact congrArg (fun t ↦ (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι ≫ t)
    (Category.assoc (rowIncidenceIdeal a₆ B.f).subschemeι (incidenceBaseProjection a₆ 2) a₆).symm

instance : B.vertexPlane.IsOver (Spec (.of ℂ)) := ⟨B.vertexPlane_over⟩
instance : B.rowDirection.IsOver (Spec (.of ℂ)) := ⟨B.rowDirection_over⟩

theorem vertexPlane_rowDirection : B.vertexPlane ≫ B.rowDirection = 𝟙 _ := by
  rw [rowDirection, ← Category.assoc, B.vertexPlane_to_row]
  exact rowPlaneLift_direction _ _ _ _ _

/-- The same square expressed using the intrinsic residue field of the chosen point. -/
theorem vertexPlane_residue_cartesian :
    IsPullback B.vertexPlane (projectiveSpaceMap ℂ 2 ≫
      Spec.map (residueFieldIsoBase a₆ B.vertexBasePoint B.vertexBasePoint_closed).hom)
      B.rowToBase (fourfoldAbelianBase.toScheme.fromSpecResidueField B.vertexBasePoint) := by
  let e := asIso (Spec.map (residueFieldIsoBase a₆ B.vertexBasePoint B.vertexBasePoint_closed).hom)
  exact B.vertexPlane_cartesian.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by simp) (Category.comp_id _)

/-- Identification with Mathlib's intrinsic scheme-theoretic fiber. -/
def vertexPlaneFiberIso : P₂ ≅ B.rowToBase.fiber B.vertexBasePoint :=
  B.vertexPlane_residue_cartesian.isoPullback

theorem vertexPlaneFiberIso_hom_ι :
    B.vertexPlaneFiberIso.hom ≫ B.rowToBase.fiberι B.vertexBasePoint = B.vertexPlane :=
  B.vertexPlane_residue_cartesian.isoPullback_hom_fst

theorem vertexPlane_range :
    Set.range B.vertexPlane = B.rowToBase ⁻¹' {B.vertexBasePoint} := by
  rw [← B.rowToBase.range_fiberι, ← B.vertexPlaneFiberIso_hom_ι,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr B.vertexPlaneFiberIso.hom.surjective, Set.image_univ]

/-- Sheaves pulled back along the row direction restrict on the chosen plane
to their original sheaves, in particular for all twists of the structure sheaf. -/
def vertexPlane_direction_pullback :
    Scheme.Modules.pullback B.rowDirection ⋙ Scheme.Modules.pullback B.vertexPlane ≅
      𝟭 (P₂).Modules :=
  Scheme.Modules.pullbackComp B.vertexPlane B.rowDirection ≪≫
    Scheme.Modules.pullbackCongr B.vertexPlane_rowDirection ≪≫ Scheme.Modules.pullbackId _

theorem vertexPoint_entries_zero (i : Fin 2) (j : Fin 3) :
    (Scheme.Modules.pullback B.vertexPoint).map (B.f i j) = 0 :=
  entry_pullback_zero B.vertexPoint B.f B.vertexIdeal_le_vertexPoint_ker i j

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
