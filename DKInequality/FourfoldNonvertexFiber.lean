module

public import DKInequality.FourfoldTargetVertex
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.ResidueField

/-! Away from the vertices the image incidence has point fibres. The target blowup
replaces precisely the points on its centre by smooth geometrically integral curves. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type} [Field K] {X A : Scheme}

/-- A field-valued point in the image of a preimmersion lifts, since such a map
induces an isomorphism on each residue field. -/
private theorem lift_point_of_preimmersion (p : X ⟶ A) [IsPreimmersion p]
    (b : Spec (.of K) ⟶ A) (hb : Set.range b ⊆ Set.range p) :
    ∃ z, z ≫ p = b := by
  have h (x : A) (hx : x ∈ Set.range p) : ∃ z, z ≫ p = A.fromSpecResidueField x := by
    obtain ⟨y, rfl⟩ := hx
    let i := Spec.map (p.residueFieldMap y)
    refine ⟨inv i ≫ X.fromSpecResidueField y, ?_⟩
    rw [Category.assoc, ← p.SpecMap_residueFieldMap_fromSpecResidueField]
    exact IsIso.inv_hom_id_assoc i _
  obtain ⟨z, hz⟩ := h (b (IsLocalRing.closedPoint K)) (hb (Set.mem_range_self _))
  refine ⟨Spec.map (A.descResidueField (Scheme.stalkClosedPointTo b)) ≫ z, ?_⟩
  rw [Category.assoc, hz]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K A b

/-- A lift through a restriction which is a monomorphism computes the full fibre. -/
private theorem cartesian_of_restrict_lift (p : X ⟶ A) (U : A.Opens) [Mono (p ∣_ U)]
    (b : Spec (.of K) ⟶ A) (u : Spec (.of K) ⟶ U.toScheme) (hu : u ≫ U.ι = b)
    (z : Spec (.of K) ⟶ (p ⁻¹ᵁ U).toScheme) (hz : z ≫ (p ∣_ U) = u) :
    IsPullback (z ≫ (p ⁻¹ᵁ U).ι) (𝟙 _) p b := by
  have h : IsPullback z (𝟙 _) (p ∣_ U) u :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp, hz]⟩
  rw [← hu]
  exact h.paste_horiz (isPullback_morphismRestrict p U).flip

private theorem blowup_off_center_point (I : X.IdealSheafData) (z : Spec (.of K) ⟶ X)
    (hz : Set.range z ⊆ I.support.compl) :
    ∃ y, IsPullback y (𝟙 _) I.blowupToBase z := by
  let U : X.Opens := I.support.compl
  have hu : Set.range z ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hz
  let u := IsOpenImmersion.lift U.ι z hu
  exact ⟨_, cartesian_of_restrict_lift I.blowupToBase U z u (IsOpenImmersion.lift_fac ..)
    (u ≫ inv (I.blowupToBase ∣_ U)) (by simp)⟩

namespace AbelianFourfoldModel

local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "A₆" => fourfoldAbelianBase.toScheme
attribute [local instance] proper_base_for_plane

variable (B : AbelianFourfoldModel)

/-- The selected open component still embeds into the base over the rank-one locus. -/
theorem imageToBase_rankOne_preimmersion :
    IsPreimmersion (B.imageToBase ∣_ matrixNonzeroOpen B.f) := by
  let U := matrixNonzeroOpen B.f
  let g := imageIncidenceToBase a₆ B.f
  let j := (g ⁻¹ᵁ B.V).ι
  have h : IsPreimmersion ((g ⁻¹ᵁ U).ι ≫ g) := by
    rw [← imageIncidenceRankOneIso_over_base ℂ a₆ B.f]
    infer_instance
  apply (IsPreimmersion.comp_iff _ U.ι).mp
  rw [morphismRestrict_ι]
  change IsPreimmersion (((j ≫ g) ⁻¹ᵁ U).ι ≫ j ≫ g)
  rw [Scheme.Hom.comp_preimage, ← morphismRestrict_ι_assoc j (g ⁻¹ᵁ U)]
  infer_instance

theorem nonvertex_image_fiber (b : Spec (.of K) ⟶ A₆)
    (hb : Set.range b ⊆ matrixNonzeroOpen B.f)
    (hr : Set.range b ⊆ Set.range B.imageToBase) :
    ∃ z, IsPullback z (𝟙 _) B.imageToBase b := by
  let U := matrixNonzeroOpen B.f
  have hu : Set.range b ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hb
  let u := IsOpenImmersion.lift U.ι b hu
  have h : u ≫ U.ι = b := IsOpenImmersion.lift_fac ..
  have := B.imageToBase_rankOne_preimmersion
  have hr' : Set.range u ⊆ Set.range (B.imageToBase ∣_ U) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_morphismRestrict B.imageToBase U)]
    rintro _ ⟨s, rfl⟩
    change U.ι (u s) ∈ Set.range B.imageToBase
    rw [← Scheme.Hom.comp_apply, h]
    exact hr (Set.mem_range_self s)
  obtain ⟨z, hz⟩ := lift_point_of_preimmersion _ u hr'
  exact ⟨_, cartesian_of_restrict_lift B.imageToBase U b u h z hz⟩

variable (c : Spec (.of K) ⟶ B.I.subscheme)

abbrev exceptionalCurve := pullback (exceptionalProjection B.I) c
abbrev exceptionalCurveToPoint := pullback.snd (exceptionalProjection B.I) c
abbrev curveInDivisor := pullback.fst (exceptionalProjection B.I) c
abbrev exceptionalCurveι := B.curveInDivisor c ≫ B.D.subschemeι

theorem curveInDivisor_cartesian :
    IsPullback (B.curveInDivisor c) (B.exceptionalCurveToPoint c) (exceptionalProjection B.I) c :=
  IsPullback.of_hasPullback _ _

theorem exceptionalCurve_cartesian :
    IsPullback (B.exceptionalCurveι c) (B.exceptionalCurveToPoint c) B.π (c ≫ B.I.subschemeι) :=
  (B.curveInDivisor_cartesian c).paste_horiz (flag_subscheme_pullback B.I B.π)

instance exceptionalCurve_smooth : SmoothOfRelativeDimension 1 (B.exceptionalCurveToPoint c) :=
  MorphismProperty.of_isPullback (B.curveInDivisor_cartesian c)
    (B.general.component_image_geometry a₆ B.V).2.1

instance exceptionalCurve_geometricallyIntegral : GeometricallyIntegral (B.exceptionalCurveToPoint c) :=
  MorphismProperty.of_isPullback (B.curveInDivisor_cartesian c)
    (B.general.component_image_geometry a₆ B.V).2.2

instance exceptionalCurve_integral : IsIntegral (B.exceptionalCurve c) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (B.exceptionalCurveToPoint c)

instance [IsClosedImmersion c] : IsClosedImmersion (B.curveInDivisor c) :=
  MorphismProperty.of_isPullback (B.curveInDivisor_cartesian c).flip inferInstance

instance [IsClosedImmersion c] : IsClosedImmersion (B.exceptionalCurveι c) := by
  unfold exceptionalCurveι
  infer_instance

/-- This description holds over any field-valued base point. In the curve case
the embedding into the exceptional divisor is the actual base change along `c`. -/
theorem nonvertex_fiber (b : Spec (.of K) ⟶ A₆)
    (hb : Set.range b ⊆ matrixNonzeroOpen B.f)
    (hr : Set.range b ⊆ Set.range B.targetToBase) :
    (∃ y, IsPullback y (𝟙 _) B.targetToBase b) ∨
    (∃ c : Spec (.of K) ⟶ B.I.subscheme,
      IsPullback (B.exceptionalCurveι c) (B.exceptionalCurveToPoint c) B.targetToBase b ∧
      c ≫ B.I.subschemeι ≫ B.imageToBase = b) := by
  obtain ⟨z, hz⟩ := B.nonvertex_image_fiber b hb
    (hr.trans (by rintro _ ⟨y, rfl⟩; exact ⟨B.π y, rfl⟩))
  by_cases h : Set.range z ⊆ Set.range B.I.subschemeι
  · obtain ⟨c, hc⟩ := lift_point_of_preimmersion _ z h
    subst z
    exact Or.inr ⟨c, by simpa only [Category.comp_id] using
      (B.exceptionalCurve_cartesian c).paste_vert hz,
      by simpa only [Category.assoc, Category.id_comp] using hz.w⟩
  · rw [Scheme.IdealSheafData.range_subschemeι, Set.not_subset] at h
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h
    have hh : Set.range z ⊆ B.I.support.compl := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t s]
      exact hs
    obtain ⟨y, hy⟩ := blowup_off_center_point B.I z hh
    exact Or.inl ⟨y, by simpa only [Category.id_comp] using hy.paste_vert hz⟩

/-- Classification of nonempty scheme-theoretic fibres, including fibres at
nonclosed points of the abelian base. -/
theorem nonvertex_residue_fiber (x : A₆) (hx : x ∉ (vertexIdeal B.f).support)
    (hr : x ∈ Set.range B.targetToBase) :
    IsIntegral (B.targetToBase.fiber x) ∧
      (IsIso (B.targetToBase.fiberToSpecResidueField x) ∨
        SmoothOfRelativeDimension 1 (B.targetToBase.fiberToSpecResidueField x) ∧
        GeometricallyIntegral (B.targetToBase.fiberToSpecResidueField x)) := by
  have hb : Set.range ((A₆).fromSpecResidueField x) ⊆ matrixNonzeroOpen B.f := by
    rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff,
      matrixNonzeroOpen_eq_vertex_support_compl]
    exact hx
  have hr' : Set.range ((A₆).fromSpecResidueField x) ⊆ Set.range B.targetToBase := by
    rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
    exact hr
  rcases B.nonvertex_fiber _ hb hr' with ⟨y, hy⟩ | ⟨c, hc, _⟩
  · refine ⟨IsIntegral.of_isIso hy.isoPullback.hom, Or.inl ?_⟩
    change IsIso (pullback.snd B.targetToBase ((A₆).fromSpecResidueField x))
    rw [← hy.isoPullback_inv_snd]
    infer_instance
  · refine ⟨IsIntegral.of_isIso hc.isoPullback.hom, Or.inr ?_⟩
    change SmoothOfRelativeDimension 1 (pullback.snd B.targetToBase ((A₆).fromSpecResidueField x)) ∧
      GeometricallyIntegral (pullback.snd B.targetToBase ((A₆).fromSpecResidueField x))
    rw [← hc.isoPullback_inv_snd]
    constructor
    · exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
        (hc.isoPullback.inv ≫ B.exceptionalCurveToPoint c))
    · exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral _ _).mpr
        (B.exceptionalCurve_geometricallyIntegral c)

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
