module

public import DKInequality.FourfoldCanonicalImages
public import DKInequality.FourfoldPlaneStandard
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The strict center and its exceptional divisor are nonempty and smooth,
without any assumption on the number of connected components. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S T : Scheme}

/-- A point of the center outside the exceptional locus lifts to the strict transform. -/
theorem strictAway_nonempty [IsNoetherian T] (I : S.IdealSheafData)
    (f : T ⟶ S) [Surjective f] (D : S.Opens) (E : T.IdealSheafData)
    (he : E.support.compl = f ⁻¹ᵁ D) (hne : ((I.support : Set S) ∩ D).Nonempty) :
    Nonempty (strictAway (I.comap f) E).subscheme := by
  obtain ⟨x, hx, hd⟩ := hne
  obtain ⟨y, rfl⟩ := f.surjective x
  let K := I.comap f
  have : IsNoetherian K.subscheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType K.subschemeι
  have hy : y ∈ Set.range K.subschemeι := by
    rw [K.range_subschemeι, show K.support = _ from I.support_comap f]
    exact hx
  obtain ⟨z, rfl⟩ := hy
  let J := strictAway K E
  have hj : K.subschemeι z ∈ Set.range J.subschemeι := by
    rw [J.range_subschemeι]
    dsimp only [J, strictAway]
    rw [he, Scheme.Hom.support_ker]
    exact subset_closure ⟨⟨z, hd⟩, rfl⟩
  obtain ⟨w, _⟩ := hj
  exact ⟨w⟩

/-- Each standard plane chart restricts to a smooth surface chart on the center. -/
theorem plane_model_center_dimension (s : S ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 4 s]
    (I : S.IdealSheafData) (h : ∀ x ∈ I.support, PlaneModelAt s I x) :
    SmoothOfRelativeDimension 2 (I.subschemeι ≫ s) := by
  have hlocal (x : I.subscheme) :
      ∃ (Y : Scheme) (i : Y ⟶ I.subscheme), IsOpenImmersion i ∧ x ∈ Set.range i ∧
        SmoothOfRelativeDimension 2 (i ≫ I.subschemeι ≫ s) := by
    have hx : I.subschemeι x ∈ (I.support : Set S) := by
      rw [← I.range_subschemeι]
      exact Set.mem_range_self x
    obtain ⟨R, alg, j, hj, hr, hstd, hs, he⟩ := (h _ hx).exists_standard_chart
    let g := Spec.algebraMap ℂ[X][X] R
    have hg : SmoothOfRelativeDimension 2 g := by
      dsimp only [g, Spec.algebraMap]
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr hstd)
    let i := centerMap I j
    have hb := flag_subscheme_pullback I j
    refine ⟨_, i, MorphismProperty.of_isPullback hb hj, ?_, ?_⟩
    · dsimp only [i, centerMap]
      rw [Scheme.Pullback.range_snd_of_isPullback hb]
      exact hr
    · dsimp only [i, centerMap]
      rw [← Category.assoc, ← hb.w, Category.assoc, hs, he]
      have hpg := flag_subscheme_pullback (planeOrigin ℂ).ker g
      rw [← Category.assoc, hpg.w, Category.assoc]
      have : SmoothOfRelativeDimension 2 (centerMap (planeOrigin ℂ).ker g) :=
        MorphismProperty.of_isPullback hpg hg
      have := plane_origin_center_iso
      exact inferInstanceAs (SmoothOfRelativeDimension (2 + 0) (centerMap (planeOrigin ℂ).ker g ≫
        (planeOrigin ℂ).ker.subschemeι ≫ Spec.algebraMap ℂ ℂ[X][X]))
  choose Y i hi hx hs using hlocal
  let 𝒰 : I.subscheme.OpenCover.{0} :=
    .mkOfCovers (↥I.subscheme) Y i (fun x ↦ ⟨x, hx x⟩) hi
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 2)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2))
  exact IsZariskiLocalAtSource.of_openCover 𝒰 hs

/-- The exceptional divisor is a smooth threefold over the ground field. -/
theorem plane_model_exceptional_dimension (s : S ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 4 s]
    (I : S.IdealSheafData) (h : ∀ x ∈ I.support, PlaneModelAt s I x) :
    SmoothOfRelativeDimension 3
      ((I.comap I.blowupToBase).subschemeι ≫ I.blowupToBase ≫ s) := by
  have := plane_model_center_dimension s I h
  have := (plane_model_geometry s I h).2.1
  rw [← Category.assoc, (flag_subscheme_pullback I I.blowupToBase).w, Category.assoc]
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 2)
    (exceptionalProjection I ≫ I.subschemeι ≫ s))

theorem plane_model_exceptional_nonempty (s : S ⟶ Spec (.of ℂ))
    (I : S.IdealSheafData) (h : ∀ x ∈ I.support, PlaneModelAt s I x)
    (hne : Nonempty I.subscheme) : Nonempty (I.comap I.blowupToBase).subscheme := by
  have := (plane_model_geometry s I h).2.2
  obtain ⟨z⟩ := hne
  obtain ⟨y, _⟩ := (exceptionalProjection I).surjective z
  exact ⟨y⟩

namespace AbelianFourfoldModel

local notation "a₆" => fourfoldAbelianBase.toOver.hom

private theorem proper_abelian : IsProper a₆ := by
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  exact Scheme.IsProjectiveOver.isProper ℂ

attribute [local instance] proper_abelian

variable (B : AbelianFourfoldModel)

theorem I_nonempty : Nonempty B.I.subscheme := by
  obtain ⟨x, hx, _⟩ := image_center_inter_rankOne a₆ B.general B.V B.z B.mem
  have hy : x ∈ Set.range B.I.subschemeι := by
    rw [B.I.range_subschemeι]
    exact hx
  obtain ⟨y, _⟩ := hy
  exact ⟨y⟩

/-- The selected component meets the rank-one part of the image center.
Its inverse image there belongs to the strict center on the simultaneous incidence. -/
theorem J_nonempty : Nonempty B.J.subscheme := by
  let V := imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V
  let U := simultaneousComponentOpen a₆ B.f B.V
  let R := imageIncidenceToBase a₆ B.f ⁻¹ᵁ matrixNonzeroOpen B.f
  let D := V.ι ⁻¹ᵁ R
  have : IsModification B.bZ := (B.component.simultaneous_geometry B.general).1
  have : B.U.scheme.IsProjectiveOver ℂ := B.U.projective
  have : IsProper B.U.toBase := Scheme.IsProjectiveOver.isProper (R := ℂ) (X := B.U.scheme)
  have : IsNoetherian B.U.scheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType B.U.toBase
  have hs : B.bZ ≫ V.ι = U.ι ≫ simultaneousToImage a₆ B.f := morphismRestrict_ι _ _
  have he : B.E.support.compl = B.bZ ⁻¹ᵁ D := by
    dsimp only [E, componentVertexIdeal, simultaneousVertexIdeal, D, R]
    rw [compl_support_comap, compl_support_comap, matrixNonzeroOpen_eq_vertex_support_compl]
    rw [← Scheme.Hom.comp_preimage B.bZ V.ι, hs, Scheme.Hom.comp_preimage,
      Scheme.Hom.comp_preimage]
  rw [J, componentStrictCenterIdeal_eq_strictAway]
  exact strictAway_nonempty B.I B.bZ D B.E he
    (image_center_inter_rankOne a₆ B.general B.V B.z B.mem)

theorem D_nonempty : Nonempty B.D.subscheme :=
  plane_model_exceptional_nonempty B.Z.toBase B.I
    (B.general.component_image_planeModel a₆ B.V) B.I_nonempty

theorem F_nonempty : Nonempty B.F.subscheme :=
  plane_model_exceptional_nonempty B.U.toBase B.J
    (B.general.component_strict_planeModel a₆ B.V) B.J_nonempty

theorem I_smoothDimension : SmoothOfRelativeDimension 2 (B.I.subschemeι ≫ B.Z.toBase) := by
  have := B.Z.smoothDimension
  exact plane_model_center_dimension B.Z.toBase B.I (B.general.component_image_planeModel a₆ B.V)

theorem J_smoothDimension : SmoothOfRelativeDimension 2 (B.J.subschemeι ≫ B.U.toBase) := by
  have := B.U.smoothDimension
  exact plane_model_center_dimension B.U.toBase B.J (B.general.component_strict_planeModel a₆ B.V)

theorem D_smoothDimension : SmoothOfRelativeDimension 3 (B.D.subschemeι ≫ B.Y.toBase) := by
  have := B.Z.smoothDimension
  exact plane_model_exceptional_dimension B.Z.toBase B.I (B.general.component_image_planeModel a₆ B.V)

theorem F_smoothDimension : SmoothOfRelativeDimension 3 (B.F.subschemeι ≫ B.W.toBase) := by
  have := B.U.smoothDimension
  exact plane_model_exceptional_dimension B.U.toBase B.J (B.general.component_strict_planeModel a₆ B.V)

theorem D_smooth : Smooth (B.D.subschemeι ≫ B.Y.toBase) := by
  have := B.D_smoothDimension
  exact SmoothOfRelativeDimension.smooth 3 _

theorem F_smooth : Smooth (B.F.subschemeι ≫ B.W.toBase) := by
  have := B.F_smoothDimension
  exact SmoothOfRelativeDimension.smooth 3 _

theorem D_reduced : IsReduced B.D.subscheme := by
  have := B.D_smooth
  exact (B.D.subschemeι ≫ B.Y.toBase).isReduced_of_smooth

theorem F_reduced : IsReduced B.F.subscheme := by
  have := B.F_smooth
  exact (B.F.subschemeι ≫ B.W.toBase).isReduced_of_smooth

theorem F_radical : B.F.radical = B.F :=
  B.F.isReduced_subscheme_iff_radical_eq.mp B.F_reduced

theorem D_radical : B.D.radical = B.D :=
  B.D.isReduced_subscheme_iff_radical_eq.mp B.D_reduced

/-- The remaining condition for primeness is precisely connectedness of the strict center. -/
theorem F_integral_iff_J_connected : IsIntegral B.F.subscheme ↔ ConnectedSpace B.J.subscheme := by
  constructor
  · intro hi
    have : GeometricallyIntegral (exceptionalProjection B.J) :=
      (B.general.component_strict_geometry a₆ B.V).2.2
    exact (exceptionalProjection B.J).surjective.connectedSpace (exceptionalProjection B.J).continuous
  · intro hc
    exact B.general.component_exceptional_integral a₆ B.V

theorem D_integral_iff_I_connected : IsIntegral B.D.subscheme ↔ ConnectedSpace B.I.subscheme := by
  constructor
  · intro hi
    have : GeometricallyIntegral (exceptionalProjection B.I) :=
      (B.general.component_image_geometry a₆ B.V).2.2
    exact (exceptionalProjection B.I).surjective.connectedSpace (exceptionalProjection B.I).continuous
  · intro hc
    exact B.general.component_image_exceptional_integral a₆ B.V

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
