module

public import DKInequality.FourfoldCanonicalClass
public import DKInequality.FourfoldRoofSmooth
public import DKInequality.ThreefoldCanonicalDiscrepancy
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The five smooth projective fourfolds in the diagram over the abelian sixfold. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local notation "a₆" => fourfoldAbelianBase.toOver.hom

/-- A matrix and the components containing the fibers over a chosen vertex. -/
structure AbelianFourfoldModel where
  f : SectionMatrix fourfoldHyperplane
  general : HasDualEntryDerivations f
  z : (vertexIdeal f).subscheme
  V : fourfoldAbelianBase.toScheme.Opens
  mem : (vertexIdeal f).subschemeι z ∈ V
  component : IncidenceComponent a₆ f V

namespace AbelianFourfoldModel

private theorem proper_base : IsProper a₆ := by
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  exact Scheme.IsProjectiveOver.isProper ℂ

attribute [local instance] proper_base

theorem exists_model : Nonempty AbelianFourfoldModel := by
  obtain ⟨f, h, _, ⟨z⟩, _⟩ := exists_smooth_abelian_incidences
  obtain ⟨V, hz, c⟩ := h.exists_incidence_component a₆ fourfoldAbelianBase_projective z
  exact ⟨f, h, z, V, hz, c⟩

variable (B : AbelianFourfoldModel)

def X : SmoothProjectiveComplex 4 :=
  ⟨_, _, B.component.row_integral, B.component.row_smooth, B.component.row_projective⟩

def Z : SmoothProjectiveComplex 4 :=
  ⟨_, _, B.component.image_integral, B.component.image_smooth, B.component.image_projective⟩

def U : SmoothProjectiveComplex 4 :=
  ⟨_, _, (B.component.simultaneous_geometry B.general).2.2.1,
    (B.component.simultaneous_geometry B.general).2.2.2,
    B.component.simultaneous_projective fourfoldAbelianBase_projective⟩

abbrev I : B.Z.scheme.IdealSheafData := componentCenterIdeal a₆ B.f B.V
abbrev J : B.U.scheme.IdealSheafData := componentStrictCenterIdeal a₆ B.f B.V
abbrev E : B.U.scheme.IdealSheafData := componentVertexIdeal a₆ B.f B.V

def Y : SmoothProjectiveComplex 4 :=
  ⟨B.I.blowup, _, (B.component.blowup_geometry B.general B.z B.mem).2.1,
    (B.component.blowups_smooth B.general B.z B.mem).1,
    B.component.blownUpIncidence_projective⟩

def W : SmoothProjectiveComplex 4 :=
  ⟨B.J.blowup, _, (B.component.blowup_geometry B.general B.z B.mem).2.2.2.1,
    (B.component.blowups_smooth B.general B.z B.mem).2,
    B.component.commonRoof_projective fourfoldAbelianBase_projective⟩

abbrev bX : B.U.scheme ⟶ B.X.scheme := simultaneousComponentToRow a₆ B.f B.V
abbrev bZ : B.U.scheme ⟶ B.Z.scheme := simultaneousComponentToImage a₆ B.f B.V
abbrev π : B.Y.scheme ⟶ B.Z.scheme := B.I.blowupToBase
abbrev μ : B.W.scheme ⟶ B.U.scheme := B.J.blowupToBase
abbrev p : B.W.scheme ⟶ B.X.scheme := B.μ ≫ B.bX
abbrev D : B.Y.scheme.IdealSheafData := B.I.comap B.π
abbrev F : B.W.scheme.IdealSheafData := B.J.comap B.μ

theorem bZ_over : B.bZ ≫ B.Z.toBase = B.U.toBase :=
  morphismRestrict_ι_assoc _ _ _

theorem bX_over : B.bX ≫ B.X.toBase = B.U.toBase := by
  rw [← B.bZ_over]
  simpa only [Category.assoc] using! ((simultaneousComponent_cartesian a₆ B.f B.V).w_assoc a₆).symm

theorem p_over : B.p ≫ B.X.toBase = B.W.toBase := by
  rw [p, Category.assoc, bX_over]
  rfl

theorem p_modification : IsModification B.p :=
  (B.component.blowup_geometry B.general B.z B.mem).2.2.2.2

theorem exists_target_map :
    ∃ q : B.W.scheme ⟶ B.Y.scheme, IsModification q ∧ q ≫ B.Y.toBase = B.W.toBase ∧
      q ≫ B.π = B.μ ≫ B.bZ ∧ B.D.comap q = B.E.comap B.μ * B.F := by
  obtain ⟨q, hq, _, hc, ht⟩ := B.component.common_modification B.general B.z B.mem
  refine ⟨q, hq, ?_, hc, ht⟩
  change q ≫ B.π ≫ B.Z.toBase = B.W.toBase
  rw [← Category.assoc, hc, Category.assoc, B.bZ_over]
  rfl

theorem E_effective : B.E.IsEffectiveCartier := B.general.componentVertex_effective a₆ B.V
theorem D_effective : B.D.IsEffectiveCartier := B.I.isEffectiveCartier_comap_blowupToBase
theorem F_effective : B.F.IsEffectiveCartier := B.J.isEffectiveCartier_comap_blowupToBase

end AbelianFourfoldModel

/-- A common smooth integral projective fourfold roof for the actual
matrix construction, including the scheme-theoretic total transform. -/
theorem exists_abelian_fourfold_roof :
    ∃ (B : AbelianFourfoldModel) (q : B.W.scheme ⟶ B.Y.scheme),
      IsModification B.p ∧ IsModification q ∧ B.p ≫ B.X.toBase = B.W.toBase ∧
      q ≫ B.Y.toBase = B.W.toBase ∧ q ≫ B.π = B.μ ≫ B.bZ ∧
      B.D.comap q = B.E.comap B.μ * B.F ∧ B.F.IsEffectiveCartier := by
  obtain ⟨B⟩ := AbelianFourfoldModel.exists_model
  obtain ⟨q, hq, ho, hc, ht⟩ := B.exists_target_map
  exact ⟨B, q, B.p_modification, hq, B.p_over, ho, hc, ht, B.F_effective⟩

end DKInequality.ProjectiveFourfold
