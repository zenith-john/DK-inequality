module

public import DKInequality.FourfoldCenterQuadratic
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! The normal line of the vertex curve in the image center. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem quad_class {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (L M : InvertibleSheaf X) (s : LineSection L) (t : LineSection M)
    (ht : (sectionZeroIdeal M t).IsEffectiveCartier)
    (he : I * (sectionZeroIdeal M t) ^ 2 = sectionZeroIdeal L s) :
    LineBundleClass.mk hI.toInvertibleSheaf =
      (LineBundleClass.mk L)⁻¹ * (LineBundleClass.mk M) ^ 2 := by
  have hp := TauCeti.isEffectiveCartier_pow ht 2
  have h := TauCeti.isEffectiveCartier_mul hI hp
  have hs : (sectionZeroIdeal L s).IsEffectiveCartier := he ▸ h
  have := ht.isSchemeTheoreticallyDominant_support_compl_ι
  obtain ⟨x⟩ := (Scheme.Opens.ι (sectionZeroIdeal M t).support.compl).denseRange.nonempty
  have := hs.isSchemeTheoreticallyDominant_support_compl_ι
  obtain ⟨y⟩ := (Scheme.Opens.ι (sectionZeroIdeal L s).support.compl).denseRange.nonempty
  obtain ⟨_, hm⟩ := row_section_class M t x.val x.property
  obtain ⟨_, hl⟩ := row_section_class L s y.val y.property
  have hh := LineBundleClass.mk_toInvertibleSheaf_congr h hs he
  rw [LineBundleClass.mk_toInvertibleSheaf_mul hI hp,
    LineBundleClass.mk_toInvertibleSheaf_pow ht, hm, hl, inv_pow] at hh
  exact mul_inv_eq_iff_eq_mul.mp hh

namespace AbelianFourfoldModel
local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "P₁" => Proj (projectiveGrading ℂ 1)
attribute [local instance] proper_base_for_plane

variable (B : AbelianFourfoldModel)

/-- Choose the connected component of an open isolating this vertex. -/
theorem centerLine_neighborhood :
    ∃ (T : Scheme.{0}) (j : T ⟶ B.I.subscheme) (u : P₁ ⟶ T),
      IsOpenImmersion j ∧ IsIntegral T ∧ IsLocallyNoetherian T ∧ u ≫ j = B.centerLine ∧
      B.centerLine.ker.comap j = (vertexIdeal B.f).comap (j ≫ B.centerToBase) := by
  obtain ⟨V, hv, _, he⟩ := B.exists_isolated_plane_open ⊤ (by trivial)
  let U := B.centerToBase ⁻¹ᵁ V.val
  have hr : Set.range B.centerLine ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change B.centerToBase (B.centerLine x) ∈ V.val
    rw [← Scheme.Hom.comp_apply, B.centerLine_cartesian.w, Scheme.Hom.comp_apply,
      B.vertexPoint_apply]
    exact hv
  let v := IsOpenImmersion.lift U.ι B.centerLine hr
  have hsm := B.I_smoothDimension
  have : Smooth (B.I.subschemeι ≫ B.Z.toBase) := SmoothOfRelativeDimension.smooth 2 _
  let p := U.ι ≫ B.I.subschemeι ≫ B.Z.toBase
  have : Smooth p := by unfold p; infer_instance
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨x⟩ := (inferInstance : Nonempty (P₁))
  let W := U.toScheme.connectedComponentOpen (v x)
  have hw : Set.range v ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι, Scheme.coe_connectedComponentOpen]
    exact (isPreconnected_range v.continuous).subset_connectedComponent ⟨x, rfl⟩
  let j := W.ι ≫ U.ι
  let u := IsOpenImmersion.lift W.ι v hw
  have : IsLocallyNoetherian W.toScheme := LocallyOfFiniteType.isLocallyNoetherian (W.ι ≫ p)
  have : ConnectedSpace W.toScheme := Scheme.connectedSpace_connectedComponentOpen _ _
  have : ∀ x : W.toScheme, IsRegularLocalRing (W.toScheme.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (W.ι ≫ p)
  refine ⟨W.toScheme, j, u, inferInstanceAs (IsOpenImmersion (W.ι ≫ U.ι)),
    isIntegral_of_connected_of_isRegularLocalRing_stalk _, inferInstance, ?_, ?_⟩
  · rw [show j = W.ι ≫ U.ι from rfl, ← Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac]
  · have ht : Set.range (j ≫ B.centerToBase) ⊆ Set.range V.property.fromSpec := by
      rw [V.property.range_fromSpec]
      rintro _ ⟨y, rfl⟩
      exact (W.ι y).property
    let g := IsOpenImmersion.lift V.property.fromSpec (j ≫ B.centerToBase) ht
    have hg : g ≫ V.property.fromSpec = j ≫ B.centerToBase := IsOpenImmersion.lift_fac _ _ _
    rw [ker_eq_comap_of_isPullback _ B.centerLine_cartesian, ← comap_comp, ← hg, comap_comp,
      comap_comp, comap_fromSpec_eq_ofIdealTop, comap_fromSpec_eq_ofIdealTop, he]

theorem centerLine_conormal_class :
    LineBundleClass.pullback B.centerLine (LineBundleClass.mk B.centerLine_effective.toInvertibleSheaf) =
      LineBundleClass.mk (projectiveOOne ℂ 1) ^ 2 := by
  obtain ⟨T, j, u, hj, hi, hn, hu, he⟩ := B.centerLine_neighborhood
  let p := j ≫ B.centerDirection
  let b := j ≫ B.centerToBase
  have hp : u ≫ p = 𝟙 _ := by rw [show p = j ≫ B.centerDirection from rfl, ← Category.assoc, hu, centerLine_direction]
  have : Surjective p := ⟨fun x ↦ ⟨u x, by rw [← Scheme.Hom.comp_apply, hp]; rfl⟩⟩
  have ht := (rulingIdeal_class p 0).1
  rw [rulingIdeal, sectionZeroIdeal_comap] at ht
  have eq := congrArg (fun K : B.I.subscheme.IdealSheafData ↦ K.comap j) B.center_vertex_square
  rw [comap_mul, comap_pow, rulingIdeal, centerEntry, ← comap_comp, ← comap_comp,
    ← comap_comp, ← he, sectionZeroIdeal_comap, sectionZeroIdeal_comap] at eq
  have hc := quad_class _ (B.centerLine_effective.comap j) _ _ _ _ ht eq
  rw [← B.centerLine_effective.pullback_mk_toInvertibleSheaf (B.centerLine_effective.comap j),
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk] at hc
  have hf : u ≫ b = projectiveSpaceMap ℂ 1 ≫ B.vertexPoint := by
    rw [show b = j ≫ B.centerToBase from rfl, ← Category.assoc, hu, B.centerLine_cartesian.w]
  have h0 : LineBundleClass.pullback B.vertexPoint (LineBundleClass.mk fourfoldHyperplane) = 1 :=
    Subsingleton.elim _ _
  conv_lhs => arg 1; rw [← hu]
  rw [← LineBundleClass.pullback_comp, hc, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, pow_two, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hf, hp,
    ← LineBundleClass.pullback_comp, h0, LineBundleClass.pullback_one, inv_one, one_mul,
    LineBundleClass.pullback_id, pow_two]

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
