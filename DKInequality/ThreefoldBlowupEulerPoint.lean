module

public import DKInequality.ThreefoldTwistDescent
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Noetherian

/-! Local generators for the point ideal and Hartogs extension for regular
functions on the blowup of a smooth surface. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme.IdealSheafData
open scoped Polynomial

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] {S : Scheme.{0}} {p : S ⟶ Spec (.of k)}

private theorem pair_of_planeOrigin (I : S.IdealSheafData) (U : S.affineOpens)
    (f : U.val.toScheme ⟶ Spec (.of k[X][X]))
    (h : I.comap U.val.ι = (planeOrigin k).ker.comap f) :
    ∃ a b, I.ideal U = Ideal.span {a, b} := by
  have : IsAffine U.val.toScheme := U.property
  rw [comap_ι_eq_ofIdealTop I U, planeOrigin_ker, comap_ofIdealTop] at h
  have h₁ := congrArg (fun J : U.val.toScheme.IdealSheafData ↦
    J.ideal ⟨⊤, isAffineOpen_top U.val.toScheme⟩) h
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, U.val.toScheme.presheaf.map_id,
    CommRingCat.hom_id, Ideal.map_id] at h₁
  have h₂ := congrArg (Ideal.map U.val.topIso.hom.hom) h₁
  simp only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.map_id, elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at h₂
  exact ⟨_, _, h₂⟩

variable (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p]

/-- The étale plane coordinates give generators simultaneously on every
smaller affine open. Off the point the ideal is the unit ideal. -/
theorem threefoldPointIdeal_local_pair (x : S) :
    ∃ V : S.Opens, x ∈ V ∧ ∀ U : S.affineOpens, U.val ≤ V →
      ∃ a b, (threefoldPointIdeal o).ideal U = Ideal.span {a,b} := by
  by_cases hx : x ∈ Set.range o.left
  · obtain ⟨D,W,g,_,hr,_,hg⟩ := threefoldPoint_exists_etale_origin o
    let j := W.ι ≫ D.ι
    refine ⟨j.opensRange, hr hx, ?_⟩
    intro U hU
    have hu : Set.range U.val.ι ⊆ Set.range j := by
      rw [Scheme.Opens.range_ι]
      exact hU
    let a := IsOpenImmersion.lift j U.val.ι hu
    have ha : a ≫ j = U.val.ι := IsOpenImmersion.lift_fac _ _ _
    refine pair_of_planeOrigin _ U (a ≫ g) ?_
    rw [comap_comp _ a g, hg]
    exact ha ▸ (comap_comp (threefoldPointIdeal o) a j)
  · refine ⟨threefoldPointComplement o, ?_, ?_⟩
    · change x ∉ ((threefoldPointIdeal o).support : Set S)
      rw [threefoldPointIdeal_support, Set.mem_singleton_iff]
      exact fun he ↦ hx ⟨_, he.symm⟩
    intro U hU
    have he : o.left ⁻¹ᵁ U.val = ⊥ := by
      refine bot_unique fun z hz ↦ ?_
      have hs : o.left z ∈ ((threefoldPointIdeal o).support : Set S) := by
        rw [threefoldPointIdeal_eq_ker]
        exact o.left.range_subset_ker_support ⟨z, rfl⟩
      exact (hU hz hs).elim
    have : Subsingleton Γ((Over.mk (𝟙 (Spec (.of k)))).left, o.left ⁻¹ᵁ U.val) := by rw [he]; infer_instance
    refine ⟨1,1,?_⟩
    rw [Set.insert_eq_of_mem (Set.mem_singleton _),
      Ideal.span_singleton_one, threefoldPointIdeal_eq_ker, Scheme.Hom.ker_apply]
    exact top_unique fun t _ ↦ RingHom.mem_ker.mpr (Subsingleton.elim _ _)

private theorem iso_of_lift {Y Z : Scheme.{0}} (f : Y ⟶ S) (j : Z ⟶ Y)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] (u : Z ⟶ S)
    (h : j ≫ f = u) (W : S.Opens) (hu : IsIso (u.app W)) :
    IsIso (f.app W) := by
  have hh : IsIso (f.app W ≫ j.app (f ⁻¹ᵁ W)) := by
    rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app h W]
    infer_instance
  have hh' := ConcreteCategory.bijective_of_isIso (f.app W ≫ j.app (f ⁻¹ᵁ W))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y hxy
    exact hh'.injective (congrArg (j.app (f ⁻¹ᵁ W)) hxy)
  · intro y
    obtain ⟨x,hx⟩ := hh'.surjective (j.app (f ⁻¹ᵁ W) y)
    exact ⟨x, j.app_injective _ hx⟩

/-- Every regular function on the blowup over an open of the surface
comes uniquely from that open. -/
theorem threefoldBaseBlowupMap_isIso_app [IsIntegral S] [IsProper p] (W : S.Opens) :
    IsIso ((threefoldBaseBlowupMap o).app W) := by
  let I := threefoldPointIdeal o
  let q := I.blowupToBase
  let U := threefoldPointComplement o
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsProper q := inferInstanceAs (IsProper I.blowupToBase)
  have : AlgebraicGeometry.IsNoetherian I.blowup :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (q ≫ p)
  have : IsIso (q ∣_ U) := I.isIso_blowupToBase_restrict_compl_support
  have hd := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  rw [Scheme.IdealSheafData.compl_support_comap] at hd
  have : IsSchemeTheoreticallyDominant (q ⁻¹ᵁ U).ι := hd
  refine iso_of_lift q (inv (q ∣_ U) ≫ (q ⁻¹ᵁ U).ι) U.ι ?_ W
    (threefoldPointComplement_isIso_app o W)
  rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]

end DKInequality