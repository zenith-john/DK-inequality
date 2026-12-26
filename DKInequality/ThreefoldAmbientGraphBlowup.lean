module

public import DKInequality.ThreefoldAmbientGraphChart

/-! Identifying the global blowup from common local models over target charts. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

public section
noncomputable section

namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Common local models for a morphism and a blowup give the global comparison
via the universal property of the blowup. -/
theorem exists_blowupIso_of_commonLocalModels {X Z : Scheme.{u}} (J : X.IdealSheafData)
    (f : Z ⟶ X)
    (h : ∀ x : X, ∃ (U M : Scheme.{u}) (θ : U ⟶ X) (_ : IsOpenImmersion θ),
      x ∈ Set.range θ ∧ ∃ (p : M ⟶ U) (l : M ⟶ Z) (r : M ⟶ J.blowup),
        IsPullback l p f θ ∧ IsPullback r p J.blowupToBase θ) :
    ∃ e : Z ≅ J.blowup, e.hom ≫ J.blowupToBase = f := by
  have cartier : (J.comap f).IsEffectiveCartier := by
    apply (J.comap f).isEffectiveCartier_of_forall_exists_isOpenImmersion
    intro z
    obtain ⟨U, M, θ, hθ, hz, p, l, r, hl, hr⟩ := h (f z)
    refine ⟨M, l, MorphismProperty.of_isPullback hl.flip hθ, ?_, ?_⟩
    · change z ∈ f ⁻¹' Set.range θ at hz
      rw [← Scheme.Pullback.range_fst] at hz
      obtain ⟨w, hw⟩ := hz
      exact ⟨hl.isoPullback.inv w, by
        rw [← Scheme.Hom.comp_apply, hl.isoPullback_inv_fst, hw]⟩
    · rw [← Scheme.IdealSheafData.comap_comp, hl.w, ← hr.w,
        Scheme.IdealSheafData.comap_comp]
      have : IsOpenImmersion r := MorphismProperty.of_isPullback hr.flip hθ
      exact J.isEffectiveCartier_comap_blowupToBase.comap r
  let g := J.blowupLift f cartier
  have hg : g ≫ J.blowupToBase = f := J.blowupLift_blowupToBase f cartier
  have gIso : IsIso g := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
    intro y
    obtain ⟨U, M, θ, hθ, hy, p, l, r, hl, hr⟩ := h (J.blowupToBase y)
    have hrOpen : IsOpenImmersion r := MorphismProperty.of_isPullback hr.flip hθ
    have hy' : y ∈ r.opensRange := by
      change y ∈ Set.range r
      change y ∈ J.blowupToBase ⁻¹' Set.range θ at hy
      rw [← Scheme.Pullback.range_fst] at hy
      obtain ⟨w, hw⟩ := hy
      exact ⟨hr.isoPullback.inv w, by
        rw [← Scheme.Hom.comp_apply, hr.isoPullback_inv_fst, hw]⟩
    have hbase : (l ≫ g) ≫ J.blowupToBase = r ≫ J.blowupToBase := by
      rw [Category.assoc, hg, hl.w, hr.w]
    have hc : l ≫ g = r := by
      refine J.blowup_hom_ext hbase ?_
      rw [hbase, Scheme.IdealSheafData.comap_comp]
      exact J.isEffectiveCartier_comap_blowupToBase.comap r
    have hp : IsPullback l (𝟙 _) g r :=
      IsPullback.of_bot (by simpa only [Category.id_comp, hg] using hl)
        (hc.trans (Category.id_comp r).symm) hr
    have hs : IsIso (pullback.snd g r) := by
      rw [← isIso_comp_left_iff hp.isoPullback.hom, hp.isoPullback_hom_snd]
      infer_instance
    exact ⟨r.opensRange, hy', ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (morphismRestrictOpensRange g r)).mpr hs⟩
  exact ⟨asIso g, hg⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient graph of the elementary transformation is the blowup
of its target along the target center. -/
theorem threefoldAmbientTransformGraph_iso_targetCenterBlowup
    {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    let J := threefoldTargetCenterIdeal o m a b hV
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ J.blowup,
      e.hom ≫ J.blowupToBase = threefoldAmbientTransformGraphToTarget o m a b hV := by
  intro J
  apply exists_blowupIso_of_commonLocalModels
  intro y
  let π := threefoldTargetProjection o m a b hV
  obtain ⟨U, hU, c, hI⟩ :=
    threefoldElementaryKernel_exists_CartierChart o (threefoldExceptionalTwist o m) a b hab (π y)
  let C₀ : (threefoldBlownUpBase o).AffineZariskiSite := ⟨U.val, U.property⟩
  let R := Γ(threefoldBlownUpBase o, U.val)
  obtain ⟨v, _, l, ⟨h0, _⟩, hJ0, ℓG, ℓJ, hG, hJ⟩ :=
    threefoldAmbientTransformGraph_chartModels o m a b hV U c hI
  let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v
  obtain ⟨j, hj⟩ := threefoldTargetPolynomialCharts_cover o m a b hV C₀ v y hU
  fin_cases j
  · let pf := (J.comap (θ 0)).blowupToBase
    have : IsIso pf := (J.comap (θ 0)).isIso_blowupToBase_iff.mpr (by rw [hJ0]; simp)
    let r := inv pf ≫ J.blowupMap (θ 0)
    have hr : IsPullback r (𝟙 _) J.blowupToBase (θ 0) := by
      refine (J.isPullback_blowupMap_of_flat (θ 0)).flip.of_iso'
        (asIso pf).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp [r]
      · exact (IsIso.inv_hom_id pf).trans (Category.comp_id _).symm
      · simp
      · simp
    exact ⟨Spec (.of R[X]), Spec (.of R[X]), θ 0, inferInstance, hj, 𝟙 _, l, r, h0, hr⟩
  · exact ⟨Spec (.of R[X]), _, θ 1, inferInstance, hj, _, ℓG, ℓJ, hG, hJ⟩

end DKInequality
