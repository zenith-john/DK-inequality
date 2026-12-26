module

public import DKInequality.ThreefoldAmbientInverseGraph
public import DKInequality.ProjectiveLineScaledChart
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion


/-! Affine models for the other projection of an elementary-transform graph. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Polynomial

public section
noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

set_option quotPrecheck false
local notation "B" => threefoldBlownUpBase o
local notation "D" => (threefoldTransformOpen o).toScheme
local notation "j₀" => (threefoldTransformOpen o).ι
local notation "Q₀" => threefoldAmbientDual o
local notation "Qopen₀" => ((QuasicoherentSheaf.pullback j₀).obj Q₀)

variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

local notation "V" => (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ :
  FiniteLocallyFreeSheaf B)
local notation "Q" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V))
local notation "Qopen" => ((QuasicoherentSheaf.pullback j₀).obj Q)
local notation "A" => threefoldTargetAlgebra o m a b hV
local notation "π" => (A).obj.relativeProjToBase
local notation "Yopen" => threefoldTargetTransformOpen o m a b hV

set_option backward.isDefEq.respectTransparency false in
/-- Use the target trivialization with the opposite ordering of coordinates,
so that the local graph for the inverse transform has the same Rees model. -/
@[expose] def threefoldReversedTargetChart (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)) :
    projectiveLine Γ(B, U.toOpens) ⟶ threefoldTarget o m a b hV :=
  (projectiveLineReverse _).hom ≫ (symmetricBasisProjIso Q U v).inv ≫
    (A).obj.relativeProjCover.f U

set_option backward.isDefEq.respectTransparency false in
theorem threefoldReversedTargetChart_cartesian (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)) :
    let R := Γ(B, U.toOpens)
    IsPullback (threefoldReversedTargetChart o m a b hV U v)
      (projectiveLine R ↘ Spec (.of R)) π U.property.fromSpec := by
  intro R
  let P := ((gradedSymmetricAlgebra B).obj Q).obj
  let d := symmetricBasisProjIso Q U v ≪≫ (projectiveLineReverse R).symm
  have hd : d.hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      Proj.toSpecCoeff (P.gradedSectionsGrading U.toOpens) := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom,
      ← projectiveLineReverse_over R, Iso.inv_hom_id_assoc]
    change ((symmetricSectionsProjIso Q U.property).hom ≫
      (Proj.symmetricAlgebraMapIso _ v.equivFun.symm).hom) ≫ _ = _
    rw [Category.assoc, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    erw [Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over Q U.property
  refine (P.isPullback_relativeProjCover U).flip.of_iso' d.symm (Iso.refl _) U.property.isoSpec.symm
    (Iso.refl _) ?_ ?_ (by simp; rfl) ?_
  · simp only [threefoldReversedTargetChart, d, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Iso.refl_hom, Category.comp_id, Category.assoc]
    rfl
  · have h := (congrArg (d.inv ≫ ·) hd).symm.trans (Iso.inv_hom_id_assoc _ _)
    exact congrArg (· ≫ U.property.isoSpec.inv) h
  · rw [Iso.refl_hom, Category.comp_id]
    exact (IsAffineOpen.isoSpec_inv_ι U.property).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Over the ambient bundle the graph has the Rees model on chart zero and
the identity model on chart one, with both projections specified. -/
theorem threefoldAmbientTransformGraph_inverse_models (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let f := Spec.algebraMap R R[X]
    let q := projectiveLine R ↘ Spec (.of R)
    let U' := elementaryGraphInvertibleOpen c.t
    let g := elementaryGraphOnInvertibleOpenOverBase c.t
    let hg := elementaryGraphOnInvertibleOpenOverBase_over c.t
    let G := threefoldAmbientTransformGraph o m a b hV
    let F := graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
      (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
    ∃ (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val))
      (ℓ : graphClosure f q U' g hg ⟶ G) (r : Spec (.of R[X]) ⟶ G),
      let θ := fun l ↦ projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀
      let ρ := threefoldReversedTargetChart o m a b hV C₀ v
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 ∧
      IsPullback ℓ (graphClosureFst f q U' g hg) F (θ 0) ∧
      ℓ ≫ threefoldAmbientTransformGraphToTarget o m a b hV = graphClosureSnd f q U' g hg ≫ ρ ∧
      IsPullback r (𝟙 _) F (θ 1) ∧
      r ≫ threefoldAmbientTransformGraphToTarget o m a b hV = elementaryGraphRegularChartMap c.t ≫ ρ := by
  intro C₀ R f q U' g hg G F
  obtain ⟨v₀, v, t, hv₁, ht, h⟩ := threefoldOpenTransformToAmbient_inverse_cartierChart_adapted o m a b hV U c hI
  let θ := fun l ↦ projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀
  let ρ := threefoldReversedTargetChart o m a b hV C₀ v
  let g₀ := U'.ι ≫ elementaryGraphRegularChartMap c.t
  let hg₀ : g₀ ≫ q = U'.ι ≫ f :=
    (Category.assoc _ _ _).trans (congrArg (U'.ι ≫ ·) (elementaryGraphRegularChartMap_over c.t))
  let e := threefoldOpenChartGraphDomainIso o U c.t hI
  have hθ (l : Fin 2) : θ l ≫ threefoldAmbientProjectiveToBase o = f ≫ U.property.fromSpec := by
    unfold θ
    rw [Category.assoc, (threefoldAmbientProjectiveChart_cartesian o C₀ v₀).w,
      ← TauCeti.SymmetricAlgebra.over_eq_projToSpec, projectiveLine.polynomialChartι_over_assoc]
  have hρ : IsPullback ρ q π U.property.fromSpec :=
    threefoldReversedTargetChart_cartesian o m a b hV C₀ v
  obtain ⟨d, hd, hmap⟩ := h 0
  obtain ⟨d₁, hd₁, hmap₁⟩ := h 1
  rw [← threefoldOpenChartGraphDomainIso_hom_ι o U c.t hI] at hd hd₁
  have hψ (l : Fin 2) : projectiveLine.polynomialChartι R l ≫ ρ =
      threefoldTargetPolynomialChartι o m a b hV C₀ v l.rev := by
    unfold ρ threefoldReversedTargetChart
    rw [projectiveLine_polynomialChartι_reverse_assoc]
    rfl
  have hm : d ≫ (Yopen).ι = e.hom ≫ g ≫ ρ := by
    rw [← Category.assoc e.hom g ρ, threefoldOpenChartGraphDomainIso_comp o U c.t hI t ht,
      Category.assoc, hψ]
    exact hmap
  have hm₁ : d₁ ≫ (Yopen).ι = e.hom ≫ g₀ ≫ ρ := by
    rw [← Category.assoc e.hom g₀ ρ, threefoldOpenChartGraphDomainIso_regular_comp o U c.t hI,
      Category.assoc, hψ]
    simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), ht] at hmap₁
    exact hmap₁
  have : IsAffineHom (Yopen).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict π (threefoldTransformOpen o))
      (show IsAffineHom j₀ from inferInstance)
  have : IsSeparated (threefoldAmbientProjectiveToBase o) :=
    inferInstanceAs (IsSeparated (((gradedSymmetricAlgebra B).obj Q₀).obj.relativeProjToBase))
  obtain ⟨ℓ, hℓ, hℓ₂⟩ := exists_isPullback_graphClosureSnd_of_chartIso π (threefoldAmbientProjectiveToBase o)
    Yopen (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
    f q U' g hg (θ 0) ρ U.property.fromSpec (hθ 0) hρ d e hd hm
  obtain ⟨η, hη, hη₂⟩ := exists_isPullback_graphClosureSnd_of_chartIso π (threefoldAmbientProjectiveToBase o)
    Yopen (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
    f q U' g₀ hg₀ (θ 1) ρ U.property.fromSpec (hθ 1) hρ d₁ e hd₁ hm₁
  obtain ⟨s, hs₁, hs₂⟩ := elementaryGraph_regularChartClosure c.t c.regular
  refine ⟨v₀, v, ℓ, s.hom ≫ η, hv₁, hℓ, hℓ₂, ?_, ?_⟩
  · exact hη.of_iso' s (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (hs₁.trans (Category.comp_id _).symm) (by simp [F]) (by simp [θ])
  · rw [Category.assoc, hη₂, ← Category.assoc]
    exact congrArg (· ≫ ρ) hs₂

set_option backward.isDefEq.respectTransparency false in
/-- Glue the inverse graph along its ambient projection for a center whose
ideal has the two specified restrictions in the adapted basis. -/
theorem threefoldAmbientTransformGraph_iso_blowup_of_inverse_charts
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (J : (threefoldAmbientProjective o).IdealSheafData)
    (hJ : ∀ (U : (B).affineOpens)
      (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
        U.val) (_ : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t})
      (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val)),
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 →
      let R := Γ(B, U.val)
      let θ := fun l ↦ projectiveLine.polynomialChartι R l ≫
        threefoldAmbientProjectiveChart o ⟨U.val, U.property⟩ v₀
      J.comap (θ 0) = Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span ({C c.t, X} : Set R[X])).map (Scheme.ΓSpecIso (.of R[X])).inv.hom) ∧
      J.comap (θ 1) = ⊤) :
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ J.blowup,
      e.hom ≫ J.blowupToBase = graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
        (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) := by
  apply exists_blowupIso_of_commonLocalModels
  intro y
  obtain ⟨U, hU, c, hI⟩ := threefoldElementaryKernel_exists_CartierChart o
    (threefoldExceptionalTwist o m) a b hab (threefoldAmbientProjectiveToBase o y)
  let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
  let R := Γ(B, U.val)
  obtain ⟨v₀, v, ℓ, r, hv₁, hℓ, _, hr, _⟩ :=
    threefoldAmbientTransformGraph_inverse_models o m a b hV U c hI
  obtain ⟨h₀, h₁⟩ := hJ U c hI v₀ v hv₁
  let ρ := threefoldAmbientProjectiveChart o C₀ v₀
  let θ := fun l ↦ projectiveLine.polynomialChartι R l ≫ ρ
  have hy : y ∈ ρ.opensRange := by
    rw [← Scheme.preimage_opensRange_of_isPullback
      (threefoldAmbientProjectiveChart_cartesian o C₀ v₀).flip, C₀.property.opensRange_fromSpec]
    exact hU
  obtain ⟨z, rfl⟩ := (show y ∈ Set.range ρ from hy)
  have hz : z ∈ Set.range (projectiveLine.polynomialChartι R 0) ∪
      Set.range (projectiveLine.polynomialChartι R 1) := by
    rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]
    exact Set.mem_univ _
  obtain (⟨x, rfl⟩ | ⟨x, rfl⟩) := hz
  · obtain ⟨l, hl⟩ := elementaryCenterBlowup_graphChart J c.t c.regular (θ 0) h₀
    exact ⟨Spec (.of R[X]), _, θ 0, inferInstance, ⟨x, rfl⟩, _, ℓ, l, hℓ, hl.flip⟩
  · let pf := (J.comap (θ 1)).blowupToBase
    have : IsIso pf := (J.comap (θ 1)).isIso_blowupToBase_iff.mpr (by rw [h₁]; simp)
    let l := inv pf ≫ J.blowupMap (θ 1)
    have hl : IsPullback l (𝟙 _) J.blowupToBase (θ 1) := by
      refine (J.isPullback_blowupMap_of_flat (θ 1)).flip.of_iso'
        (asIso pf).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp [l]
      · exact (IsIso.inv_hom_id pf).trans (Category.comp_id _).symm
      · simp
      · simp
    exact ⟨Spec (.of R[X]), Spec (.of R[X]), θ 1, inferInstance, ⟨x, rfl⟩, 𝟙 _, r, l, hr, hl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport the blowup comparison back to the product presentation of the
intermediate scheme, keeping the projection to the product fixed. -/
theorem threefoldAmbientTransformGraph_iso_firstResolution_of_comap
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (h : let J := (threefoldCenterIdeal o a b hab).comap (threefoldAmbientProjectiveIsoIntermediate o).val.hom
         ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ J.blowup,
           e.hom ≫ J.blowupToBase = graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
             (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)) :
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ threefoldFirstResolution o a b hab,
      e.hom ≫ threefoldFirstResolutionToIntermediate o a b hab =
        threefoldAmbientTransformGraphToIntermediate o m a b hV := by
  let J := threefoldCenterIdeal o a b hab
  let i := (threefoldAmbientProjectiveIsoIntermediate o).val
  have : IsIso (J.blowupMap i.hom) :=
    (J.isPullback_blowupMap_of_flat i.hom).isIso_snd_of_isIso
  obtain ⟨e, he⟩ := h
  refine ⟨e ≪≫ asIso (J.blowupMap i.hom), ?_⟩
  change (e.hom ≫ J.blowupMap i.hom) ≫ J.blowupToBase = _
  rw [Category.assoc, J.blowupMap_blowupToBase, ← Category.assoc, he]
  rfl

end DKInequality