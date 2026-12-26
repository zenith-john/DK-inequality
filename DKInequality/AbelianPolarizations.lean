module

public import DKInequality.AbelianBases
public import DKInequality.ProjectiveProducts
public import DKInequality.LineBundleProducts
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel

/-! The external tensor products of the cubic hyperplane line bundle on the abelian bases. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

public section

namespace DKInequality

noncomputable section
universe u

private abbrev Cubic := baseWeierstrassCurve.toProjective

private def cubicCoordinates : (Fin 3 → ℂ) →ₗ[ℂ] Cubic.grading 1 :=
  (Pi.basisFun ℂ (Fin 3)).constr ℂ fun i ↦ ⟨Cubic.coord i, Cubic.coord_mem_grading i⟩

private def cubicPresentation :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 3 → ℂ) →+*ᵍ Cubic.grading :=
  _root_.SymmetricAlgebra.gradedLift ℂ Cubic.grading cubicCoordinates

private theorem cubicPresentation_surjective : Function.Surjective cubicPresentation := by
  apply _root_.SymmetricAlgebra.gradedLift_surjective
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {Cubic.polynomial})
  have h : Algebra.adjoin ℂ (Set.range Cubic.coord) = ⊤ := by
    rw [show Set.range Cubic.coord = q '' Set.range MvPolynomial.X by
      rw [← Set.range_comp]; rfl, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact q.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ _)
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.basisFun ℂ (Fin 3) i, ?_⟩
  simp [cubicCoordinates]

private def cubicEmbedding : baseWeierstrassCurve.projModel ⟶
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 3 → ℂ)) :=
  Proj.map cubicPresentation (HomogeneousIdeal.irrelevant_le_map_of_surjective _
    cubicPresentation_surjective)

private instance : IsClosedImmersion cubicEmbedding :=
  Proj.isClosedImmersion_map _ _ cubicPresentation_surjective

private theorem cubicEmbedding_over :
    cubicEmbedding ≫ TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 3 → ℂ) =
      baseWeierstrassCurve.projModelOver := by
  have hBase : Proj.toSpecCoeff Cubic.grading = baseWeierstrassCurve.projModelOver := by
    rw [Proj.toSpecCoeff_def, WeierstrassCurve.projModelOver]
    congr 2
    ext r
    simpa only [RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv] using
      congrArg Subtype.val (Cubic.gradingZeroEquiv_apply r).symm
  rw [← hBase, TauCeti.SymmetricAlgebra.projToSpec_def, cubicEmbedding]
  simpa only [cubicPresentation, Proj.toSpecCoeff_def] using
    Proj.map_toSpecCoeff _ _ _ (fun r ↦
      _root_.SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap ℂ Cubic.grading cubicCoordinates r)

/-- The projective cubic underlying the abelian bases is projective over ℂ. -/
instance : baseWeierstrassCurve.projModel.IsProjectiveOver ℂ := by
  let : cubicEmbedding.IsOver (Spec (.of ℂ)) := ⟨cubicEmbedding_over⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ cubicEmbedding

/-- Projectivity of the underlying scheme with the abelian variety's structure map. -/
abbrev abelianVarietyOver {k : Type u} [Field k] (A : AbelianVariety k) :
    A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩

theorem abelianVariety_prod_projective {k : Type u} [Field k] (A B : AbelianVariety k)
    (hA : @Scheme.IsProjectiveOver k _ A.toScheme (abelianVarietyOver A))
    (hB : @Scheme.IsProjectiveOver k _ B.toScheme (abelianVarietyOver B)) :
    @Scheme.IsProjectiveOver k _ (A.prod B).toScheme (abelianVarietyOver (A.prod B)) := by
  let e := (eqToIso (AbelianVariety.prod_toScheme A B)).hom
  let base : (pullback A.toOver.hom B.toOver.hom).Over (Spec (.of k)) :=
    ⟨pullback.fst _ _ ≫ A.toOver.hom⟩
  have : (pullback A.toOver.hom B.toOver.hom).IsProjectiveOver k :=
    @isProjectiveOver_pullback_of_over k _ A.toScheme B.toScheme
      (abelianVarietyOver A) (abelianVarietyOver B) hA hB base rfl
  let _ : (A.prod B).toScheme.Over (Spec (.of k)) := abelianVarietyOver (A.prod B)
  have : IsIso e := by dsimp [e]; infer_instance
  have he : e.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    change e ≫ (A.toOver ⊗ B.toOver).hom = (A.prod B).toOver.hom
    have hw := Over.w (eqToHom (AbelianVariety.prod_toOver A B))
    rw [Over.eqToHom_left] at hw
    exact hw
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k e

theorem baseEllipticCurve_projective :
    @Scheme.IsProjectiveOver ℂ _ baseEllipticCurve.toScheme (abelianVarietyOver baseEllipticCurve) := by
  let e : baseEllipticCurve.toScheme ⟶ baseWeierstrassCurve.projModel :=
    (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom
  let _ : baseEllipticCurve.toScheme.Over (Spec (.of ℂ)) := abelianVarietyOver baseEllipticCurve
  have : IsIso e :=
    inferInstanceAs (IsIso (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom)
  have : e.IsOver (Spec (.of ℂ)) := by
    refine ⟨?_⟩
    change e ≫ baseWeierstrassCurve.projModelOver = baseEllipticCurve.toOver.hom
    have hw := Over.w (eqToHom baseWeierstrassCurve.toAbelianVariety_toOver)
    rw [Over.eqToHom_left] at hw
    exact hw
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ e

/-- The abelian threefold in the manuscript is projective over ℂ. -/
theorem threefoldAbelianBase_projective :
    @Scheme.IsProjectiveOver ℂ _ threefoldAbelianBase.toScheme (abelianVarietyOver threefoldAbelianBase) :=
  abelianVariety_prod_projective _ _
    (abelianVariety_prod_projective _ _ baseEllipticCurve_projective baseEllipticCurve_projective)
    baseEllipticCurve_projective

/-- The abelian sixfold in the manuscript is projective over ℂ. -/
theorem fourfoldAbelianBase_projective :
    @Scheme.IsProjectiveOver ℂ _ fourfoldAbelianBase.toScheme (abelianVarietyOver fourfoldAbelianBase) :=
  abelianVariety_prod_projective _ _ threefoldAbelianBase_projective threefoldAbelianBase_projective

@[expose] def cubicHyperplane : InvertibleSheaf baseWeierstrassCurve.projModel :=
  let C := baseWeierstrassCurve.toProjective
  ⟨Proj.twistingSheaf C.grading 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top C.coord C.coord_mem_grading
      (Proj.iSup_basicOpen_eq_top _ _ C.irrelevant_le_span_range_coord) 1⟩

/-- The hyperplane bundle of the plane cubic, transported to the elliptic group scheme. -/
@[expose] def baseEllipticHyperplane : InvertibleSheaf baseEllipticCurve.toScheme :=
  (InvertibleSheaf.pullback (eqToHom baseWeierstrassCurve.toAbelianVariety_toScheme)).obj
    cubicHyperplane

theorem baseEllipticHyperplane_hasAffineNonvanishingCover :
    HasAffineNonvanishingCover baseEllipticHyperplane := by
  have h : HasAffineNonvanishingCover cubicHyperplane := by
    have hcover := Proj.iSup_basicOpen_eq_top _ _ Cubic.irrelevant_le_span_range_coord
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
    let c : Cubic.grading 1 := ⟨Cubic.coord i, Cubic.coord_mem_grading i⟩
    let s := Proj.toTwistingSheaf Cubic.grading (rfl : (1 : ℤ) = 1) ⊤ c
    have hD : cubicHyperplane.obj.nonvanishingLocus s =
        Proj.basicOpen Cubic.grading (c : Cubic.CoordinateRing) := by
      exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
        Cubic.coord Cubic.coord_mem_grading hcover 1 c
    exact ⟨s, hD ▸ hi, hD ▸ Proj.isAffineOpen_basicOpen _ _ c.property one_pos⟩
  exact h.pullback (eqToHom baseWeierstrassCurve.toAbelianVariety_toScheme)

theorem baseEllipticHyperplane_globallyGenerated : baseEllipticHyperplane.IsGloballyGenerated := by
  have h := Proj.isGloballyGenerated_twistingSheaf Cubic.coord Cubic.coord_mem_grading
    (Proj.iSup_basicOpen_eq_top _ _ Cubic.irrelevant_le_span_range_coord) 1
  exact h.pullback (eqToHom baseWeierstrassCurve.toAbelianVariety_toScheme)

@[expose] def prodHyperplane (A B : AbelianVariety ℂ) (L : InvertibleSheaf A.toScheme)
    (M : InvertibleSheaf B.toScheme) : InvertibleSheaf (A.prod B).toScheme :=
  let f := eqToHom (AbelianVariety.prod_toScheme A B)
  let p := f ≫ pullback.fst A.toOver.hom B.toOver.hom
  let q := f ≫ pullback.snd A.toOver.hom B.toOver.hom
  InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj L)
    ((InvertibleSheaf.pullback q).obj M)

private theorem prodHyperplane_globallyGenerated (A B : AbelianVariety ℂ)
    {L : InvertibleSheaf A.toScheme} {M : InvertibleSheaf B.toScheme}
    (hL : L.IsGloballyGenerated) (hM : M.IsGloballyGenerated) :
    (prodHyperplane A B L M).IsGloballyGenerated :=
  (hL.pullback _).tensorProduct (hM.pullback _)

private theorem prodHyperplane_hasAffineNonvanishingCover (A B : AbelianVariety ℂ)
    {L : InvertibleSheaf A.toScheme} {M : InvertibleSheaf B.toScheme}
    (hL : HasAffineNonvanishingCover L) (hM : HasAffineNonvanishingCover M) :
    HasAffineNonvanishingCover (prodHyperplane A B L M) := by
  let e := eqToIso (AbelianVariety.prod_toScheme A B)
  let f := A.toOver.hom
  let g := B.toOver.hom
  have h : IsPullback (e.hom ≫ pullback.fst f g) (e.hom ≫ pullback.snd f g) f g :=
    IsPullback.of_iso_pullback ⟨by simp only [Category.assoc, pullback.condition]⟩ e rfl rfl
  exact exteriorProduct_hasAffineNonvanishing h hL hM

/-- The external product of the three hyperplane bundles on the threefold base. -/
@[expose] def threefoldHyperplane : InvertibleSheaf threefoldAbelianBase.toScheme :=
  prodHyperplane (baseEllipticCurve.prod baseEllipticCurve) baseEllipticCurve
    (prodHyperplane baseEllipticCurve baseEllipticCurve baseEllipticHyperplane baseEllipticHyperplane)
    baseEllipticHyperplane

/-- The external product of the six hyperplane bundles on the sixfold base. -/
@[expose] def fourfoldHyperplane : InvertibleSheaf fourfoldAbelianBase.toScheme :=
  prodHyperplane threefoldAbelianBase threefoldAbelianBase threefoldHyperplane threefoldHyperplane

theorem threefoldHyperplane_globallyGenerated : threefoldHyperplane.IsGloballyGenerated :=
  prodHyperplane_globallyGenerated _ _ (prodHyperplane_globallyGenerated _ _
    baseEllipticHyperplane_globallyGenerated baseEllipticHyperplane_globallyGenerated)
    baseEllipticHyperplane_globallyGenerated

theorem fourfoldHyperplane_globallyGenerated : fourfoldHyperplane.IsGloballyGenerated :=
  prodHyperplane_globallyGenerated _ _
    threefoldHyperplane_globallyGenerated threefoldHyperplane_globallyGenerated

theorem threefoldHyperplane_hasAffineNonvanishingCover :
    HasAffineNonvanishingCover threefoldHyperplane :=
  prodHyperplane_hasAffineNonvanishingCover _ _ (prodHyperplane_hasAffineNonvanishingCover _ _
    baseEllipticHyperplane_hasAffineNonvanishingCover baseEllipticHyperplane_hasAffineNonvanishingCover)
    baseEllipticHyperplane_hasAffineNonvanishingCover

theorem fourfoldHyperplane_hasAffineNonvanishingCover :
    HasAffineNonvanishingCover fourfoldHyperplane :=
  prodHyperplane_hasAffineNonvanishingCover _ _
    threefoldHyperplane_hasAffineNonvanishingCover threefoldHyperplane_hasAffineNonvanishingCover

theorem threefoldHyperplane_ample : (LineBundleClass.mk threefoldHyperplane).IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace threefoldAbelianBase.toOver.hom
  exact threefoldHyperplane_hasAffineNonvanishingCover.isAmple

theorem fourfoldHyperplane_ample : (LineBundleClass.mk fourfoldHyperplane).IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace fourfoldAbelianBase.toOver.hom
  exact fourfoldHyperplane_hasAffineNonvanishingCover.isAmple

end
end DKInequality
