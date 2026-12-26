module

public import DKInequality.ThreefoldTargetAmbientChart

/-! Polynomial charts of the actual open transform and their ambient restrictions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Polynomial

public section
noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)
variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

set_option quotPrecheck false
local notation "B" => threefoldBlownUpBase o
local notation "D" => (threefoldTransformOpen o).toScheme
local notation "j₀" => (threefoldTransformOpen o).ι
local notation " Q " => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual
  (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ : FiniteLocallyFreeSheaf B)))
local notation "Qopen" => ((QuasicoherentSheaf.pullback j₀).obj Q)
local notation "Qambient" => ((QuasicoherentSheaf.pullback j₀).obj
  ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o))))
local notation "A" => threefoldTargetAlgebra o m a b hV
local notation "π" => (A).obj.relativeProjToBase
local notation "Yopen" => threefoldTargetTransformOpen o m a b hV

set_option backward.isDefEq.respectTransparency false in
/-- The projective bundle of the restricted dual identifies with the actual open target. -/
@[expose] def threefoldOpenTargetComparison :
    ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProj ≅ (Yopen).toScheme :=
  relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j₀ Q) ≪≫
    (isPullback_relativeProjOpenRestrictionMap A j₀).isoPullback ≪≫
    (isPullback_morphismRestrict π (threefoldTransformOpen o)).isoPullback.symm

set_option backward.isDefEq.respectTransparency false in
theorem threefoldOpenTargetComparison_hom_ι :
    (threefoldOpenTargetComparison o m a b hV).hom ≫ (Yopen).ι =
      (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j₀ Q)).hom ≫
        relativeProjMapOfAffine A j₀ := by
  let e := relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j₀ Q)
  let hs := isPullback_relativeProjOpenRestrictionMap A j₀
  let hr := isPullback_morphismRestrict π (threefoldTransformOpen o)
  have hr' : hr.isoPullback.inv ≫ (Yopen).ι = pullback.snd j₀ π := by
    exact (congrArg (hr.isoPullback.inv ≫ ·) hr.isoPullback_hom_snd).symm.trans
      (Iso.inv_hom_id_assoc _ _)
  change e.hom ≫ (hs.isoPullback.hom ≫ hr.isoPullback.inv) ≫ (Yopen).ι =
    e.hom ≫ relativeProjMapOfAffine A j₀
  calc
    _ = e.hom ≫ hs.isoPullback.hom ≫ (hr.isoPullback.inv ≫ (Yopen).ι) := by
      simp only [Category.assoc]
    _ = e.hom ≫ relativeProjMapOfAffine A j₀ :=
      congrArg (e.hom ≫ ·) ((congrArg (hs.isoPullback.hom ≫ ·) hr').trans
        (hs.isoPullback_hom_snd.trans (relativeProjOpenRestrictionMap_eq_affine A j₀)))

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial chart of the actual open target in a basis of the pulled-back dual. -/
@[expose] def threefoldOpenTargetPolynomialChartι (U : (B).AffineZariskiSite)
    (w : Module.Basis (Fin 2) Γ(D, (affinePreimageChart j₀ U).toOpens)
      Γ((Qopen).obj, (affinePreimageChart j₀ U).toOpens)) (l : Fin 2) :
    Spec (.of (Γ(D, (affinePreimageChart j₀ U).toOpens))[X]) ⟶ (Yopen).toScheme :=
  let W := affinePreimageChart j₀ U
  projectiveLine.polynomialChartι _ l ≫ (symmetricBasisProjIso Qopen W w).inv ≫
    ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProjCover.f W ≫
    (threefoldOpenTargetComparison o m a b hV).hom

set_option backward.isDefEq.respectTransparency false in
instance (U : (B).AffineZariskiSite)
    (w : Module.Basis (Fin 2) Γ(D, (affinePreimageChart j₀ U).toOpens)
      Γ((Qopen).obj, (affinePreimageChart j₀ U).toOpens)) (l : Fin 2) :
    IsOpenImmersion (threefoldOpenTargetPolynomialChartι o m a b hV U w l) := by
  unfold threefoldOpenTargetPolynomialChartι
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The open target chart in the pulled-back adapted basis restricts the same named
polynomial coordinate from the ambient target chart. -/
theorem threefoldOpenTargetPolynomialChartι_comp (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(D, (affinePreimageChart j₀ U).toOpens)
      Γ((Qopen).obj, (affinePreimageChart j₀ U).toOpens))
    (hw : ∀ l, w l = pullbackQuasicoherentSection j₀ Q (v l)) (l : Fin 2) :
    threefoldOpenTargetPolynomialChartι o m a b hV U w l ≫ (Yopen).ι =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ((j₀).app U.toOpens).hom)) ≫
        threefoldTargetPolynomialChartι o m a b hV U v l := by
  simp only [threefoldOpenTargetPolynomialChartι, threefoldTargetPolynomialChartι,
    Category.assoc, threefoldOpenTargetComparison_hom_ι]
  exact symmetricBasisProjIso_affinePullback_polynomialChart j₀ Q U v w hw l

set_option backward.isDefEq.respectTransparency false in
theorem threefoldTargetPolynomialChartι_preimage_transformOpen (U : (B).AffineZariskiSite)
    (t : Γ(B, U.toOpens))
    (ht : (threefoldExceptionalIdeal o).ideal ⟨U.toOpens, U.property⟩ = Ideal.span {t})
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)) (l : Fin 2) :
    threefoldTargetPolynomialChartι o m a b hV U v l ⁻¹ᵁ Yopen = PrimeSpectrum.basicOpen (C t) := by
  let θ := threefoldTargetPolynomialChartι o m a b hV U v l
  let φ := Spec.map (CommRingCat.ofHom (C : Γ(B, U.toOpens) →+* (Γ(B, U.toOpens))[X]))
  have hr : (threefoldTransformOpen o) ⊓ U.toOpens = (B).basicOpen t := by
    have h := cartierComplement_image_preimage (threefoldExceptionalIdeal o) ⟨U.toOpens, U.property⟩ t ht
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h
    exact h
  change θ ⁻¹ᵁ (threefoldTargetProjection o m a b hV ⁻¹ᵁ threefoldTransformOpen o) = _
  rw [← Scheme.Hom.comp_preimage, threefoldTargetPolynomialChartι_over o m a b hV U v l,
    Scheme.Hom.comp_preimage]
  change φ ⁻¹ᵁ U.property.fromSpec ⁻¹ᵁ threefoldTransformOpen o = _
  have htop : U.property.fromSpec ⁻¹ᵁ U.toOpens = ⊤ := by
    exact (congrArg (U.property.fromSpec ⁻¹ᵁ ·) U.property.opensRange_fromSpec).symm.trans
      U.property.fromSpec.preimage_opensRange
  have hpre : U.property.fromSpec ⁻¹ᵁ threefoldTransformOpen o =
      U.property.fromSpec ⁻¹ᵁ (B).basicOpen t := by
    rw [← hr, Scheme.Hom.preimage_inf, htop, inf_top_eq]
  rw [hpre, U.property.fromSpec_preimage_basicOpen]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On each Cartier chart of the target the graph's domain pulls back to `D(C t)`.
The chart square uses the same polynomial variable on the two sides. -/
theorem threefoldOpenTargetPolynomialChartι_isPullback (U : (B).AffineZariskiSite)
    (t : Γ(B, U.toOpens))
    (ht : (threefoldExceptionalIdeal o).ideal ⟨U.toOpens, U.property⟩ = Ideal.span {t})
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(D, (affinePreimageChart j₀ U).toOpens)
      Γ((Qopen).obj, (affinePreimageChart j₀ U).toOpens))
    (hw : ∀ l, w l = pullbackQuasicoherentSection j₀ Q (v l)) (l : Fin 2) :
    IsPullback (threefoldOpenTargetPolynomialChartι o m a b hV U w l)
      (polynomialCartierComplement (threefoldExceptionalIdeal o) ⟨U.toOpens, U.property⟩ t ht)
      (Yopen).ι (threefoldTargetPolynomialChartι o m a b hV U v l) := by
  apply IsOpenImmersion.isPullback
  · exact (threefoldOpenTargetPolynomialChartι_comp o m a b hV U v w hw l).symm
  · rw [Scheme.Opens.opensRange_ι, polynomialCartierComplement_opensRange]
    exact threefoldTargetPolynomialChartι_preimage_transformOpen o m a b hV U t ht v l

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial chart of the Cartier complement is identified with the
domain of the elementary affine graph, over the same ambient affine scheme. -/
def threefoldOpenChartGraphDomainIso (U : (B).affineOpens) (t : Γ(B, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t}) :
    Spec (.of (Γ(D, j₀ ⁻¹ᵁ U.val))[X]) ≅ (elementaryGraphInvertibleOpen t).toScheme :=
  IsOpenImmersion.isoOfRangeEq (polynomialCartierComplement (threefoldExceptionalIdeal o) U t ht)
    (elementaryGraphInvertibleOpen t).ι (by
      simp only [← Scheme.Hom.coe_opensRange, polynomialCartierComplement_opensRange,
        Scheme.Opens.opensRange_ι, elementaryGraphInvertibleOpen])

set_option backward.isDefEq.respectTransparency false in
theorem threefoldOpenChartGraphDomainIso_hom_ι (U : (B).affineOpens) (t : Γ(B, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t}) :
    (threefoldOpenChartGraphDomainIso o U t ht).hom ≫ (elementaryGraphInvertibleOpen t).ι =
      polynomialCartierComplement (threefoldExceptionalIdeal o) U t ht := by
  unfold threefoldOpenChartGraphDomainIso
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The normalized `x/t` formula on the affine graph uses exactly the localized
coordinate and coefficient map of the Cartier complement chart. -/
theorem threefoldOpenChartGraphDomainIso_comp (U : (B).affineOpens) (t : Γ(B, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t})
    (c : Γ(D, j₀ ⁻¹ᵁ U.val)ˣ) (hc : (c : Γ(D, j₀ ⁻¹ᵁ U.val)) = (j₀).app U.val t) :
    let R := Γ(B, U.val)
    let T := Γ(D, j₀ ⁻¹ᵁ U.val)
    (threefoldOpenChartGraphDomainIso o U t ht).hom ≫ elementaryGraphOnInvertibleOpenOverBase t =
      Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : T →+* T[X]).comp ((j₀).app U.val).hom)
        (C (↑c⁻¹ : T) * X))) ≫ projectiveLine.polynomialChartι R 1 := by
  intro R T
  let e := basicOpenIsoSpecAway (R := CommRingCat.of R[X]) (C t)
  let : Algebra R T := ((j₀).app U.val).hom.toAlgebra
  have : IsLocalization.Away t T := isLocalization_cartierComplement (threefoldExceptionalIdeal o) U t ht
  let : Algebra R[X] T[X] := (mapRingHom (algebraMap R T)).toAlgebra
  have hT : IsLocalization.Away (C t) T[X] :=
    isLocalization_polynomialCartierComplement (threefoldExceptionalIdeal o) U t ht
  let f := IsLocalization.algEquiv (Submonoid.powers (C t)) (Localization.Away (C t)) T[X]
  have h : (threefoldOpenChartGraphDomainIso o U t ht).hom =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ e.inv := by
    apply (cancel_mono (elementaryGraphInvertibleOpen t).ι).mp
    rw [threefoldOpenChartGraphDomainIso_hom_ι, Category.assoc]
    have he : e.inv ≫ (elementaryGraphInvertibleOpen t).ι =
        Spec.map (CommRingCat.ofHom (algebraMap R[X] (Localization.Away (C t)))) := by
      have h := basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R[X]) (C t)
      exact (congrArg (e.inv ≫ ·) h).symm.trans (Iso.inv_hom_id_assoc _ _)
    rw [he, ← Spec.map_comp, polynomialCartierComplement]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r ↦ (f.commutes r).symm
  rw [h, Category.assoc]
  exact elementaryGraphOnInvertibleOpenOverBase_localized t c hc

set_option backward.isDefEq.respectTransparency false in
/-- The `[1:ty]` formula restricts using the same polynomial coordinate as
the Cartier complement of the target chart. -/
theorem threefoldOpenChartGraphDomainIso_regular_comp (U : (B).affineOpens) (t : Γ(B, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t}) :
    let R := Γ(B, U.val)
    let T := Γ(D, j₀ ⁻¹ᵁ U.val)
    (threefoldOpenChartGraphDomainIso o U t ht).hom ≫ (elementaryGraphInvertibleOpen t).ι ≫
      elementaryGraphRegularChartMap t =
      Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : T →+* T[X]).comp ((j₀).app U.val).hom)
        (C ((j₀).app U.val t) * X))) ≫ projectiveLine.polynomialChartι R 0 := by
  intro R T
  rw [← Category.assoc, threefoldOpenChartGraphDomainIso_hom_ι, elementaryGraphRegularChartMap,
    polynomialCartierComplement, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  apply congrArg (· ≫ projectiveLine.polynomialChartι R 0)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  let φ := ((j₀).app U.val).hom
  apply Polynomial.ringHom_ext
  · intro r
    change (Polynomial.mapRingHom φ) ((C r).aeval (C t * X)) =
      (C r).eval₂ (C.comp φ) (C (φ t) * X)
    rw [Polynomial.aeval_C, Polynomial.eval₂_C]
    exact Polynomial.map_C φ
  · change (Polynomial.mapRingHom φ) (X.aeval (C t * X)) =
      X.eval₂ (C.comp φ) (C (φ t) * X)
    simp

set_option backward.isDefEq.respectTransparency false in
/-- From the projectivization of the restricted ambient dual to the actual intermediate. -/
@[expose] def threefoldOpenAmbientProjectiveToIntermediate :
    ((gradedSymmetricAlgebra D).obj Qambient).obj.relativeProj ⟶ threefoldIntermediate o :=
  let bMap := threefoldBaseBlowupMap o ≫ p
  (relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra D).mapIso
    (pullbackThreefoldAmbientDualIsoFree o))).hom ≫
    (freeRankTwoRelativeProjIsoThreefoldProduct (j₀ ≫ bMap)).val.hom ≫
    projectiveSpaceProductMap bMap j₀ 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
theorem threefoldOpenTargetComparison_hom_comp_transformMap :
    (threefoldOpenTargetComparison o m a b hV).hom ≫ threefoldOpenTransformMap o m a b hV =
      (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom ≫
        threefoldOpenAmbientProjectiveToIntermediate o := by
  rw [threefoldOpenTransformMap_factor o m a b hV]
  simp only [threefoldOpenTargetComparison, threefoldOpenAmbientProjectiveToIntermediate,
    Iso.trans_hom, relativeProjIsoOfGradedIso_symm, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1050000 in
/-- The two polynomial charts of the actual open transform admit the manuscript's
diagonal formula, with the same basis as in their ambient target chart. -/
theorem threefoldOpenTransformMap_cartierChart (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let V : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let W := affinePreimageChart j₀ V
    let T := Γ(D, W.toOpens)
    ∃ (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val))
      (w : Module.Basis (Fin 2) T Γ((Qopen).obj, W.toOpens))
      (w₀ : Module.Basis (Fin 2) T Γ((Qambient).obj, W.toOpens)) (t : Tˣ),
      (t : T) = (j₀).app U.val c.t ∧ ∀ l : Fin 2,
        IsPullback (threefoldOpenTargetPolynomialChartι o m a b hV V w l)
          (polynomialCartierComplement (threefoldExceptionalIdeal o) U c.t hI)
          (Yopen).ι (threefoldTargetPolynomialChartι o m a b hV V v l) ∧
        let u : Fin 2 → Tˣ := fun n ↦ if n = 0 then 1 else t
        threefoldOpenTargetPolynomialChartι o m a b hV V w l ≫ threefoldOpenTransformMap o m a b hV =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C : T →+* T[X])
            (C ((u l.rev : T) * ↑(u l)⁻¹) * X))) ≫ projectiveLine.polynomialChartι T l ≫
              (symmetricBasisProjIso Qambient W w₀).inv ≫
              ((gradedSymmetricAlgebra D).obj Qambient).obj.relativeProjCover.f W ≫
              threefoldOpenAmbientProjectiveToIntermediate o := by
  intro V W T
  obtain ⟨_, v₀, v, w₀, w, t, hw₀, hw, ht, h⟩ :=
    threefoldProjectivizedDualInclusionOnOpen_cartierChart o m a b hV U c hI
  refine ⟨v, w, w₀, t, ht, fun l ↦ ⟨?_, ?_⟩⟩
  · exact threefoldOpenTargetPolynomialChartι_isPullback o m a b hV V c.t hI v w hw l
  · have hl := congrArg (· ≫ threefoldOpenAmbientProjectiveToIntermediate o) (h l)
    simpa only [threefoldOpenTargetPolynomialChartι, Category.assoc,
      threefoldOpenTargetComparison_hom_comp_transformMap, V, W, T, affinePreimageChart] using hl

end DKInequality
