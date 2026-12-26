module

public import DKInequality.ProjectiveLineBaseChangeChart

public import DKInequality.ThreefoldGraph
public import DKInequality.ThreefoldGraphClosure
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-! The projective presentation of the elementary-transformation graph over the chart
`y = 1` on the source line. The two homogeneous coordinates map to `x T` and `t T`
in the Rees algebra of `(x,t)`. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Polynomial reesAlgebra
open HomogeneousLocalization
open scoped nonZeroDivisors

public section

namespace DKInequality

noncomputable section

universe u

variable {R : Type u} [CommRing R]

private def graphGenerator (t : R) (i : Fin 2) : R[X] :=
  ![X, C t] i

private theorem graphGenerators (t : R) :
    Set.range (graphGenerator t) = {X, C t} := by
  ext a
  simp [graphGenerator, Set.mem_range, Fin.exists_fin_succ, eq_comm]

private theorem graphGenerator_mem (t : R) (i : Fin 2) :
    graphGenerator t i ∈ elementaryCenter t := by
  exact Ideal.subset_span (graphGenerators t ▸ Set.mem_range_self i)

private def graphMonomial (t : R) (i : Fin 2) : grade (elementaryCenter t) 1 :=
  ⟨monomialDegreeOne (graphGenerator_mem t i), monomialDegreeOne_mem_grade _⟩

private def graphLinear (t : R) : (Fin 2 → R[X]) →ₗ[R[X]] grade (elementaryCenter t) 1 :=
  (Pi.basisFun R[X] (Fin 2)).constr R[X] (graphMonomial t)

private theorem graphLinear_basis (t : R) (i : Fin 2) :
    graphLinear t (Pi.single i 1) = graphMonomial t i := by
  rw [← Pi.basisFun_apply]
  simp [graphLinear]

private abbrev lineGrading (A : Type u) [CommRing A] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)

/-- The homogeneous presentation sending `[u₀:v₀]` to the Rees generators
`[xT:tT]` over the affine chart `y = 1`. -/
private def elementaryGraphPresentation (t : R) :
    lineGrading R[X] →+*ᵍ grade (elementaryCenter t) :=
  _root_.SymmetricAlgebra.gradedLift R[X] (grade (elementaryCenter t)) (graphLinear t)

private theorem elementaryGraphPresentation_coord (t : R) (i : Fin 2) :
    ((elementaryGraphPresentation t (projectiveLine.coord R[X] i) :
      reesAlgebra (elementaryCenter t)) : R[X][X]) =
      monomial 1 (graphGenerator t i) := by
  have h : _root_.SymmetricAlgebra.ι R[X] (Fin 2 → R[X]) (Pi.single i 1) =
      projectiveLine.coord R[X] i := by
    fin_cases i <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R[X] 0]
  rw [← h, elementaryGraphPresentation, _root_.SymmetricAlgebra.gradedLift_ι,
    graphLinear_basis]
  exact coe_monomialDegreeOne _

private theorem elementaryGraphPresentation_monomial (t : R) (i : Fin 2) :
    elementaryGraphPresentation t (projectiveLine.coord R[X] i) =
      monomialDegreeOne (graphGenerator_mem t i) :=
  Subtype.ext ((elementaryGraphPresentation_coord t i).trans (coe_monomialDegreeOne _).symm)

private theorem elementaryGraphPresentation_surjective (t : R) :
    Function.Surjective (elementaryGraphPresentation t) := by
  let I := elementaryCenter t
  let val : reesAlgebra I →ₐ[R[X]] R[X][X] := (reesAlgebra I).val
  apply _root_.SymmetricAlgebra.gradedLift_surjective
  apply Subalgebra.map_injective (f := val) Subtype.val_injective
  rw [← Algebra.adjoin_image, Algebra.map_top]
  rw [show val.range = reesAlgebra I from (reesAlgebra I).range_val]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  · have hI : I = Ideal.span (Set.range (graphGenerator t)) := by rw [graphGenerators]; rfl
    have hgen : reesAlgebra I =
        Algebra.adjoin R[X] ((monomial 1) '' Set.range (graphGenerator t)) := by
      rw [← adjoin_monomial_eq_reesAlgebra, hI]
      change Algebra.adjoin R[X] ((Submodule.span R[X] (Set.range (graphGenerator t))).map
        (monomial 1 : R[X] →ₗ[R[X]] R[X][X]) : Set R[X][X]) = _
      rw [Submodule.map_span, Algebra.adjoin_span]
    rw (occs := .pos [1]) [hgen]
    apply Algebra.adjoin_mono
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨graphMonomial t i, ⟨Pi.single i 1, ?_⟩, ?_⟩
    · exact congrArg Subtype.val (graphLinear_basis t i)
    · exact coe_monomialDegreeOne _

/-- The two homogeneous generators give the blowup embedding into the projective
line over the ring `R[x]`. -/
def elementaryGraphProjectiveEmbedding (t : R) :
    Proj (grade (elementaryCenter t)) ⟶ projectiveLine R[X] :=
  Proj.map (elementaryGraphPresentation t)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (elementaryGraphPresentation_surjective t))

instance (t : R) : IsClosedImmersion (elementaryGraphProjectiveEmbedding t) :=
  Proj.isClosedImmersion_map _ _ (elementaryGraphPresentation_surjective t)

theorem elementaryGraphProjectiveEmbedding_preimage_coord (t : R) (i : Fin 2) :
    elementaryGraphProjectiveEmbedding t ⁻¹ᵁ
        Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R[X] (Fin 2 → R[X]))
          (projectiveLine.coord R[X] i) =
      Proj.basicOpen (grade (elementaryCenter t))
        (monomialDegreeOne (show (![X, C t] : Fin 2 → R[X]) i ∈ elementaryCenter t by
          exact Ideal.subset_span (by fin_cases i <;> simp))) := by
  rw [elementaryGraphProjectiveEmbedding, Proj.map_preimage_basicOpen,
    elementaryGraphPresentation_monomial]
  congr 1

private theorem graphPresentation_powers (t : R) (i : Fin 2) :
    Submonoid.powers (projectiveLine.coord R[X] i) ≤
      (Submonoid.powers (monomialDegreeOne (graphGenerator_mem t i))).comap
        (elementaryGraphPresentation t) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n, (congrArg (· ^ n) (elementaryGraphPresentation_monomial t i)).symm.trans
    (map_pow (elementaryGraphPresentation t) _ n).symm⟩

/-- Ring map on the chart of the projective embedding, with the target chart written
as a polynomial ring over `R[x]`. -/
private def elementaryGraphProjectiveChartMap (t : R) (i : Fin 2) :
    R[X][X] →+* (elementaryCenter t).affineBlowup (graphGenerator t i)
      (Localization.Away (graphGenerator t i)) :=
  (awayEquivAffineBlowup _ (graphGenerator_mem t i)).toRingHom.comp
    ((HomogeneousLocalization.map (elementaryGraphPresentation t) (graphPresentation_powers t i)).comp
      (projectiveLine.awayEquivPolynomial R[X] i).symm.toRingHom)

/-- On each closed embedding chart, the fiber variable maps to the ratio of the two
Rees generators. -/
private theorem elementaryGraphProjectiveChartMap_X (t : R) (i : Fin 2) :
    elementaryGraphProjectiveChartMap t i X =
      awayEquivAffineBlowup _ (graphGenerator_mem t i)
        (Away.mk (grade (elementaryCenter t)) (monomialDegreeOne_mem_grade (graphGenerator_mem t i)) 1
          (monomialDegreeOne (graphGenerator_mem t i.rev))
          (by simpa using monomialDegreeOne_mem_grade (graphGenerator_mem t i.rev))) := by
  change awayEquivAffineBlowup _ (graphGenerator_mem t i)
    (HomogeneousLocalization.map (elementaryGraphPresentation t) (graphPresentation_powers t i)
      ((projectiveLine.awayEquivPolynomial R[X] i).symm X)) = _
  rw [projectiveLine.awayEquivPolynomial_symm_X]
  simp only [Away.mk, HomogeneousLocalization.map_mk, pow_one, elementaryGraphPresentation_monomial]

private theorem graphAwayι_comp_map (t : R) (i : Fin 2) (z : reesAlgebra (elementaryCenter t))
    (hz : z ∈ grade (elementaryCenter t) 1) (heq : elementaryGraphPresentation t
      (projectiveLine.coord R[X] i) = z)
    (hp : Submonoid.powers (projectiveLine.coord R[X] i) ≤
      (Submonoid.powers z).comap (elementaryGraphPresentation t)) :
    Proj.awayι (grade (elementaryCenter t)) z hz one_pos ≫ elementaryGraphProjectiveEmbedding t =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map
        (elementaryGraphPresentation t) hp)) ≫ projectiveLine.awayι R[X] i := by
  subst z
  exact Proj.awayι_comp_map _ _ one_pos _ (projectiveLine.coord_mem R[X] i)

@[reassoc]
private theorem elementaryGraphProjectiveChartMap_spec (t : R) (i : Fin 2) :
    affineBlowupι (Localization.Away (graphGenerator t i)) (graphGenerator_mem t i) ≫
        elementaryGraphProjectiveEmbedding t =
      Spec.map (CommRingCat.ofHom (elementaryGraphProjectiveChartMap t i)) ≫
        projectiveLine.polynomialChartι R[X] i := by
  rw [affineBlowupι_def, Category.assoc, graphAwayι_comp_map t i _ _
    (elementaryGraphPresentation_monomial t i) (graphPresentation_powers t i),
    projectiveLine.polynomialChartι_def]
  simp only [← Category.assoc, ← Spec.map_comp, RingEquiv.toCommRingCatIso_hom]
  apply congrArg (· ≫ projectiveLine.awayι R[X] i)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change _ = awayEquivAffineBlowup _ (graphGenerator_mem t i)
    (HomogeneousLocalization.map (elementaryGraphPresentation t) (graphPresentation_powers t i)
      ((projectiveLine.awayEquivPolynomial R[X] i).symm ((projectiveLine.awayEquivPolynomial R[X] i) r)))
  rw [AlgEquiv.symm_apply_apply]
  rfl

private theorem elementaryGraphProjectiveEmbedding_over (t : R) :
    elementaryGraphProjectiveEmbedding t ≫ (projectiveLine R[X] ↘ Spec (.of R[X])) =
      Proj.toSpecCoeff (grade (elementaryCenter t)) := by
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.projToSpec_def,
    elementaryGraphProjectiveEmbedding]
  simpa only [elementaryGraphPresentation, Proj.toSpecCoeff_def] using
    Proj.map_toSpecCoeff _ _ _ (fun r ↦
    _root_.SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap
      R[X] (grade (elementaryCenter t)) (graphLinear t) r)

private theorem projectiveChartMap_eq_eval₂ {Q : Type u} [CommRing Q]
    (i : Fin 2) (F : R[X][X] →+* Q) (g : R[X] →+* Q) (v : Q) (hX : F X = v)
    (hover : Spec.map (CommRingCat.ofHom F) ≫ projectiveLine.polynomialChartι R[X] i ≫
        (projectiveLine R[X] ↘ Spec (.of R[X])) = Spec.map (CommRingCat.ofHom g)) :
    F = eval₂RingHom g v := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [coe_eval₂RingHom, eval₂_C]
    have hcomp : Spec.map (CommRingCat.ofHom (F.comp C)) = Spec.map (CommRingCat.ofHom g) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact (by simpa only [projectiveLine.polynomialChartι_over, Polynomial.algebraMap_eq] using hover)
    exact congrArg (fun h : CommRingCat.of R[X] ⟶ CommRingCat.of Q ↦ h r)
      (Spec.map_injective hcomp)
  · simpa only [coe_eval₂RingHom, eval₂_X] using hX

set_option backward.isDefEq.respectTransparency false in
/-- On the blowup chart over `t`, the actual closed immersion in the chart of the
projective line is given by `x = tu` and fiber coordinate `u`. -/
theorem elementaryGraphTChartι_projectiveEmbedding (t : R) (ht : t ∈ R⁰) :
    elementaryGraphTChartι t ht ≫ elementaryGraphProjectiveEmbedding t =
      Spec.map (CommRingCat.ofHom
        (eval₂RingHom (aeval (C t * X) : R[X] →ₐ[R] R[X]).toRingHom X)) ≫
        projectiveLine.polynomialChartι R[X] 1 := by
  let F : R[X][X] →+* R[X] := (elementaryGraphTChart t ht).toRingHom.comp
    (elementaryGraphProjectiveChartMap t 1)
  have h : elementaryGraphTChartι t ht ≫ elementaryGraphProjectiveEmbedding t =
      Spec.map (CommRingCat.ofHom F) ≫ projectiveLine.polynomialChartι R[X] 1 := by
    have hchart := elementaryGraphProjectiveChartMap_spec t 1
    change affineBlowupι (Localization.Away (C t)) (mem_elementaryCenter_C t) ≫
      elementaryGraphProjectiveEmbedding t = _ at hchart
    rw [elementaryGraphTChartι, Category.assoc, hchart, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hX : F X = X := by
    change (elementaryGraphTChart t ht) (elementaryGraphProjectiveChartMap t 1 X) = X
    rw [elementaryGraphProjectiveChartMap_X]
    exact elementaryGraphTChart_ratio t ht
  have hF := projectiveChartMap_eq_eval₂ 1 F (aeval (C t * X) : R[X] →ₐ[R] R[X]).toRingHom X hX
    ((congrArg (· ≫ (projectiveLine R[X] ↘ Spec (.of R[X]))) h).symm.trans
      (by rw [Category.assoc, elementaryGraphProjectiveEmbedding_over, elementaryGraphTChartι_toSpecCoeff]))
  rw [h, hF]

set_option backward.isDefEq.respectTransparency false in
/-- On the blowup chart over `x`, the embedding has fiber coordinate `v` on the
scheme with relation `xv = t`. -/
theorem elementaryGraphXChartι_projectiveEmbedding (t : R) (ht : t ∈ R⁰) :
    elementaryGraphXChartι t ht ≫ elementaryGraphProjectiveEmbedding t =
      Spec.map (CommRingCat.ofHom (eval₂RingHom
        (aeval (NodeAlgebra.coord t 0) : R[X] →ₐ[R] NodeAlgebra R t).toRingHom
        (NodeAlgebra.coord t 1))) ≫ projectiveLine.polynomialChartι R[X] 0 := by
  let F : R[X][X] →+* NodeAlgebra R t := (elementaryGraphXChart t ht).toRingHom.comp
    (elementaryGraphProjectiveChartMap t 0)
  have h : elementaryGraphXChartι t ht ≫ elementaryGraphProjectiveEmbedding t =
      Spec.map (CommRingCat.ofHom F) ≫ projectiveLine.polynomialChartι R[X] 0 := by
    have hchart := elementaryGraphProjectiveChartMap_spec t 0
    change affineBlowupι (Localization.Away (X : R[X])) (mem_elementaryCenter_X t) ≫
      elementaryGraphProjectiveEmbedding t = _ at hchart
    rw [elementaryGraphXChartι, Category.assoc, hchart, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hX : F X = NodeAlgebra.coord t 1 := by
    change (elementaryGraphXChart t ht) (elementaryGraphProjectiveChartMap t 0 X) = _
    rw [elementaryGraphProjectiveChartMap_X]
    exact elementaryGraphXChart_ratio t ht
  have hF := projectiveChartMap_eq_eval₂ 0 F
    (aeval (NodeAlgebra.coord t 0) : R[X] →ₐ[R] NodeAlgebra R t).toRingHom (NodeAlgebra.coord t 1) hX
    ((congrArg (· ≫ (projectiveLine R[X] ↘ Spec (.of R[X]))) h).symm.trans
      (by rw [Category.assoc, elementaryGraphProjectiveEmbedding_over, elementaryGraphXChartι_toSpecCoeff]))
  rw [h, hF]

private abbrev affineLineOver (R : Type u) [CommRing R] : Spec (.of R[X]) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R R[X]))

private abbrev projectiveLineOver (R : Type u) [CommRing R] : projectiveLine R ⟶ Spec (.of R) :=
  projectiveLine R ↘ Spec (.of R)

private abbrev projectiveLinePullback (R : Type u) [CommRing R] :
    IsPullback (projectiveLineOver R[X]) (projectiveLine.baseChangeProjection R R[X])
      (affineLineOver R) (projectiveLineOver R) :=
  (projectiveLine.isPullback_baseChangeProjection R R[X]).flip

/-- The chart blowup embeds as a closed subscheme of the product of the source affine
line and the target projective line, both over `Spec R`. -/
def elementaryGraphEmbedding (t : R) :
    Proj (grade (elementaryCenter t)) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))
        (projectiveLine R ↘ Spec (.of R)) :=
  elementaryGraphProjectiveEmbedding t ≫ (projectiveLinePullback R).isoPullback.hom

instance (t : R) : IsClosedImmersion (elementaryGraphEmbedding t) := by
  unfold elementaryGraphEmbedding
  infer_instance

@[reassoc (attr := simp)]
theorem elementaryGraphEmbedding_fst (t : R) :
    elementaryGraphEmbedding t ≫ pullback.fst _ _ =
      Proj.toSpecCoeff (grade (elementaryCenter t)) := by
  rw [elementaryGraphEmbedding, Category.assoc, IsPullback.isoPullback_hom_fst,
    elementaryGraphProjectiveEmbedding_over]

@[reassoc]
theorem elementaryGraphEmbedding_snd (t : R) :
    elementaryGraphEmbedding t ≫ pullback.snd _ _ =
      elementaryGraphProjectiveEmbedding t ≫ projectiveLine.baseChangeProjection R R[X] := by
  rw [elementaryGraphEmbedding, Category.assoc, IsPullback.isoPullback_hom_snd]

/-- The source open of the affine elementary transformation with coordinates `[x:t]`. -/
abbrev elementaryGraphInvertibleOpen (t : R) : (Spec (.of R[X])).Opens :=
  PrimeSpectrum.basicOpen (C t)

private abbrev tLocalization (t : R) := Localization.Away (C t : R[X])

private abbrev xDivT (t : R) : tLocalization t :=
  TauCeti.Localization.divBy (X : R[X]) (C t)

/-- On `D(t)` the affine elementary transformation into the projective line has
the coordinate `x/t` in the chart where its second homogeneous coordinate is nonzero. -/
def elementaryGraphOnInvertibleOpen (t : R) :
    (elementaryGraphInvertibleOpen t).toScheme ⟶ projectiveLine R[X] :=
  (basicOpenIsoSpecAway (R := CommRingCat.of R[X]) (C t)).hom ≫
    Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap R[X] (tLocalization t)) (xDivT t))) ≫
      projectiveLine.polynomialChartι R[X] 1

set_option backward.isDefEq.respectTransparency false in
theorem elementaryGraphOnInvertibleOpen_over (t : R) :
    elementaryGraphOnInvertibleOpen t ≫ (projectiveLine R[X] ↘ Spec (.of R[X])) =
      (elementaryGraphInvertibleOpen t).ι ≫ 𝟙 _ := by
  simp only [elementaryGraphOnInvertibleOpen, Category.assoc,
    projectiveLine.polynomialChartι_over, ← Spec.map_comp, Category.comp_id]
  have hr : (CommRingCat.ofHom (algebraMap R[X] (R[X][X]))) ≫
      CommRingCat.ofHom (eval₂RingHom (algebraMap R[X] (tLocalization t)) (xDivT t)) =
      CommRingCat.ofHom (algebraMap R[X] (tLocalization t)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (eval₂RingHom _ (xDivT t)) (C r) = _
    exact eval₂_C _ _
  rw [hr, basicOpenIsoSpecAway_hom_SpecMap]

private def graphTChartMapOutOfInvertibleOpen (t : R) : R[X] →ₐ[R] tLocalization t := aeval (xDivT t)

private theorem graphTChartMapOutOfInvertibleOpen_over (t : R) :
    (graphTChartMapOutOfInvertibleOpen t).comp (aeval (C t * X) : R[X] →ₐ[R] R[X]) =
      IsScalarTower.toAlgHom R R[X] (tLocalization t) := by
  apply Polynomial.algHom_ext
  change (aeval (xDivT t) : R[X] →ₐ[R] tLocalization t) (aeval (C t * X) X) = _
  rw [aeval_X, map_mul, aeval_C, aeval_X]
  change algebraMap R[X] (tLocalization t) (C t) * (xDivT t) = _
  exact TauCeti.Localization.algebraMap_mul_divBy _ _

private def invertibleOpenToElementaryBlowup (t : R) (ht : t ∈ R⁰) :
    (elementaryGraphInvertibleOpen t).toScheme ⟶ Proj (grade (elementaryCenter t)) :=
  (basicOpenIsoSpecAway (R := CommRingCat.of R[X]) (C t)).hom ≫
    Spec.map (CommRingCat.ofHom (graphTChartMapOutOfInvertibleOpen t).toRingHom) ≫
      elementaryGraphTChartι t ht

set_option backward.isDefEq.respectTransparency false in
private theorem invertibleOpenToElementaryBlowup_over (t : R) (ht : t ∈ R⁰) :
    invertibleOpenToElementaryBlowup t ht ≫ Proj.toSpecCoeff (grade (elementaryCenter t)) =
      (elementaryGraphInvertibleOpen t).ι := by
  simp only [invertibleOpenToElementaryBlowup, Category.assoc, elementaryGraphTChartι_toSpecCoeff,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h := congrArg AlgHom.toRingHom (graphTChartMapOutOfInvertibleOpen_over t)
  exact (congrArg (fun φ ↦ (basicOpenIsoSpecAway (R := CommRingCat.of R[X]) (C t)).hom ≫
    Spec.map (CommRingCat.ofHom φ)) h).trans (basicOpenIsoSpecAway_hom_SpecMap _)

private theorem invertibleOpenToElementaryBlowup_graph (t : R) (ht : t ∈ R⁰) :
    invertibleOpenToElementaryBlowup t ht ≫ elementaryGraphProjectiveEmbedding t =
      elementaryGraphOnInvertibleOpen t := by
  simp only [invertibleOpenToElementaryBlowup, Category.assoc,
    elementaryGraphTChartι_projectiveEmbedding, elementaryGraphOnInvertibleOpen]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have h : (graphTChartMapOutOfInvertibleOpen t).toRingHom.comp
        (eval₂RingHom (aeval (C t * X) : R[X] →ₐ[R] R[X]).toRingHom X) =
      eval₂RingHom (algebraMap R[X] (tLocalization t)) (xDivT t) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      exact AlgHom.congr_fun (graphTChartMapOutOfInvertibleOpen_over t) r
    · simp [graphTChartMapOutOfInvertibleOpen, coe_eval₂RingHom]
  rw [h]

set_option backward.isDefEq.respectTransparency false in
private theorem invertibleOpenToElementaryBlowup_dominant (t : R) (ht : t ∈ R⁰) :
    IsSchemeTheoreticallyDominant (invertibleOpenToElementaryBlowup t ht) := by
  let A := Spec (.of R[X])
  let p := Proj.toSpecCoeff (grade (elementaryCenter t))
  let U := elementaryGraphInvertibleOpen t
  let w := invertibleOpenToElementaryBlowup t ht
  have hw : w ≫ p = U.ι := invertibleOpenToElementaryBlowup_over t ht
  let V := p ⁻¹ᵁ U
  have hsub : Set.range w ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change p (w x) ∈ (U : Set A)
    have hx : p (w x) = U.ι x := congrArg (fun k : U.toScheme ⟶ A ↦ k x) hw
    rw [hx]
    exact x.property
  let w' := IsOpenImmersion.lift V.ι w hsub
  have hw' : w' ≫ V.ι = w := IsOpenImmersion.lift_fac _ _ _
  have hre : w' ≫ (p ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.id_comp, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, hw', hw]
  have : IsIso (p ∣_ U) := elementaryGraph_isIso_restrict t
  have : IsIso w' := by
    have he : w' = inv (p ∣_ U) := (cancel_mono (p ∣_ U)).mp (hre.trans (IsIso.inv_hom_id _).symm)
    rw [he]
    infer_instance
  have : IsSchemeTheoreticallyDominant V.ι := elementaryGraph_invertibleOpen_dense t ht
  change IsSchemeTheoreticallyDominant w
  rw [← hw']
  infer_instance

/-- The map `[x:t]` from the affine open to the projective line over the original base. -/
def elementaryGraphOnInvertibleOpenOverBase (t : R) :
    (elementaryGraphInvertibleOpen t).toScheme ⟶ projectiveLine R :=
  elementaryGraphOnInvertibleOpen t ≫ projectiveLine.baseChangeProjection R R[X]

theorem elementaryGraphOnInvertibleOpenOverBase_over (t : R) :
    elementaryGraphOnInvertibleOpenOverBase t ≫ (projectiveLine R ↘ Spec (.of R)) =
      (elementaryGraphInvertibleOpen t).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) := by
  rw [elementaryGraphOnInvertibleOpenOverBase, Category.assoc,
    (projectiveLine.isPullback_baseChangeProjection R R[X]).w, ← Category.assoc,
    elementaryGraphOnInvertibleOpen_over, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The chart formula `[x:t]` as a morphism to the projective line over the
original base, with coefficients mapped directly to the localization. -/
theorem elementaryGraphOnInvertibleOpenOverBase_chart (t : R) :
    elementaryGraphOnInvertibleOpenOverBase t =
      (basicOpenIsoSpecAway (R := CommRingCat.of R[X]) (C t)).hom ≫
        Spec.map (CommRingCat.ofHom (eval₂RingHom ((algebraMap R[X] (Localization.Away (C t))).comp C)
          (TauCeti.Localization.divBy (X : R[X]) (C t)))) ≫
        projectiveLine.polynomialChartι R 1 := by
  rw [elementaryGraphOnInvertibleOpenOverBase, elementaryGraphOnInvertibleOpen, Category.assoc,
    Category.assoc, projectiveLine_polynomialChartι_comp_baseChangeProjection, ← Spec.map_comp_assoc]
  congr 2
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change (eval₂RingHom (algebraMap R[X] (tLocalization t)) (xDivT t)) ((C r).map (algebraMap R R[X])) = _
    simp [Polynomial.algebraMap_eq]
  · change (eval₂RingHom (algebraMap R[X] (tLocalization t)) (xDivT t))
      ((X : R[X]).map (algebraMap R R[X])) = _
    simp

set_option backward.isDefEq.respectTransparency false in
/-- In a polynomial ring over any chosen localization of the base, the `x/t`
coordinate of the affine graph agrees with scaling the affine variable by the inverse unit. -/
theorem elementaryGraphOnInvertibleOpenOverBase_localized {T : Type u} [CommRing T] [Algebra R T]
    (t : R) [IsLocalization.Away t T] (c : Tˣ) (hc : (c : T) = algebraMap R T t) :
    letI : Algebra R[X] T[X] := (mapRingHom (algebraMap R T)).toAlgebra
    letI : IsLocalization.Away (C t) T[X] := by
      have h := Polynomial.isLocalization (Submonoid.powers t) T
      rwa [Submonoid.map_powers] at h
    let e := IsLocalization.algEquiv (Submonoid.powers (C t)) (Localization.Away (C t)) T[X]
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (basicOpenIsoSpecAway (R := CommRingCat.of R[X]) (C t)).inv ≫
      elementaryGraphOnInvertibleOpenOverBase t =
    Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : T →+* T[X]).comp (algebraMap R T))
      (C (↑c⁻¹ : T) * X))) ≫ projectiveLine.polynomialChartι R 1 := by
  intro e
  let : Algebra R[X] T[X] := (mapRingHom (algebraMap R T)).toAlgebra
  rw [elementaryGraphOnInvertibleOpenOverBase_chart, Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc]
  apply congrArg (· ≫ projectiveLine.polynomialChartι R 1)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change e ((eval₂RingHom ((algebraMap R[X] (tLocalization t)).comp C) (xDivT t)) (C r)) =
      (eval₂RingHom ((C : T →+* T[X]).comp (algebraMap R T)) (C (↑c⁻¹ : T) * X)) (C r)
    simp only [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, e.commutes]
    change (C r).map (algebraMap R T) = C (algebraMap R T r)
    exact Polynomial.map_C _
  · change e ((eval₂RingHom ((algebraMap R[X] (tLocalization t)).comp C) (xDivT t)) X) =
      (eval₂RingHom ((C : T →+* T[X]).comp (algebraMap R T)) (C (↑c⁻¹ : T) * X)) X
    simp only [coe_eval₂RingHom, eval₂_X]
    let v := Units.map (C : T →+* T[X]).toMonoidHom c
    have hmul : e (xDivT t) * (v : T[X]) = X := by
      change e (xDivT t) * C (c : T) = X
      rw [hc, ← Polynomial.map_C]
      change e (xDivT t) * algebraMap R[X] T[X] (C t) = X
      rw [← e.commutes, ← map_mul, TauCeti.Localization.divBy_mul_algebraMap,
        e.commutes]
      exact Polynomial.map_X _
    have he := (Units.eq_mul_inv_iff_mul_eq v).2 hmul
    change e (xDivT t) = X * C (↑c⁻¹ : T) at he
    exact he.trans (mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The chart blowup is the scheme-theoretic closure of the affine open graph of
`[x:t]` in the product over `Spec R`. The isomorphism preserves both projections. -/
theorem elementaryGraph_blownUpGraphClosure (t : R) (ht : t ∈ R⁰) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U := elementaryGraphInvertibleOpen t
    let g := elementaryGraphOnInvertibleOpenOverBase t
    let h := elementaryGraphOnInvertibleOpenOverBase_over t
    ∃ e : Proj (grade (elementaryCenter t)) ≅ graphClosure f q U g h,
      e.hom ≫ graphClosureFst f q U g h = Proj.toSpecCoeff (grade (elementaryCenter t)) ∧
      e.hom ≫ graphClosureSnd f q U g h =
        elementaryGraphProjectiveEmbedding t ≫ projectiveLine.baseChangeProjection R R[X] := by
  let w := invertibleOpenToElementaryBlowup t ht
  let f := affineLineOver R
  let q := projectiveLineOver R
  let U := elementaryGraphInvertibleOpen t
  let g := elementaryGraphOnInvertibleOpenOverBase t
  let h := elementaryGraphOnInvertibleOpenOverBase_over t
  have : IsSchemeTheoreticallyDominant w := invertibleOpenToElementaryBlowup_dominant t ht
  have hw : w ≫ elementaryGraphEmbedding t = opensGraph f q U g h := by
    apply pullback.hom_ext
    · rw [Category.assoc, elementaryGraphEmbedding_fst, opensGraph_fst]
      exact invertibleOpenToElementaryBlowup_over t ht
    · rw [Category.assoc, elementaryGraphEmbedding_snd, opensGraph_snd, ← Category.assoc,
        invertibleOpenToElementaryBlowup_graph]
      rfl
  obtain ⟨e, e₁, e₂⟩ := graphClosure_of_dense_closed_factorization f q U g h
    (elementaryGraphEmbedding t) w hw
  exact ⟨e, e₁.trans (elementaryGraphEmbedding_fst t), e₂.trans (elementaryGraphEmbedding_snd t)⟩

/-- On the complementary source chart, `[1:ty]` is an everywhere-defined morphism. -/
@[expose] def elementaryGraphRegularChartMap (t : R) : Spec (.of R[X]) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (aeval (C t * X) : R[X] →ₐ[R] R[X]).toRingHom) ≫
    projectiveLine.polynomialChartι R 0

theorem elementaryGraphRegularChartMap_over (t : R) :
    elementaryGraphRegularChartMap t ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R R[X])) := by
  rw [elementaryGraphRegularChartMap, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (aeval (C t * X) : R[X] →ₐ[R] R[X]).commutes r

set_option backward.isDefEq.respectTransparency false in
/-- On the chart with first source coordinate nonzero, the closure of the open
graph is the graph of the regular formula `[1:ty]`. -/
theorem elementaryGraph_regularChartClosure (t : R) (ht : t ∈ R⁰) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U := elementaryGraphInvertibleOpen t
    let g := U.ι ≫ elementaryGraphRegularChartMap t
    let h : g ≫ q = U.ι ≫ f :=
      (Category.assoc _ _ _).trans (congrArg (U.ι ≫ ·) (elementaryGraphRegularChartMap_over t))
    ∃ e : Spec (.of R[X]) ≅ graphClosure f q U g h,
      e.hom ≫ graphClosureFst f q U g h = 𝟙 _ ∧
      e.hom ≫ graphClosureSnd f q U g h = elementaryGraphRegularChartMap t := by
  dsimp only
  have hC : (C t : R[X]) ∈ R[X]⁰ := by
    refine mem_nonZeroDivisors_iff_left.mpr fun p hp ↦ ?_
    ext n
    exact mem_nonZeroDivisors_iff_left.mp ht _
      (by simpa only [coeff_C_mul, coeff_zero] using congrArg (fun p : R[X] ↦ p.coeff n) hp)
  have : IsSchemeTheoreticallyDominant (elementaryGraphInvertibleOpen t).ι := by
    rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R[X]) (C t)]
    have := Compactification.isSchemeTheoreticallyDominant_localizationAway
      (R := .of R[X]) (C t) (isRegular_iff_mem_nonZeroDivisors.mpr hC)
    infer_instance
  exact graphClosure_of_global_extension _ _ _ _ _ (elementaryGraphRegularChartMap t)
    (elementaryGraphRegularChartMap_over t) rfl

end
end DKInequality
