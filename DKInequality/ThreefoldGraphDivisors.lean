module

public import DKInequality.ThreefoldGraphDivisorsChart
public import DKInequality.ThreefoldCommonResolution
public import DKInequality.ThreefoldStrictTransformChart
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.RingTheory.Ideal.Operations

/-! Exceptional divisors of the two projections from the common graph. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Polynomial

public section
noncomputable section
namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem graph_ideal_ext {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ (T : Scheme.{u}) (c : T ⟶ X), IsOpenImmersion c ∧ x ∈ Set.range c ∧
      I.comap c = J.comap c) : I = J := by
  choose T c hc hr he using h
  let 𝒰 : X.OpenCover := .mkOfCovers X T c (fun x ↦ ⟨x, hr x⟩) hc
  exact Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 he

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p) (m : ℕ)
  (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

set_option quotPrecheck false
local notation "B" => threefoldBlownUpBase o
local notation "π" => threefoldTargetProjection o m a b hV
local notation "Yopen" => threefoldTargetTransformOpen o m a b hV

/-- The scheme-theoretic inverse image of the exceptional curve on the graph
is the sum of the two exceptional divisors, each with multiplicity one. -/
theorem threefoldAmbientTransformGraph_totalTransform :
    let q := threefoldAmbientTransformGraphToTarget o m a b hV
    let u := threefoldAmbientTransformGraphToIntermediate o m a b hV
    (threefoldExceptionalIdeal o).comap (q ≫ π) =
      (threefoldTargetCenterIdeal o m a b hV).comap q *
        (threefoldCenterIdeal o a b hab).comap u := by
  intro q u
  let u₀ : threefoldAmbientTransformGraph o m a b hV ⟶ _ := graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
    (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
  let D := (threefoldExceptionalIdeal o).comap π
  let J := threefoldTargetCenterIdeal o m a b hV
  let K := threefoldAmbientSourceCenterIdeal o a b hab
  have hu : (threefoldCenterIdeal o a b hab).comap u = K.comap u₀ := by
    rw [show u = u₀ ≫ (threefoldAmbientProjectiveIsoIntermediate o).val.hom from rfl,
      Scheme.IdealSheafData.comap_comp, threefoldCenterIdeal,
      ← threefoldAmbientSourceCenterι_comp_iso o a b hab, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
  rw [hu, Scheme.IdealSheafData.comap_comp]
  change D.comap q = J.comap q * K.comap u₀
  apply graph_ideal_ext
  intro z
  obtain ⟨U, hU, c, hI⟩ := threefoldElementaryKernel_exists_CartierChart o
    (threefoldExceptionalTwist o m) a b hab ((π) (q z))
  let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
  let R := Γ(B, U.val)
  obtain ⟨v, v₀, ℓ, ⟨hℓ, hℓ₂⟩, h₀, hv₁, h₁, ℓG, _, hG, _, hG₂⟩ :=
    threefoldAmbientTransformGraph_chartModels_withEquations o m a b hV U c hI
  let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v
  let ρ := threefoldAmbientProjectiveChart o C₀ v₀
  obtain ⟨hK₀, hK₁⟩ := threefoldAmbientSourceCenterIdeal_of_bases o m a b hV hab U c hI v₀ v hv₁
  have hK₀' : (K.comap ρ).comap (projectiveLine.polynomialChartι R 0) = GraphDivisors.pair c.t := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hK₀
  have hK₁' : (K.comap ρ).comap (projectiveLine.polynomialChartι R 1) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hK₁
  have hD (l : Fin 2) : D.comap (θ l) = GraphDivisors.principal c.t := by
    rw [show D = (threefoldExceptionalIdeal o).comap π from rfl, ← Scheme.IdealSheafData.comap_comp]
    erw [threefoldTargetPolynomialChartι_over o m a b hV C₀ v l,
      Scheme.IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop _ U.property]
    rw [hI, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨j, hj⟩ := threefoldTargetPolynomialCharts_cover o m a b hV C₀ v (q z) hU
  change ℓ ≫ u₀ = _ at hℓ₂
  change ℓG ≫ u₀ = _ at hG₂
  change J.comap (θ 0) = ⊤ at h₀
  change J.comap (θ 1) = GraphDivisors.pair c.t at h₁
  fin_cases j
  · refine ⟨_, ℓ, MorphismProperty.of_isPullback hℓ.flip (show IsOpenImmersion (θ 0) from inferInstance),
      (Scheme.Pullback.range_fst_of_isPullback hℓ).ge hj, ?_⟩
    rw [Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp D,
      ← Scheme.IdealSheafData.comap_comp J, ← Scheme.IdealSheafData.comap_comp K,
      hℓ.w]
    rw [hℓ₂, Category.id_comp, hD, h₀, Scheme.IdealSheafData.comap_comp K,
      GraphDivisors.regular c.t (K.comap ρ) hK₀']
    exact (one_mul _).symm
  · refine ⟨_, ℓG, MorphismProperty.of_isPullback hG.flip (show IsOpenImmersion (θ 1) from inferInstance),
      (Scheme.Pullback.range_fst_of_isPullback hG).ge hj, ?_⟩
    rw [Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp D,
      ← Scheme.IdealSheafData.comap_comp J, ← Scheme.IdealSheafData.comap_comp K,
      hG.w]
    rw [hG₂, Scheme.IdealSheafData.comap_comp D, Scheme.IdealSheafData.comap_comp J,
      Scheme.IdealSheafData.comap_comp K, hD, h₁]
    exact GraphDivisors.closure c.t c.regular (K.comap ρ) hK₀' hK₁'

/-- The exceptional divisor of the projection to the transformed bundle is
the strict transform of the exceptional product in the original bundle. -/
theorem threefoldAmbientTransformGraph_targetExceptional
    (e : threefoldAmbientTransformGraph o m a b hV ≅ threefoldFirstResolution o a b hab)
    (he : e.hom ≫ threefoldFirstResolutionToIntermediate o a b hab =
      threefoldAmbientTransformGraphToIntermediate o m a b hV) :
    (threefoldTargetCenterIdeal o m a b hV).comap (threefoldAmbientTransformGraphToTarget o m a b hV) =
      (threefoldStrictTransformι o a b hab).ker.comap e.hom := by
  let K := threefoldCenterIdeal o a b hab
  let u := threefoldAmbientTransformGraphToIntermediate o m a b hV
  have hK : (K.comap u).IsEffectiveCartier := by
    rw [show u = e.hom ≫ K.blowupToBase from he.symm, Scheme.IdealSheafData.comap_comp]
    exact K.isEffectiveCartier_comap_blowupToBase.comap _
  apply hK.mul_left_cancel
  have h := threefoldStrictTransform_totalTransform o a b hab
  change (threefoldExceptionalProductι o).ker.comap (threefoldFirstResolutionToIntermediate o a b hab) =
    K.comap (threefoldFirstResolutionToIntermediate o a b hab) *
      (threefoldStrictTransformι o a b hab).ker at h
  have hh := congrArg (fun I ↦ Scheme.IdealSheafData.comap I e.hom) h
  rw [Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp K, he, threefoldExceptionalProduct_ker,
    ← Scheme.IdealSheafData.comap_comp, ← threefoldAmbientTransformGraph_over,
    threefoldAmbientTransformGraph_totalTransform o m a b hV hab, mul_comm] at hh
  exact hh

/-- A residual divisor in a blowup equals the strict transform when
the exceptional ideal restricts to a Cartier divisor on it. -/
theorem GraphDivisors.strictTransform_of_product {Y T : Scheme.{u}}
    (J : Y.IdealSheafData) (i : T ⟶ Y) [IsClosedImmersion i]
    (F : J.blowup.IdealSheafData)
    (h : i.ker.comap J.blowupToBase = J.comap J.blowupToBase * F)
    (hF : ((J.comap J.blowupToBase).comap F.subschemeι).IsEffectiveCartier) :
    F = (J.blowupMap i).ker := by
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]
    have hc := (J.comap i).isEffectiveCartier_comap_blowupToBase
    apply hc.mul_left_cancel
    rw [Scheme.IdealSheafData.mul_bot, ← Scheme.IdealSheafData.comap_comp J,
      ← J.blowupMap_blowupToBase, Scheme.IdealSheafData.comap_comp J,
      ← Scheme.IdealSheafData.comap_mul, ← h, ← Scheme.IdealSheafData.comap_comp,
      J.blowupMap_blowupToBase, Scheme.IdealSheafData.comap_comp, Scheme.Hom.comap_ker_self,
      Scheme.IdealSheafData.comap_bot]
  · have hle : i.ker ≤ (F.subschemeι ≫ J.blowupToBase).ker := by
      rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
        Scheme.IdealSheafData.le_map_iff_comap_le, h]
      exact mul_le_of_le_one_left' le_top
    let v := IsClosedImmersion.lift i (F.subschemeι ≫ J.blowupToBase) hle
    have hv : v ≫ i = F.subschemeι ≫ J.blowupToBase := IsClosedImmersion.lift_fac _ _ _
    have hc : ((J.comap i).comap v).IsEffectiveCartier := by
      rw [← Scheme.IdealSheafData.comap_comp, hv, Scheme.IdealSheafData.comap_comp]
      exact hF
    let w := (J.comap i).blowupLift v hc
    have hw : F.subschemeι = w ≫ J.blowupMap i := by
      apply J.blowup_hom_ext
      · rw [Category.assoc, J.blowupMap_blowupToBase, ← Category.assoc,
          show w ≫ (J.comap i).blowupToBase = v from (J.comap i).blowupLift_blowupToBase _ _, hv]
      · rwa [Scheme.IdealSheafData.comap_comp]
    have hh := Scheme.Hom.le_ker_comp w (J.blowupMap i)
    rwa [← hw, Scheme.IdealSheafData.ker_subschemeι] at hh

namespace GraphDivisors

private theorem regular_generator {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (U : X.affineOpens) {a : Γ(X, U)}
    (h : I.ideal U = Ideal.span {a}) : IsSMulRegular Γ(X, U) a := by
  choose V hV hx b hb he using fun x : U.val ↦
    hI.exists_eq_span_singleton_le U.val x.property
  intro r s heq
  change a * r = a * s at heq
  refine X.sheaf.eq_of_locally_eq' (fun x ↦ (V x).val) U.val
    (fun x ↦ homOfLE (hV x)) ?_ r s ?_
  · intro x hxU
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩
  intro x
  let f := (X.presheaf.map (homOfLE (hV x)).op).hom
  have hspan : Ideal.span {b x} = Ideal.span {f a} := by
    rw [← he x, ← I.map_ideal (U := V x) (V := U) (hV x), h, Ideal.map_span, Set.image_singleton]
    rfl
  apply (hb x).of_span_singleton_le hspan.le
  change f a * f r = f a * f s
  rw [← map_mul, ← map_mul, heq]

private theorem regular_exchange {R A C : Type u} [CommRing R] [CommRing A] [CommRing C]
    (f : R →+* A) (g : R →+* C) (hg : Function.Surjective g)
    {a b : R} (ha : IsSMulRegular R a)
    (hf : RingHom.ker f = Ideal.span {a}) (hg' : RingHom.ker g = Ideal.span {b})
    (hb : IsSMulRegular A (f b)) : IsSMulRegular C (g a) := by
  refine .of_right_eq_zero_of_smul fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hg y
  change g a * g x = 0 at hy
  have h : a * x ∈ RingHom.ker g := by rw [RingHom.mem_ker, map_mul, hy]
  rw [hg', Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have hz' : z ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    apply hb.right_eq_zero_of_smul
    rw [smul_eq_mul, ← map_mul, ← hz, map_mul,
      show f a = 0 from RingHom.mem_ker.mp (by rw [hf]; exact Ideal.mem_span_singleton_self a),
      zero_mul]
  rw [hf, Ideal.mem_span_singleton] at hz'
  obtain ⟨w, rfl⟩ := hz'
  have hx : x = b * w := ha (hz.trans (mul_left_comm _ _ _))
  rw [← RingHom.mem_ker, hg', Ideal.mem_span_singleton]
  exact ⟨w, hx⟩

/-- Two Cartier divisors meet in a Cartier divisor on either one as soon
as this holds on one of them. No noetherian hypothesis is needed. -/
theorem exchange {X Y Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i.ker.IsEffectiveCartier) (hj : j.ker.IsEffectiveCartier)
    (hji : (j.ker.comap i).IsEffectiveCartier) : (i.ker.comap j).IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro x
  obtain ⟨V, hx, b, _, hb⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hj (j x)
  obtain ⟨U, hUV, hxU, a, ha, he⟩ := hi.exists_eq_span_singleton_le V.val hx
  let b' := X.presheaf.map (homOfLE hUV).op b
  have hb' : j.ker.ideal U = Ideal.span {b'} := by
    rw [← j.ker.map_ideal (U := U) hUV, hb, Ideal.map_span, Set.image_singleton]
    rfl
  let W : Y.affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
  let T : Z.affineOpens := ⟨j ⁻¹ᵁ U.val, U.property.preimage j⟩
  let f := (i.app U.val).hom
  let g := (j.app U.val).hom
  refine ⟨T, hxU, g a, ?_, ?_⟩
  · apply regular_exchange f g (j.app_surjective U.val U.property) ha
      ((Scheme.Hom.ker_apply i U).symm.trans he) ((Scheme.Hom.ker_apply j U).symm.trans hb')
    apply regular_generator hji W
    rw [j.ker.ideal_comap_of_le i U W le_rfl, ← Scheme.Hom.app_eq_appLE, hb',
      Ideal.map_span, Set.image_singleton]
  · rw [i.ker.ideal_comap_of_le j U T le_rfl, ← Scheme.Hom.app_eq_appLE, he,
      Ideal.map_span, Set.image_singleton]

end GraphDivisors

/-- The exceptional divisor of the first blowup coincides with the strict
transform of the exceptional projective bundle under the target blowup. -/
theorem threefoldAmbientTransformGraph_sourceExceptional
    (d : threefoldAmbientTransformGraph o m a b hV ≅ (threefoldTargetCenterIdeal o m a b hV).blowup)
    (hd : d.hom ≫ (threefoldTargetCenterIdeal o m a b hV).blowupToBase =
      threefoldAmbientTransformGraphToTarget o m a b hV) :
    (threefoldCenterIdeal o a b hab).comap (threefoldAmbientTransformGraphToIntermediate o m a b hV) =
      ((threefoldTargetCenterIdeal o m a b hV).blowupMap
        (threefoldTargetExceptionalι o m a b hV)).ker.comap d.hom := by
  let J := threefoldTargetCenterIdeal o m a b hV
  let K := threefoldCenterIdeal o a b hab
  let u := threefoldAmbientTransformGraphToIntermediate o m a b hV
  let q := threefoldAmbientTransformGraphToTarget o m a b hV
  let F := (K.comap u).comap d.inv
  let j := threefoldTargetExceptionalι o m a b hV
  obtain ⟨e, he⟩ := threefoldAmbientTransformGraph_iso_firstResolution o m a b hV hab
  let r : J.blowup ≅ threefoldFirstResolution o a b hab := d.symm ≪≫ e
  let s := threefoldStrictTransformι o a b hab
  let i := s ≫ r.inv
  have hi : i.ker = J.comap J.blowupToBase := by
    have hk := Scheme.Hom.comap_ker_comp_of_isClosedImmersion s r.inv
    have hh := congrArg (fun I ↦ Scheme.IdealSheafData.comap I r.hom) hk
    rw [← Scheme.IdealSheafData.comap_comp, r.hom_inv_id, Scheme.IdealSheafData.comap_id] at hh
    have hr : r.hom = d.inv ≫ e.hom := rfl
    rw [show i.ker = s.ker.comap r.hom from hh, hr, Scheme.IdealSheafData.comap_comp]
    rw [← show J.comap q = s.ker.comap e.hom from
      threefoldAmbientTransformGraph_targetExceptional o m a b hV hab e he,
      ← show d.hom ≫ J.blowupToBase = q from hd, Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp _ d.inv,
      d.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hF : F = (K.comap K.blowupToBase).comap r.hom := by
    rw [show r.hom = d.inv ≫ e.hom from rfl, Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp K, show e.hom ≫ K.blowupToBase = u from he]
  have hFi : (F.comap i).IsEffectiveCartier := by
    rw [hF, ← Scheme.IdealSheafData.comap_comp _ i, show i ≫ r.hom = s by simp [i]]
    rw [← Scheme.IdealSheafData.comap_comp K,
      show s ≫ K.blowupToBase = threefoldExceptionalProductι o from threefoldStrictTransformι_comp o a b hab]
    unfold K
    rw [threefoldCenterIdeal_comap_exceptionalProduct]
    exact (threefoldCenterSection_isRelativeEffectiveCartier o a b hab).isEffectiveCartier
  have hproper : ((J.comap J.blowupToBase).comap F.subschemeι).IsEffectiveCartier := by
    rw [← hi]
    apply GraphDivisors.exchange i F.subschemeι
    · rw [hi]
      exact J.isEffectiveCartier_comap_blowupToBase
    · rw [Scheme.IdealSheafData.ker_subschemeι, hF]
      exact K.isEffectiveCartier_comap_blowupToBase.comap _
    · rwa [Scheme.IdealSheafData.ker_subschemeι]
  have ht : j.ker.comap J.blowupToBase = J.comap J.blowupToBase * F := by
    have h := threefoldAmbientTransformGraph_totalTransform o m a b hV hab
    change (threefoldExceptionalIdeal o).comap (q ≫ π) = J.comap q * K.comap u at h
    have H := congrArg (fun I ↦ Scheme.IdealSheafData.comap I d.inv) h
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_mul,
      ← Scheme.IdealSheafData.comap_comp _ d.inv q, ← Scheme.IdealSheafData.comap_comp J,
      show d.inv ≫ q = J.blowupToBase from (congrArg (d.inv ≫ ·) hd.symm).trans
        (d.inv_hom_id_assoc _)] at H
    rw [show j.ker = (threefoldExceptionalIdeal o).comap π from threefoldTargetExceptional_ker o m a b hV]
    exact H
  have hs := GraphDivisors.strictTransform_of_product J j F ht hproper
  rw [← hs, show F = (K.comap u).comap d.inv from rfl,
    ← Scheme.IdealSheafData.comap_comp _ d.hom, d.hom_inv_id, Scheme.IdealSheafData.comap_id]

/-- In the coordinates of the first resolution, the second projection is the
blowup of the target center. Its exceptional divisor is the strict transform
of the original exceptional product. Conversely, the first exceptional divisor
is the closed image of the restricted projective bundle, with the kernel of
the strict transform under the target blowup. -/
theorem threefoldFirstResolution_targetBlowup_divisors [SmoothOfRelativeDimension 2 p] :
    let W := threefoldFirstResolution o a b hab
    let u := threefoldFirstResolutionToIntermediate o a b hab
    let K := threefoldCenterIdeal o a b hab
    let J := threefoldTargetCenterIdeal o m a b hV
    let j := threefoldTargetExceptionalι o m a b hV
    ∃ (q : W ⟶ threefoldTarget o m a b hV) (e : W ≅ threefoldAmbientTransformGraph o m a b hV)
      (d : W ≅ J.blowup) (s : threefoldTargetExceptional o m a b hV ⟶ W),
      e.hom ≫ threefoldAmbientTransformGraphToIntermediate o m a b hV = u ∧
      e.hom ≫ threefoldAmbientTransformGraphToTarget o m a b hV = q ∧
      d.hom ≫ J.blowupToBase = q ∧ IsModification q ∧
      J.comap q = (threefoldStrictTransformι o a b hab).ker ∧
      K.comap u = (J.blowupMap j).ker.comap d.hom ∧
      IsClosedImmersion s ∧ s ≫ q = j ∧ s.ker = K.comap u ∧
      (J.comap q).IsEffectiveCartier ∧ (K.comap u).IsEffectiveCartier ∧
      ((K.comap u).comap (threefoldStrictTransformι o a b hab)).IsEffectiveCartier ∧
      ((J.comap q).comap s).IsEffectiveCartier ∧
      (threefoldExceptionalIdeal o).comap (q ≫ π) = J.comap q * K.comap u := by
  intro W u K J j
  obtain ⟨q, e, d, hu, hq, hd, hmod, _⟩ := threefoldFirstResolution_targetBlowup o m a b hV hab
  let uG := threefoldAmbientTransformGraphToIntermediate o m a b hV
  let qG := threefoldAmbientTransformGraphToTarget o m a b hV
  change e.hom ≫ threefoldAmbientTransformGraphToIntermediate o m a b hV = u at hu
  have hu' : e.symm.hom ≫ u = uG := by rw [← hu, Iso.symm_hom, Iso.inv_hom_id_assoc]
  have hd' : (e.symm ≪≫ d).hom ≫ J.blowupToBase = qG := by
    rw [Iso.trans_hom, Category.assoc, hd, ← hq, Iso.symm_hom, Iso.inv_hom_id_assoc]
  have hP : J.comap q = (threefoldStrictTransformι o a b hab).ker := by
    have h := threefoldAmbientTransformGraph_targetExceptional o m a b hV hab e.symm hu'
    rw [← hq, Scheme.IdealSheafData.comap_comp, h, ← Scheme.IdealSheafData.comap_comp,
      Iso.symm_hom, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  have hF : K.comap u = (J.blowupMap j).ker.comap d.hom := by
    have h := threefoldAmbientTransformGraph_sourceExceptional o m a b hV hab (e.symm ≪≫ d) hd'
    rw [← hu, Scheme.IdealSheafData.comap_comp, h, ← Scheme.IdealSheafData.comap_comp,
      Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hc : (J.comap j).IsEffectiveCartier := by
    rw [show J.comap j = (threefoldTargetCenterExceptionalι o m a b hV).ker from
      threefoldTargetCenterIdeal_comap_exceptional o m a b hV]
    exact threefoldTargetCenterExceptional_isEffectiveCartier o m a b hV hab
  have : IsIso (J.comap j).blowupToBase := (J.comap j).isIso_blowupToBase_iff.mpr hc
  let s := inv (J.comap j).blowupToBase ≫ J.blowupMap j ≫ d.inv
  have hs : s ≫ q = j := by
    rw [← hd, show s = inv (J.comap j).blowupToBase ≫ J.blowupMap j ≫ d.inv from rfl,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, J.blowupMap_blowupToBase,
      IsIso.inv_hom_id_assoc]
  refine ⟨q, e, d, s, hu, hq, hd, hmod, hP, hF, inferInstance, hs, ?_, ?_,
    K.isEffectiveCartier_comap_blowupToBase, ?_, ?_, ?_⟩
  · have h := Scheme.Hom.comap_ker_comp_of_isClosedImmersion (J.blowupMap j) d.inv
    have hh := congrArg (fun I ↦ Scheme.IdealSheafData.comap I d.hom) h
    rw [← Scheme.IdealSheafData.comap_comp, d.hom_inv_id, Scheme.IdealSheafData.comap_id] at hh
    rw [hF, show s = inv (J.comap j).blowupToBase ≫ J.blowupMap j ≫ d.inv from rfl,
      Scheme.Hom.ker_comp_of_isIso]
    exact hh
  · rw [← hd, Scheme.IdealSheafData.comap_comp]
    exact J.isEffectiveCartier_comap_blowupToBase.comap _
  · rw [← Scheme.IdealSheafData.comap_comp, show threefoldStrictTransformι o a b hab ≫ u =
        threefoldExceptionalProductι o from threefoldStrictTransformι_comp o a b hab]
    unfold K
    rw [threefoldCenterIdeal_comap_exceptionalProduct]
    exact (threefoldCenterSection_isRelativeEffectiveCartier o a b hab).isEffectiveCartier
  · rwa [← Scheme.IdealSheafData.comap_comp, hs]
  · have h := threefoldAmbientTransformGraph_totalTransform o m a b hV hab
    have H := congrArg (fun I ↦ Scheme.IdealSheafData.comap I e.hom) h
    rw [← Scheme.IdealSheafData.comap_comp _ e.hom, ← Category.assoc, hq,
      Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp _ e.hom,
      ← Scheme.IdealSheafData.comap_comp _ e.hom, hq, hu] at H
    exact H

end DKInequality
