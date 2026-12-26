module

public import DKInequality.ThreefoldCenterSmoothChart
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! Local plane models for the first resolution. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TauCeti.AlgebraicGeometry

namespace DKInequality

universe u

variable {k : Type u} [Field k]
variable {U : Scheme.{u}} (s : U ⟶ Spec (.of k))

/-- The locally two-generated center is the scheme-theoretic inverse image of
the origin under its coordinate map. -/
theorem affineCenter_comap_eq_origin {V : U.affineOpens}
    (J : U.IdealSheafData) (a b : Γ(U, V)) (h : J.ideal V = Ideal.span {a, b}) :
    letI := (affineStructureMap s V.val).hom.toAlgebra
    J.comap V.property.fromSpec =
      (planeOrigin k).ker.comap (Spec.map (CommRingCat.ofHom (planePairMap a b).toRingHom)) := by
  let := (affineStructureMap s V.val).hom.toAlgebra
  rw [J.comap_fromSpec_eq_ofIdealTop (U := V.val) V.property, planeOrigin_ker,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  rw [h]
  congr 2
  change Ideal.span {a, b} =
    (elementaryCenter (X : k[X])).map (planePairMap a b).toRingHom
  rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    planePairMap_X, planePairMap_C_X]

/-- A smooth-at point of an affine morphism of finite presentation lies in a
principal open whose restriction is smooth. -/
theorem exists_smooth_open_of_isSmoothAt {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B] (q : PrimeSpectrum B)
    [Algebra.IsSmoothAt A q.asIdeal] :
    ∃ (T : Scheme.{u}) (j : T ⟶ Spec (.of B)), IsOpenImmersion j ∧
      q ∈ Set.range j ∧ Smooth (j ≫ Spec.algebraMap A B) := by
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth A q.asIdeal
  let j := Spec.algebraMap B (Localization.Away f)
  refine ⟨_, j, Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of B) f, ?_, ?_⟩
  · change q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away f)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact hf
  · rw [show j ≫ Spec.algebraMap A B = Spec.algebraMap A (Localization.Away f) by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr hs)

/-- Base change of the plane blowup along a smooth morphism is smooth over k. -/
theorem planeOriginIdealBlowup_smooth_of_smooth {T : Scheme.{u}}
    (g : T ⟶ Spec (.of k[X][X])) [Smooth g] :
    Smooth (((planeOrigin k).ker.comap g).blowupToBase ≫ g ≫ Spec.algebraMap k k[X][X]) := by
  let P := (planeOrigin k).ker
  let c := P.blowupMap g
  have hc : Smooth c :=
    MorphismProperty.of_isPullback (P.isPullback_blowupMap_of_flat g) inferInstance
  have h := planeOriginIdealBlowup_smooth k
  have : Smooth (P.blowupToBase ≫ Spec.algebraMap k k[X][X]) :=
    SmoothOfRelativeDimension.smooth 2 _
  have h' : Smooth (c ≫ P.blowupToBase ≫ Spec.algebraMap k k[X][X]) := inferInstance
  rw [← Category.assoc, P.blowupMap_blowupToBase g, Category.assoc] at h'
  exact h'

variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- At every point of the center there is an open neighborhood on which
the center ideal is the pullback of the origin along a smooth plane map. -/
theorem threefoldCenterIdeal_exists_planeOpen [SmoothOfRelativeDimension 2 p]
    (y : threefoldExceptional o) :
    ∃ (T : Scheme.{u}) (j : T ⟶ threefoldIntermediate o) (g : T ⟶ Spec (.of k[X][X])),
      IsOpenImmersion j ∧ threefoldCenterι o σ₁ σ₂ hσ y ∈ Set.range j ∧ Smooth g ∧
      j ≫ threefoldIntermediateToField o = g ≫ Spec.algebraMap k k[X][X] ∧
      (threefoldCenterIdeal o σ₁ σ₂ hσ).comap j = (planeOrigin k).ker.comap g := by
  obtain ⟨V, hy, a, b, hab, hs⟩ := threefoldCenterIdeal_exists_smoothAffinePair o σ₁ σ₂ hσ y
  let s := threefoldIntermediateToField o
  let R : CommRingCat := Γ(threefoldIntermediate o, V)
  let r := affineStructureMap s V.val
  let _ : Algebra k R := r.hom.toAlgebra
  let φ : k[X][X] →ₐ[k] R := planePairMap a b
  let _ : Algebra k[X][X] R := φ.toRingHom.toAlgebra
  have hTower : IsScalarTower k k[X][X] R :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (φ.commutes z).symm
  have hi : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  have hS := threefoldIntermediateToField_smooth o
  have hr : V.property.fromSpec ≫ s = Spec.map r := V.property.fromSpec_comp_eq_SpecMap s
  have hfts : LocallyOfFiniteType (V.property.fromSpec ≫ s) := inferInstance
  have hrFT : LocallyOfFiniteType (Spec.map r) := hr ▸ hfts
  have hft : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hrFT
  have : Algebra.FiniteType k[X][X] R := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X][X] R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let q := V.property.primeIdealOf ⟨threefoldCenterι o σ₁ σ₂ hσ y, hy⟩
  have hs' : Algebra.IsSmoothAt k[X][X] q.asIdeal := hs
  obtain ⟨T, j, hj, hq, hg⟩ := exists_smooth_open_of_isSmoothAt (A := k[X][X]) q
  let g := j ≫ Spec.algebraMap k[X][X] R
  refine ⟨T, j ≫ V.property.fromSpec, g, inferInstance, ?_, hg, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hq
    refine ⟨z, ?_⟩
    rw [Scheme.Hom.comp_apply, hz, V.property.fromSpec_primeIdealOf]
  · rw [Category.assoc, hr, Category.assoc]
    congr 1
    change Spec.map r = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact IsScalarTower.algebraMap_apply k k[X][X] R z
  · rw [Scheme.IdealSheafData.comap_comp, affineCenter_comap_eq_origin s _ a b hab,
      ← Scheme.IdealSheafData.comap_comp]

/-- The actual blowup of the center section is smooth over the field. -/
theorem threefoldFirstResolution_smooth [SmoothOfRelativeDimension 2 p] :
    Smooth (threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ ≫
      threefoldIntermediateToField o) := by
  let U := threefoldIntermediate o
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let s := threefoldIntermediateToField o
  let B := J.blowup
  let q := J.blowupToBase
  let D := J.support.compl
  have hs := threefoldIntermediateToField_smooth o
  have hl (x : B) : ∃ (T : Scheme.{u}) (j : T ⟶ B),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ Smooth (j ≫ q ≫ s) := by
    by_cases h : q x ∈ J.support
    · have hJ : (J.support : Set U) = Set.range (threefoldCenterι o σ₁ σ₂ hσ) :=
        (Scheme.Hom.support_ker _).trans
          (threefoldCenterι o σ₁ σ₂ hσ).isClosedEmbedding.isClosed_range.closure_eq
      change q x ∈ (J.support : Set U) at h
      rw [hJ] at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨T, j, g, hj, hz, hg, hover, hcomap⟩ :=
        threefoldCenterIdeal_exists_planeOpen o σ₁ σ₂ hσ y
      let a := J.blowupMap j
      refine ⟨_, a, inferInstanceAs (IsOpenImmersion (J.blowupMap j)), ?_, ?_⟩
      · change x ∈ a.opensRange
        rw [J.opensRange_blowupMap j]
        change q x ∈ Set.range j
        rwa [← hy]
      · rw [← Category.assoc, J.blowupMap_blowupToBase j, Category.assoc, hover]
        have he : J.comap j = (planeOrigin k).ker.comap g := hcomap
        rw [he]
        exact planeOriginIdealBlowup_smooth_of_smooth g
    · refine ⟨(q ⁻¹ᵁ D).toScheme, (q ⁻¹ᵁ D).ι, inferInstance, ?_, ?_⟩
      · exact ⟨⟨x, h⟩, rfl⟩
      · have : IsIso (q ∣_ D) := inferInstanceAs (IsIso (J.blowupToBase ∣_ J.support.compl))
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
        infer_instance
  choose T j hj hx hsm using hl
  let 𝒰 : B.OpenCover := .mkOfCovers B T j (fun x ↦ ⟨x, by
    have := hj x
    exact hx x⟩) hj
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  change Smooth (q ≫ s)
  exact IsZariskiLocalAtSource.of_openCover 𝒰 hsm

/-- The first resolution has relative dimension three for the integral projective
surface in the construction. Its modification to the intermediate product
preserves the Krull dimension over the ground field. -/
theorem threefoldFirstResolution_smoothOfRelativeDimension [IsIntegral S]
    [SmoothOfRelativeDimension 2 p] (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    SmoothOfRelativeDimension 3 (threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ ≫
      threefoldIntermediateToField o) := by
  let g := threefoldBaseBlowupMap o ≫ p
  let q := threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ
  let s := threefoldIntermediateToField o
  have hg : SmoothOfRelativeDimension 2 g := threefoldBaseBlowup_smooth o
  have hline := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hline
  have hs : SmoothOfRelativeDimension 3 s := by
    change SmoothOfRelativeDimension (1 + 2)
      (pullback.fst g (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫ g)
    infer_instance
  have : Smooth s := SmoothOfRelativeDimension.smooth 3 s
  have : Smooth (q ≫ s) := threefoldFirstResolution_smooth o σ₁ σ₂ hσ
  have : IsIntegral (threefoldIntermediate o) := threefoldIntermediate_integral o
  have : IsModification q := threefoldFirstResolutionToIntermediate_modification o σ₁ σ₂ hσ hS
  have hbir := IsModification.birational q
  have := hbir.irreducibleSpace
  have hdim := hbir.topologicalKrullDim_eq_of_locallyOfFiniteType (q ≫ s) s
  exact smoothOfRelativeDimension_of_topologicalKrullDim_eq (q ≫ s)
    (hdim.trans (topologicalKrullDim_eq_of_smoothOfRelativeDimension s))

end DKInequality
