module

public import DKInequality.ThreefoldCenterSection
public import DKInequality.ThreefoldExceptionalFiber
public import DKInequality.ThreefoldExceptionalSections
public import DKInequality.ThreefoldPointBlowupSmooth
public import DKInequality.ThreefoldSource
public import DKInequality.ProductResolution
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-! Geometry of the blowup of the intermediate threefold along its exceptional section. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)

local notation "pLine" => TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)
local notation "K" => Spec (CommRingCat.of k)

variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- The projective line is projective for its given structure morphism. -/
theorem projectiveLine_projectiveOver (k : Type u) [Field k] :
    @Scheme.IsProjectiveOver k _ (projectiveLine k)
      ⟨TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)⟩ := by
  let _ : (projectiveLine k).Over (Spec (.of k)) :=
    ⟨TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)⟩
  exact ⟨⟨(Fin 2 → k), inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance,
    ⟨Category.id_comp _⟩⟩⟩

/-- The structure map of U over the ground field. -/
abbrev threefoldIntermediateToField : threefoldIntermediate o ⟶ K :=
  pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine ≫ threefoldBaseBlowupMap o ≫ p

theorem threefoldIntermediate_projective (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    @Scheme.IsProjectiveOver k _ (threefoldIntermediate o) ⟨threefoldIntermediateToField o⟩ := by
  let _ : (threefoldBlownUpBase o).Over K := ⟨threefoldBaseBlowupMap o ≫ p⟩
  let _ : (projectiveLine k).Over K := ⟨pLine⟩
  let _ : (threefoldIntermediate o).Over K := ⟨threefoldIntermediateToField o⟩
  have : (projectiveLine k).IsProjectiveOver k := projectiveLine_projectiveOver k
  have : (threefoldBlownUpBase o).IsProjectiveOver k :=
    blowup_projective p hS (threefoldPointIdeal o)
  exact @isProjectiveOver_pullback_of_over k _ (threefoldBlownUpBase o) (projectiveLine k)
    ⟨threefoldBaseBlowupMap o ≫ p⟩ ⟨pLine⟩ ‹(threefoldBlownUpBase o).IsProjectiveOver k›
    ‹(projectiveLine k).IsProjectiveOver k› ⟨threefoldIntermediateToField o⟩ rfl

/-- The blowup W along the actual signed section is projective over the ground field. -/
theorem threefoldFirstResolution_projective (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    @Scheme.IsProjectiveOver k _ (threefoldFirstResolution o σ₁ σ₂ hσ)
      ⟨threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ ≫ threefoldIntermediateToField o⟩ :=
  blowup_projective (threefoldIntermediateToField o) (threefoldIntermediate_projective o hS)
    (threefoldCenterIdeal o σ₁ σ₂ hσ)

theorem threefoldFirstResolutionToSource_proper (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    IsProper (threefoldFirstResolutionToSource o σ₁ σ₂ hσ) := by
  let _ : S.Over K := ⟨p⟩
  let _ : S.IsProjectiveOver k := hS
  have hp : IsProper p := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have hβ : IsProper (threefoldIntermediateToSource o) :=
    MorphismProperty.of_isPullback (threefoldIntermediateToSource_isPullback o).flip
      (show IsProper (threefoldBaseBlowupMap o) from inferInstance)
  let _ : (threefoldIntermediate o).Over K := ⟨threefoldIntermediateToField o⟩
  let _ : (threefoldIntermediate o).IsProjectiveOver k := threefoldIntermediate_projective o hS
  have : IsProper (threefoldIntermediateToField o) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian (threefoldIntermediate o) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldIntermediateToField o)
  change IsProper ((threefoldCenterIdeal o σ₁ σ₂ hσ).blowupToBase ≫ threefoldIntermediateToSource o)
  infer_instance

/-- The exceptional divisor of the surface point blowup is smooth of dimension
one over the ground field. -/
theorem threefoldExceptional_smooth [SmoothOfRelativeDimension 2 p] :
    SmoothOfRelativeDimension 1 (threefoldExceptionalToField o) := by
  obtain ⟨e, he⟩ := threefoldExceptional_projectiveLine o
  have hf : (threefoldExceptionalFiberIso o).hom ≫ pullback.snd _ _ =
      threefoldExceptionalToField o := by
    have h := pullback.condition (f := threefoldBaseBlowupMap o) (g := o.left)
    have h' := congrArg (· ≫ p) h
    rw [Category.assoc, Category.assoc, show o.left ≫ p = 𝟙 K from Over.w o] at h'
    have h'' : pullback.fst (threefoldBaseBlowupMap o) o.left ≫ threefoldBaseBlowupMap o ≫ p =
        pullback.snd (threefoldBaseBlowupMap o) o.left := h'.trans (Category.comp_id _)

    rw [← h'', ← Category.assoc, threefoldExceptionalFiberIso_hom_fst]
  rw [hf] at he
  let Q : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 1
  have : Q.RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  apply (Q.cancel_left_of_respectsIso e.hom _).mp
  rw [he, ← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact projectiveLine.smoothOfRelativeDimension k

/-- The scheme cut out by the center ideal is a smooth curve over the ground field. -/
theorem threefoldCenter_smooth [SmoothOfRelativeDimension 2 p] :
    SmoothOfRelativeDimension 1
      ((threefoldCenterIdeal o σ₁ σ₂ hσ).subschemeι ≫ threefoldIntermediateToField o) := by
  let Q : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 1
  have : Q.RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  apply (Q.cancel_left_of_respectsIso (threefoldCenterIso o σ₁ σ₂ hσ).hom _).mp
  rw [← Category.assoc, threefoldCenterIso_hom_comp]
  change SmoothOfRelativeDimension 1
    (threefoldCenterι o σ₁ σ₂ hσ ≫ pullback.fst _ pLine ≫ threefoldBaseBlowupMap o ≫ p)
  rw [← Category.assoc, threefoldCenterι_fst]
  exact threefoldExceptional_smooth o

/-- For every positive manuscript parameter the actual exceptional twists supply
an embedded smooth center and a projective first blowup with a proper map to X. -/
theorem exists_threefoldFirstResolution_of_pos [SmoothOfRelativeDimension 2 p]
    (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) {m : ℕ} (hm : 0 < m) :
    let L := threefoldExceptionalTwist o m
    ∃ (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
      SmoothOfRelativeDimension 1
        ((threefoldCenterIdeal o a b hab).subschemeι ≫ threefoldIntermediateToField o) ∧
      @Scheme.IsProjectiveOver k _ (threefoldFirstResolution o a b hab)
        ⟨threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o⟩ ∧
      IsProper (threefoldFirstResolutionToSource o a b hab) := by
  obtain ⟨a, b, hab⟩ := threefoldExceptionalTwist_sections o hm
  exact ⟨a, b, hab, threefoldCenter_smooth o a b hab,
    threefoldFirstResolution_projective o a b hab hS,
    threefoldFirstResolutionToSource_proper o a b hab hS⟩

/-- The intermediate product is integral for the integral smooth surface of the
construction. -/
theorem threefoldIntermediate_integral [IsIntegral S] [SmoothOfRelativeDimension 2 p] :
    IsIntegral (threefoldIntermediate o) := by
  let g := threefoldBaseBlowupMap o ≫ p
  have := threefoldBlownUpBase_integral o
  have hg := threefoldBaseBlowup_smooth o
  have := SmoothOfRelativeDimension.smooth 2 g
  have : IsLocallyNoetherian (threefoldBlownUpBase o) := LocallyOfFiniteType.isLocallyNoetherian g
  exact threefoldSource_integral g

/-- The restriction of U to the complement of the exceptional divisor lies
away from the center Γ. -/
theorem threefoldCenterIdeal_compl_support_dense [IsIntegral S] [SmoothOfRelativeDimension 2 p] :
    Dense (((threefoldCenterIdeal o σ₁ σ₂ hσ).support.compl :
      (threefoldIntermediate o).Opens) : Set (threefoldIntermediate o)) := by
  let B := threefoldBlownUpBase o
  let U := threefoldIntermediate o
  let E := threefoldExceptionalIdeal o
  let i := threefoldCenterι o σ₁ σ₂ hσ
  let I := threefoldCenterIdeal o σ₁ σ₂ hσ
  let b : U ⟶ B := pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine
  let g := threefoldBaseBlowupMap o ≫ p
  have hg := threefoldBaseBlowup_smooth o
  have := SmoothOfRelativeDimension.smooth 2 g
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian g
  let V : B.Opens := E.support.compl
  have hdom : IsSchemeTheoreticallyDominant V.ι :=
    (threefoldExceptionalIdeal_isEffectiveCartier o).isSchemeTheoreticallyDominant_support_compl_ι
  have hd : Dense (E.support.compl : Set B) := by
    simpa only [DenseRange, Scheme.Opens.range_ι] using V.ι.denseRange
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have := SmoothOfRelativeDimension.smooth 1 pLine
  have hb : IsOpenMap b := b.isOpenMap
  have hI : (I.support : Set U) = Set.range i := by
    let e := threefoldCenterIso o σ₁ σ₂ hσ
    have he : Function.Surjective e.hom := e.hom.surjective
    have hx : e.hom ≫ I.subschemeι = i := threefoldCenterIso_hom_comp o σ₁ σ₂ hσ
    rw [← I.range_subschemeι, ← hx]
    ext u
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := he z
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨e.hom w, rfl⟩
  refine (hd.preimage hb).mono fun u hu hi ↦ ?_
  have hi' : u ∈ Set.range i := hI ▸ hi
  obtain ⟨z, rfl⟩ := hi'
  have hz : b (i z) = threefoldExceptionalι o z := by
    rw [← Scheme.Hom.comp_apply, threefoldCenterι_fst]
  exact hu (by rw [hz, ← E.range_subschemeι]; exact Set.mem_range_self z)

/-- The first blowup u : W → U is a modification. The effective exceptional
divisor gives a scheme-theoretically dense complement upstairs. -/
theorem threefoldFirstResolutionToIntermediate_modification [IsIntegral S]
    [SmoothOfRelativeDimension 2 p] (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    IsModification (threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ) := by
  let I := threefoldCenterIdeal o σ₁ σ₂ hσ
  let f := I.blowupToBase
  let t := f ≫ threefoldIntermediateToField o
  let _ : (threefoldIntermediate o).Over K := ⟨threefoldIntermediateToField o⟩
  let _ : (threefoldIntermediate o).IsProjectiveOver k := threefoldIntermediate_projective o hS
  have : IsProper (threefoldIntermediateToField o) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian (threefoldIntermediate o) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldIntermediateToField o)
  let _ : I.blowup.Over K := ⟨t⟩
  let _ : I.blowup.IsProjectiveOver k := threefoldFirstResolution_projective o σ₁ σ₂ hσ hS
  have : IsProper t := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian t
  change IsModification f
  refine ⟨⟨I.support.compl, threefoldCenterIdeal_compl_support_dense o σ₁ σ₂ hσ, ?_, ?_⟩⟩
  · have himm := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
    rw [Scheme.IdealSheafData.compl_support_comap] at himm
    have : IsSchemeTheoreticallyDominant (f ⁻¹ᵁ I.support.compl).ι := himm
    simpa only [DenseRange, Scheme.Opens.range_ι] using (f ⁻¹ᵁ I.support.compl).ι.denseRange
  · exact inferInstanceAs (IsIso (I.blowupToBase ∣_ I.support.compl))

/-- The scheme W is integral. Its dense open away from the exceptional divisor
is an open subscheme of the integral intermediate product. -/
theorem threefoldFirstResolution_integral [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    IsIntegral (threefoldFirstResolution o σ₁ σ₂ hσ) := by
  let I := threefoldCenterIdeal o σ₁ σ₂ hσ
  let f := I.blowupToBase
  have : IsIntegral (threefoldIntermediate o) := threefoldIntermediate_integral o
  have : IsModification f := threefoldFirstResolutionToIntermediate_modification o σ₁ σ₂ hσ hS
  have hi : IrreducibleSpace I.blowup := (IsModification.birational f).irreducibleSpace
  have himm := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
  rw [Scheme.IdealSheafData.compl_support_comap] at himm
  have : IsSchemeTheoreticallyDominant (f ⁻¹ᵁ I.support.compl).ι := himm
  have : IsIso (f ∣_ I.support.compl) := inferInstanceAs
    (IsIso (I.blowupToBase ∣_ I.support.compl))
  let V : (threefoldIntermediate o).Opens := I.support.compl
  have : IsReduced ((f ⁻¹ᵁ V).toScheme) :=
    isReduced_of_isOpenImmersion ((f ∣_ V) ≫ V.ι)
  let t := f ≫ threefoldIntermediateToField o
  let _ : I.blowup.Over K := ⟨t⟩
  let _ : I.blowup.IsProjectiveOver k := threefoldFirstResolution_projective o σ₁ σ₂ hσ hS
  have : IsProper t := Scheme.IsProjectiveOver.isProper k
  have : IsNoetherian I.blowup := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType t
  have := IsSchemeTheoreticallyDominant.isReduced (f ⁻¹ᵁ I.support.compl).ι
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The point blowup induces a modification of the product source. -/
theorem threefoldIntermediateToSource_modification [IsIntegral S] [SmoothOfRelativeDimension 2 p] :
    IsModification (threefoldIntermediateToSource o) := by
  have : IsModification (threefoldBaseBlowupMap o) := threefoldBaseBlowup_modification o
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have := SmoothOfRelativeDimension.smooth 1 pLine
  exact modification_of_open_baseChange (threefoldIntermediateToSource_isPullback o)
    (pullback.fst (threefoldBaseBlowupMap o ≫ p) pLine).isOpenMap
    (pullback.fst p pLine).isOpenMap

/-- The first projection from W to the actual product source X is a modification. -/
theorem threefoldFirstResolutionToSource_modification [IsIntegral S]
    [SmoothOfRelativeDimension 2 p] (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    IsModification (threefoldFirstResolutionToSource o σ₁ σ₂ hσ) := by
  have : IsModification (threefoldIntermediateToSource o) := threefoldIntermediateToSource_modification o
  have : IsModification (threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ) :=
    threefoldFirstResolutionToIntermediate_modification o σ₁ σ₂ hσ hS
  infer_instance

/-- For the choice m = 1, the actual signed center supplies an integral projective
blowup and a modification of the product source. -/
theorem exists_threefoldFirstResolution_one [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    let L := threefoldExceptionalTwist o 1
    ∃ (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
      IsIntegral (threefoldFirstResolution o a b hab) ∧
      @Scheme.IsProjectiveOver k _ (threefoldFirstResolution o a b hab)
        ⟨threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o⟩ ∧
      IsModification (threefoldFirstResolutionToSource o a b hab) := by
  obtain ⟨a, b, hab⟩ := threefoldExceptionalTwist_one_sections o
  exact ⟨a, b, hab, threefoldFirstResolution_integral o a b hab hS,
    threefoldFirstResolution_projective o a b hab hS,
    threefoldFirstResolutionToSource_modification o a b hab hS⟩

end DKInequality
