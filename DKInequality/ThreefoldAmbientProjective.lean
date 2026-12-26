module

public import DKInequality.ThreefoldOpenTargetChart
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-! The elementary transform with the intermediate projective bundle kept in
its presentation as the projectivization of the ambient dual. -/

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
local notation "bMap" => threefoldBaseBlowupMap o ≫ p

/-- The ambient dual of the elementary kernel. -/
abbrev threefoldAmbientDual : QuasicoherentSheaf B :=
  (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o))

local notation "Q₀" => threefoldAmbientDual o
local notation "Qopen₀" => ((QuasicoherentSheaf.pullback j₀).obj Q₀)

/-- The intermediate projective bundle in its presentation by the ambient dual. -/
abbrev threefoldAmbientProjective : Scheme.{u} := ((gradedSymmetricAlgebra B).obj Q₀).obj.relativeProj

abbrev threefoldAmbientProjectiveToBase : threefoldAmbientProjective o ⟶ B :=
  ((gradedSymmetricAlgebra B).obj Q₀).obj.relativeProjToBase

set_option backward.isDefEq.respectTransparency false in
open FiniteLocallyFreeSheaf in
@[expose] def dualQuasicoherentIsoFree {X : Scheme.{u}} {E : FiniteLocallyFreeSheaf X}
    (ι : Type u) [Finite ι] (e : E ≅ free X ι) :
    (toQuasicoherent X).obj (dual E) ≅ QuasicoherentSheaf.free X ι := by
  let e' : dual E ≅ free X ι := dualFunctor.mapIso e.symm.op ≪≫ (freeIsoDual X ι).symm
  let q : (toQuasicoherent X).obj (free X ι) ≅ QuasicoherentSheaf.free X ι :=
    ObjectProperty.isoMk _ (eqToIso (toQuasicoherent_obj_obj X (free X ι)) ≪≫
      eqToIso (free_obj X ι) ≪≫ eqToIso (QuasicoherentSheaf.free_obj X ι).symm)
  exact (toQuasicoherent X).mapIso e' ≪≫ q

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
open FiniteLocallyFreeSheaf in
/-- The trivialization of the ambient dual over the whole blown-up base. -/
@[expose] def threefoldAmbientDualIsoFree : Q₀ ≅ QuasicoherentSheaf.free B (ULift.{u} (Fin 2)) :=
  dualQuasicoherentIsoFree (ULift.{u} (Fin 2)) (E := threefoldAmbientBundle o)
    (ObjectProperty.isoMk _ (unitBiprodIsoFree B))

set_option backward.isDefEq.respectTransparency false in
/-- The ambient projective bundle is the existing intermediate product, over the same base. -/
@[expose] def threefoldAmbientProjectiveIsoIntermediate :
    { e : threefoldAmbientProjective o ≅ threefoldIntermediate o //
      e.hom ≫ pullback.fst (bMap) (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) =
        threefoldAmbientProjectiveToBase o } := by
  let e := (gradedSymmetricAlgebra B).mapIso (threefoldAmbientDualIsoFree o)
  let d := freeRankTwoRelativeProjIsoThreefoldProduct (bMap)
  exact ⟨relativeProjIsoOfGradedIso e ≪≫ d.val, by
    rw [Iso.trans_hom, Category.assoc, d.property, relativeProjIsoOfGradedIso_over]⟩

set_option backward.isDefEq.respectTransparency false in
instance : IsProper (threefoldAmbientProjectiveToBase o) := by
  rw [← (threefoldAmbientProjectiveIsoIntermediate o).property]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Comparison from the restricted ambient projective bundle into the one over the whole base. -/
@[expose] def threefoldAmbientProjectiveRestriction :
    ((gradedSymmetricAlgebra D).obj Qopen₀).obj.relativeProj ⟶ threefoldAmbientProjective o :=
  (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j₀ Q₀)).hom ≫
    relativeProjMapOfAffine ((gradedSymmetricAlgebra B).obj Q₀) j₀

set_option backward.isDefEq.respectTransparency false in
theorem threefoldAmbientProjectiveRestriction_cartesian :
    IsPullback (threefoldAmbientProjectiveRestriction o)
      ((gradedSymmetricAlgebra D).obj Qopen₀).obj.relativeProjToBase
      (threefoldAmbientProjectiveToBase o) j₀ := by
  let e := relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j₀ Q₀)
  refine (isPullback_relativeProjMapOfAffine ((gradedSymmetricAlgebra B).obj Q₀) j₀).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · exact (Category.comp_id _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact relativeProjIsoOfGradedIso_over (gradedSymmetricAlgebraPullbackIso j₀ Q₀)

instance : IsOpenImmersion (threefoldAmbientProjectiveRestriction o) :=
  MorphismProperty.of_isPullback (threefoldAmbientProjectiveRestriction_cartesian o).flip
    (show IsOpenImmersion j₀ from inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- The affine projective chart of the ambient bundle in the chosen dual basis. -/
@[expose] def threefoldAmbientProjectiveChart (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q₀).obj, U.toOpens)) :
    projectiveLine Γ(B, U.toOpens) ⟶ threefoldAmbientProjective o :=
  (symmetricBasisProjIso Q₀ U v).inv ≫ ((gradedSymmetricAlgebra B).obj Q₀).obj.relativeProjCover.f U

set_option backward.isDefEq.respectTransparency false in
instance (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q₀).obj, U.toOpens)) :
    IsOpenImmersion (threefoldAmbientProjectiveChart o U v) := by
  unfold threefoldAmbientProjectiveChart
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The ambient projective chart is the entire bundle over the affine base chart. -/
theorem threefoldAmbientProjectiveChart_cartesian (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q₀).obj, U.toOpens)) :
    IsPullback (threefoldAmbientProjectiveChart o U v)
      (TauCeti.SymmetricAlgebra.projToSpec Γ(B, U.toOpens) (Fin 2 → Γ(B, U.toOpens)))
      (threefoldAmbientProjectiveToBase o) U.property.fromSpec := by
  let A := ((gradedSymmetricAlgebra B).obj Q₀).obj
  let d := symmetricBasisProjIso Q₀ U v
  have hd : d.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(B, U.toOpens) (Fin 2 → Γ(B, U.toOpens)) =
      Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) := by
    change ((symmetricSectionsProjIso Q₀ U.property).hom ≫
      (Proj.symmetricAlgebraMapIso _ v.equivFun.symm).hom) ≫ _ = _
    rw [Category.assoc]
    erw [Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over Q₀ U.property
  refine (A.isPullback_relativeProjCover U).flip.of_iso' d.symm (Iso.refl _) U.property.isoSpec.symm
    (Iso.refl _) ?_ ?_ (by simp; rfl) ?_
  · exact (Category.comp_id _).symm
  · have h := (congrArg (d.inv ≫ ·) hd).symm.trans (Iso.inv_hom_id_assoc _ _)
    exact congrArg (· ≫ U.property.isoSpec.inv) h
  · rw [Iso.refl_hom, Category.comp_id]
    exact (IsAffineOpen.isoSpec_inv_ι U.property).symm

set_option backward.isDefEq.respectTransparency false in
/-- The ambient bundle chart restricts without changing its polynomial coordinate. -/
theorem threefoldAmbientProjectiveChart_polynomial_restrict (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q₀).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(D, (affinePreimageChart j₀ U).toOpens)
      Γ((Qopen₀).obj, (affinePreimageChart j₀ U).toOpens))
    (hw : ∀ l, w l = pullbackQuasicoherentSection j₀ Q₀ (v l)) (l : Fin 2) :
    let W := affinePreimageChart j₀ U
    projectiveLine.polynomialChartι Γ(D, W.toOpens) l ≫ (symmetricBasisProjIso Qopen₀ W w).inv ≫
      ((gradedSymmetricAlgebra D).obj Qopen₀).obj.relativeProjCover.f W ≫
      threefoldAmbientProjectiveRestriction o =
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ((j₀).app U.toOpens).hom)) ≫
      projectiveLine.polynomialChartι Γ(B, U.toOpens) l ≫ threefoldAmbientProjectiveChart o U v := by
  simp only [threefoldAmbientProjectiveRestriction, threefoldAmbientProjectiveChart]
  exact symmetricBasisProjIso_affinePullback_polynomialChart j₀ Q₀ U v w hw l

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
theorem threefoldOpenTargetComparison_hom_toBase :
    (threefoldOpenTargetComparison o m a b hV).hom ≫ (π ∣_ threefoldTransformOpen o) =
      ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProjToBase := by
  apply (cancel_mono j₀).mp
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]
  change ((threefoldOpenTargetComparison o m a b hV).hom ≫ (Yopen).ι) ≫ π = _
  rw [threefoldOpenTargetComparison_hom_ι o m a b hV, Category.assoc,
    relativeProjMapOfAffine_over, ← Category.assoc]
  exact congrArg (· ≫ j₀) (relativeProjIsoOfGradedIso_over (gradedSymmetricAlgebraPullbackIso j₀ Q))
set_option backward.isDefEq.respectTransparency false in
/-- The projectivization of the dual inclusion on the open transform, with
values in the ambient projective bundle over the original blown-up base. -/
@[expose] def threefoldOpenTransformToAmbient : (Yopen).toScheme ⟶ threefoldAmbientProjective o :=
  (threefoldOpenTargetComparison o m a b hV).inv ≫
    (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom ≫
    threefoldAmbientProjectiveRestriction o

set_option backward.isDefEq.respectTransparency false in
theorem threefoldOpenTransformToAmbient_over :
    threefoldOpenTransformToAmbient o m a b hV ≫ threefoldAmbientProjectiveToBase o = (Yopen).ι ≫ π := by
  let d := threefoldOpenTargetComparison o m a b hV
  have := threefoldBundleDualInclusion_isIso_pullback o m a b hV
  have h := relativeProjIsoOfGradedIso_over ((gradedSymmetricAlgebra D).mapIso
    (asIso ((QuasicoherentSheaf.pullback j₀).map (threefoldBundleDualInclusion o m a b hV))).symm)
  change (d.inv ≫ (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom ≫
    threefoldAmbientProjectiveRestriction o) ≫ threefoldAmbientProjectiveToBase o = _
  rw [Category.assoc, Category.assoc, (threefoldAmbientProjectiveRestriction_cartesian o).w]
  unfold threefoldProjectivizedDualInclusionOnOpen
  rw [reassoc_of% h]
  have he : d.inv ≫ ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProjToBase =
      (π ∣_ threefoldTransformOpen o) :=
    (congrArg (d.inv ≫ ·) (threefoldOpenTargetComparison_hom_toBase o m a b hV)).symm.trans
      (Iso.inv_hom_id_assoc d _)
  exact ((reassoc_of% he) j₀).trans (morphismRestrict_ι π (threefoldTransformOpen o))

set_option backward.isDefEq.respectTransparency false in
/-- The open transform identifies the restrictions of the two bundles over the
complement of the exceptional divisor. -/
theorem threefoldOpenTransformToAmbient_cartesian :
    IsPullback (π ∣_ threefoldTransformOpen o) (threefoldOpenTransformToAmbient o m a b hV)
      j₀ (threefoldAmbientProjectiveToBase o) := by
  let d := threefoldOpenTargetComparison o m a b hV
  let e := threefoldProjectivizedDualInclusionOnOpen o m a b hV
  have he : e.hom ≫ ((gradedSymmetricAlgebra D).obj Qopen₀).obj.relativeProjToBase =
      ((gradedSymmetricAlgebra D).obj Qopen).obj.relativeProjToBase := by
    have := threefoldBundleDualInclusion_isIso_pullback o m a b hV
    exact relativeProjIsoOfGradedIso_over ((gradedSymmetricAlgebra D).mapIso
      (asIso ((QuasicoherentSheaf.pullback j₀).map (threefoldBundleDualInclusion o m a b hV))).symm)
  refine (threefoldAmbientProjectiveRestriction_cartesian o).flip.of_iso'
    (d.symm ≪≫ e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he, Iso.refl_hom, Category.comp_id]
    exact (congrArg (d.inv ≫ ·) (threefoldOpenTargetComparison_hom_toBase o m a b hV)).symm.trans
      (Iso.inv_hom_id_assoc d _)
  · exact (Category.assoc _ _ _).trans (Category.comp_id _).symm

/-- Closure of the actual open elementary transformation in the product of the
two projective bundles, before choosing coordinates in the trivial intermediate. -/
abbrev threefoldAmbientTransformGraph : Scheme.{u} :=
  graphClosure π (threefoldAmbientProjectiveToBase o) Yopen (threefoldOpenTransformToAmbient o m a b hV)
    (threefoldOpenTransformToAmbient_over o m a b hV)

/-- The first graph projection back to the actual transform target. -/
abbrev threefoldAmbientTransformGraphToTarget :
    threefoldAmbientTransformGraph o m a b hV ⟶ threefoldTarget o m a b hV :=
  graphClosureFst _ _ _ _ (threefoldOpenTransformToAmbient_over o m a b hV)

/-- The other graph projection, transported to the original intermediate scheme. -/
@[expose] def threefoldAmbientTransformGraphToIntermediate :
    threefoldAmbientTransformGraph o m a b hV ⟶ threefoldIntermediate o :=
  graphClosureSnd _ _ _ _ (threefoldOpenTransformToAmbient_over o m a b hV) ≫
    (threefoldAmbientProjectiveIsoIntermediate o).val.hom

set_option backward.isDefEq.respectTransparency false in
/-- Both projections of the ambient graph give modifications of the actual
projective bundles. -/
theorem threefoldAmbientTransformGraph_modifications [SmoothOfRelativeDimension 2 p]
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    IsModification (threefoldAmbientTransformGraphToTarget o m a b hV) ∧
      IsModification (threefoldAmbientTransformGraphToIntermediate o m a b hV) := by
  have : SmoothOfRelativeDimension 2 (bMap) := threefoldBaseBlowup_smooth o
  have : Smooth (bMap) := SmoothOfRelativeDimension.smooth 2 _
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian (bMap)
  have hrank := threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab
  have : SmoothOfRelativeDimension 1 π :=
    threefoldTargetProjection_smoothOfRelativeDimension o m a b hV hrank
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsLocallyNoetherian (threefoldTarget o m a b hV) := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsProper π := threefoldTargetProjection_isProper o m a b hV
  have : IsSchemeTheoreticallyDominant j₀ :=
    (threefoldExceptionalIdeal_isEffectiveCartier o).isSchemeTheoreticallyDominant_support_compl_ι
  have hd : Dense ((threefoldTransformOpen o) : Set B) := by
    simpa only [DenseRange, Scheme.Opens.range_ι] using (j₀).denseRange
  have hP := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hP
  have : Smooth (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) :=
    SmoothOfRelativeDimension.smooth 1 _
  have hρ : IsOpenMap (threefoldAmbientProjectiveToBase o) := by
    rw [← (threefoldAmbientProjectiveIsoIntermediate o).property]
    exact (pullback.fst (bMap) (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k))).isOpenMap.comp
      (threefoldAmbientProjectiveIsoIntermediate o).val.hom.isOpenMap
  have : QuasiCompact (π ⁻¹ᵁ threefoldTransformOpen o).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict π (threefoldTransformOpen o))
      (show QuasiCompact j₀ from inferInstance)
  have hπ : IsOpenMap π := Scheme.Hom.isOpenMap _
  let r := graphClosureSnd π (threefoldAmbientProjectiveToBase o) Yopen
    (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
  have hr : IsModification r :=
    isModification_graphClosureSnd_of_cartesian_open π (threefoldAmbientProjectiveToBase o)
    (threefoldTransformOpen o) (threefoldOpenTransformToAmbient o m a b hV)
    (threefoldOpenTransformToAmbient_over o m a b hV) (threefoldOpenTransformToAmbient_cartesian o m a b hV)
    (hd.preimage hρ)
  refine ⟨isModification_graphClosureFst (hd.preimage hπ), ?_⟩
  let e := (threefoldAmbientProjectiveIsoIntermediate o).val
  exact @IsModification.comp _ _ _ r e.hom hr (IsModification.of_isIso e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient graph also modifies the original source through the
intermediate scheme. -/
theorem threefoldAmbientTransformGraphToSource_modification [IsIntegral S] [SmoothOfRelativeDimension 2 p]
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    IsModification (threefoldAmbientTransformGraphToIntermediate o m a b hV ≫
      threefoldIntermediateToSource o) :=
  @IsModification.comp _ _ _ _ _ (threefoldAmbientTransformGraph_modifications o m a b hV hab).2
    (threefoldIntermediateToSource_modification o)

end DKInequality
