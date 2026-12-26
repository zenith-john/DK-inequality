module

public import DKInequality.RelativeProjAffineMorphism
public import DKInequality.ThreefoldOpenGraph
public import DKInequality.ThreefoldBundleProjective
public import DKInequality.ThreefoldCenterRegular
public import DKInequality.ThreefoldDualCoordinates
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! The center in the elementary-transform target over the exceptional curve. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

public section
noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

local notation "B" => threefoldBlownUpBase o
local notation "E" => threefoldExceptional o
local notation "i" => threefoldExceptionalι o

variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

set_option quotPrecheck false
local notation "V" => (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ :
  FiniteLocallyFreeSheaf B)

/-- The inclusion of the actual elementary-transform kernel into the trivial bundle. -/
@[expose] def threefoldBundleInclusion : V ⟶ threefoldAmbientBundle o :=
  threefoldKernelBundleInclusion o _ a b hV

local notation "Q" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V))
local notation "Q₀" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj
  (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o)))
local notation "F" => ((QuasicoherentSheaf.pullback i).obj Q)
local notation "G" => ((gradedSymmetricAlgebra E).obj F)
local notation "Y" => threefoldTarget o m a b hV
local notation "π" => threefoldTargetProjection o m a b hV

/-- The exceptional fiber of the projective target, presented by its actual
dual bundle on the exceptional curve. -/
abbrev threefoldTargetExceptional : Scheme.{u} := (G).obj.relativeProj

/-- Projection of the exceptional projective bundle to the exceptional curve. -/
abbrev threefoldTargetExceptionalProjection : threefoldTargetExceptional o m a b hV ⟶ E :=
  (G).obj.relativeProjToBase

private def threefoldTargetExceptionalComparison : (G).obj.relativeProj ≅
    ((GradedQuasicoherentAlgebra.pullback i).obj (threefoldTargetAlgebra o m a b hV)).obj.relativeProj :=
  relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso i Q)

/-- The morphism from the restricted projective bundle to the actual target. -/
def threefoldTargetExceptionalι : threefoldTargetExceptional o m a b hV ⟶ Y :=
  (threefoldTargetExceptionalComparison o m a b hV).hom ≫
    relativeProjMapOfAffine (threefoldTargetAlgebra o m a b hV) i

theorem threefoldTargetExceptionalι_eq_comparison :
    threefoldTargetExceptionalι o m a b hV =
      (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso i Q)).hom ≫
        relativeProjMapOfAffine (threefoldTargetAlgebra o m a b hV) i := by
  unfold threefoldTargetExceptionalι threefoldTargetExceptionalComparison
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional projective bundle is the scheme-theoretic fiber of the
target over the exceptional curve. -/
theorem threefoldTargetExceptional_isPullback :
    IsPullback (threefoldTargetExceptionalι o m a b hV)
      (threefoldTargetExceptionalProjection o m a b hV) π i := by
  let e := threefoldTargetExceptionalComparison o m a b hV
  refine (isPullback_relativeProjMapOfAffine (threefoldTargetAlgebra o m a b hV) i).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · exact (Category.comp_id _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact relativeProjIsoOfGradedIso_over (gradedSymmetricAlgebraPullbackIso i Q)
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

instance : IsClosedImmersion (threefoldTargetExceptionalι o m a b hV) :=
  MorphismProperty.of_isPullback (threefoldTargetExceptional_isPullback o m a b hV).flip
    (show IsClosedImmersion i from inferInstance)

/-- The ideal of the exceptional projective bundle is the extension of the
exceptional ideal of the base. -/
theorem threefoldTargetExceptional_ker :
    (threefoldTargetExceptionalι o m a b hV).ker = (threefoldExceptionalIdeal o).comap π := by
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback i
    (threefoldTargetExceptional_isPullback o m a b hV), Scheme.IdealSheafData.ker_subschemeι]

/-- The dual of the elementary-transform inclusion. -/
@[expose] def threefoldBundleDualInclusion : Q₀ ⟶ Q :=
  ObjectProperty.homMk ((pre (threefoldBundleInclusion o m a b hV).hom).app (𝟙_ (B).Modules))

set_option backward.isDefEq.respectTransparency false in
/-- The dual inclusion defining the target center is the one that induces the
elementary transform on the complement of the exceptional divisor. -/
theorem threefoldBundleDualInclusion_pullback_comp_trivialization :
    (QuasicoherentSheaf.pullback (threefoldTransformOpen o).ι).map
        (threefoldBundleDualInclusion o m a b hV) ≫
      (pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a b hV).hom =
      (pullbackThreefoldAmbientDualIsoFree o).hom :=
  pullbackThreefoldKernelDualIsoFree_comp_inclusion o (threefoldExceptionalTwist o m) a b hV

section ProjectiveComparison

local notation "D" => (threefoldTransformOpen o).toScheme
local notation "j" => (threefoldTransformOpen o).ι

set_option backward.isDefEq.respectTransparency false in
theorem threefoldBundleDualInclusion_isIso_pullback :
    IsIso ((QuasicoherentSheaf.pullback j).map (threefoldBundleDualInclusion o m a b hV)) := by
  let f := (QuasicoherentSheaf.pullback j).map (threefoldBundleDualInclusion o m a b hV)
  let e := pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a b hV
  have : IsIso (f ≫ e.hom) := by
    rw [threefoldBundleDualInclusion_pullback_comp_trivialization o m a b hV]
    infer_instance
  exact IsIso.of_isIso_comp_right f e.hom

/-- On the transform open, projectivizing the pulled-back dual inclusion takes
the target projective bundle to the ambient one. -/
@[expose] def threefoldProjectivizedDualInclusionOnOpen :
    ((gradedSymmetricAlgebra D).obj ((QuasicoherentSheaf.pullback j).obj Q)).obj.relativeProj ≅
      ((gradedSymmetricAlgebra D).obj ((QuasicoherentSheaf.pullback j).obj Q₀)).obj.relativeProj := by
  haveI := threefoldBundleDualInclusion_isIso_pullback o m a b hV
  exact relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra D).mapIso
    (asIso ((QuasicoherentSheaf.pullback j).map (threefoldBundleDualInclusion o m a b hV))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The projective comparison used in the open transform factors through
projectivization of the dual inclusion followed by the ambient trivialization. -/
theorem threefoldOpenProjectiveComparison_factor :
    relativeProjIsoOfGradedIso ((gradedSymmetricAlgebraPullbackIso j Q).symm ≪≫
      (gradedSymmetricAlgebra D).mapIso
        (pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a b hV)) =
    relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j Q).symm ≪≫
      threefoldProjectivizedDualInclusionOnOpen o m a b hV ≪≫
      relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra D).mapIso
        (pullbackThreefoldAmbientDualIsoFree o)) := by
  let f := (QuasicoherentSheaf.pullback j).map (threefoldBundleDualInclusion o m a b hV)
  have := threefoldBundleDualInclusion_isIso_pullback o m a b hV
  have e : pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a b hV =
      (asIso f).symm ≪≫ pullbackThreefoldAmbientDualIsoFree o := by
    apply Iso.ext
    apply (cancel_epi f).mp
    rw [threefoldBundleDualInclusion_pullback_comp_trivialization o m a b hV]
    change _ = (asIso f).hom ≫ (asIso f).inv ≫ _
    rw [Iso.hom_inv_id_assoc]
  rw [e, Functor.mapIso_trans, relativeProjIsoOfGradedIso_trans, relativeProjIsoOfGradedIso_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The actual map whose graph is closed in the manuscript factors through the
projectivized dual inclusion on the transform open. -/
theorem threefoldOpenTransformMap_factor :
    let bMap := threefoldBaseBlowupMap o ≫ p
    let A := threefoldTargetAlgebra o m a b hV
    let hr := isPullback_morphismRestrict A.obj.relativeProjToBase (threefoldTransformOpen o)
    let hs := isPullback_relativeProjOpenRestrictionMap A j
    threefoldOpenTransformMap o m a b hV =
      (hr.isoPullback ≪≫ hs.isoPullback.symm ≪≫
        relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j Q).symm ≪≫
        threefoldProjectivizedDualInclusionOnOpen o m a b hV ≪≫
        relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra D).mapIso
          (pullbackThreefoldAmbientDualIsoFree o)) ≪≫
        (freeRankTwoRelativeProjIsoThreefoldProduct (j ≫ bMap)).val).hom ≫
      projectiveSpaceProductMap bMap j 1 := by
  unfold threefoldOpenTransformMap threefoldOpenTransformIso
  dsimp only
  rw [threefoldOpenProjectiveComparison_factor o m a b hV]
  simp only [Iso.trans_hom, Category.assoc]

end ProjectiveComparison

/-- The dual kernel inclusion restricted to the exceptional curve. Its cokernel
is the quotient that parametrizes the lines annihilated by the restricted inclusion. -/
@[expose] def threefoldResidualDualInclusion : (QuasicoherentSheaf.pullback i).obj Q₀ ⟶ F :=
  (QuasicoherentSheaf.pullback i).map (threefoldBundleDualInclusion o m a b hV)

/-- The quotient of the actual restricted dual by the image of the ambient dual. -/
@[expose] def threefoldTargetCenterQuotient : QuasicoherentSheaf E :=
  ⟨cokernel (threefoldResidualDualInclusion o m a b hV).hom,
    Scheme.Modules.isQuasicoherent_cokernel _⟩

/-- The quotient morphism defining the target center. -/
@[expose] def threefoldTargetCenterQuotientMap : F ⟶ threefoldTargetCenterQuotient o m a b hV :=
  ObjectProperty.homMk (cokernel.π (threefoldResidualDualInclusion o m a b hV).hom)

instance : Epi (threefoldTargetCenterQuotientMap o m a b hV).hom :=
  inferInstanceAs (Epi (cokernel.π (threefoldResidualDualInclusion o m a b hV).hom))

theorem threefoldResidualDualInclusion_comp_quotientMap :
    (threefoldResidualDualInclusion o m a b hV).hom ≫
      (threefoldTargetCenterQuotientMap o m a b hV).hom = 0 :=
  cokernel.condition _

/-- The projectivization of the quotient of the restricted dual defines the
target-side center as a scheme over the exceptional curve. -/
abbrev threefoldTargetCenter : Scheme.{u} :=
  ((gradedSymmetricAlgebra E).obj (threefoldTargetCenterQuotient o m a b hV)).obj.relativeProj

abbrev threefoldTargetCenterProjection : threefoldTargetCenter o m a b hV ⟶ E :=
  ((gradedSymmetricAlgebra E).obj (threefoldTargetCenterQuotient o m a b hV)).obj.relativeProjToBase

/-- The closed embedding of the center in the exceptional projective bundle. -/
@[expose] def threefoldTargetCenterExceptionalι :
    threefoldTargetCenter o m a b hV ⟶ threefoldTargetExceptional o m a b hV :=
  (symmetricRelativeProjClosedImmersion (threefoldTargetCenterQuotientMap o m a b hV)).val

instance : IsClosedImmersion (threefoldTargetCenterExceptionalι o m a b hV) :=
  (symmetricRelativeProjClosedImmersion (threefoldTargetCenterQuotientMap o m a b hV)).property.1

@[reassoc]
theorem threefoldTargetCenterExceptionalι_over :
    threefoldTargetCenterExceptionalι o m a b hV ≫ threefoldTargetExceptionalProjection o m a b hV =
      threefoldTargetCenterProjection o m a b hV :=
  (symmetricRelativeProjClosedImmersion (threefoldTargetCenterQuotientMap o m a b hV)).property.2

/-- The target center as a closed subscheme of the original projective target. -/
@[expose] def threefoldTargetCenterι : threefoldTargetCenter o m a b hV ⟶ Y :=
  threefoldTargetCenterExceptionalι o m a b hV ≫ threefoldTargetExceptionalι o m a b hV

instance : IsClosedImmersion (threefoldTargetCenterι o m a b hV) := by
  unfold threefoldTargetCenterι
  infer_instance

@[reassoc]
theorem threefoldTargetCenterι_over :
    threefoldTargetCenterι o m a b hV ≫ π = threefoldTargetCenterProjection o m a b hV ≫ i := by
  rw [threefoldTargetCenterι, Category.assoc, (threefoldTargetExceptional_isPullback o m a b hV).w,
    threefoldTargetCenterExceptionalι_over_assoc]

/-- The ideal cutting out the target center scheme-theoretically. -/
@[expose] def threefoldTargetCenterIdeal : (Y).IdealSheafData :=
  (threefoldTargetCenterι o m a b hV).ker

theorem threefoldTargetCenterIdeal_support :
    ((threefoldTargetCenterIdeal o m a b hV).support : Set Y) =
      Set.range (threefoldTargetCenterι o m a b hV) :=
  let j := threefoldTargetCenterι o m a b hV
  j.support_ker.trans j.isClosedEmbedding.isClosed_range.closure_eq

theorem threefoldTargetExceptional_ker_le_centerIdeal :
    (threefoldTargetExceptionalι o m a b hV).ker ≤ threefoldTargetCenterIdeal o m a b hV :=
  Scheme.Hom.le_ker_comp _ _

theorem threefoldTargetCenterIdeal_comap_exceptional :
    (threefoldTargetCenterIdeal o m a b hV).comap (threefoldTargetExceptionalι o m a b hV) =
      (threefoldTargetCenterExceptionalι o m a b hV).ker :=
  Scheme.Hom.comap_ker_comp_of_isClosedImmersion _ _

section DualCoordinates

open FiniteLocallyFreeSheaf

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

private def pairDualCoordinates (e : M ≃ₗ[R] R × R) : Module.Dual R M ≃ₗ[R] R × R :=
  e.symm.dualMap.trans ((Module.dualProdDualEquivDual R R R).symm.trans
    ((LinearMap.ringLmapEquivSelf R R R).prodCongr (LinearMap.ringLmapEquivSelf R R R)))

private theorem pairDualCoordinates_apply (e : M ≃ₗ[R] R × R) (s : Module.Dual R M) :
    pairDualCoordinates e s = (s (e.symm (1, 0)), s (e.symm (0, 1))) := rfl

private def adaptedPairEquiv (t : R) : (R × R) ≃ₗ[R] (R × R) :=
  LinearEquiv.transvection (f := LinearMap.fst R R R) (v := (0, t)) rfl

private theorem adaptedPairEquiv_symm_first (t : R) :
    (adaptedPairEquiv t).symm (1, 0) = (1, -t) := by
  apply (adaptedPairEquiv t).injective
  rw [LinearEquiv.apply_symm_apply]
  change ((1, 0) : R × R) = (1, -t) + (1 : R) • ((0, t) : R × R)
  simp

private theorem adaptedPairEquiv_symm_second (t : R) :
    (adaptedPairEquiv t).symm (0, 1) = (0, 1) := by
  apply (adaptedPairEquiv t).injective
  rw [LinearEquiv.apply_symm_apply]
  change ((0, 1) : R × R) = (0, 1) + (0 : R) • ((0, t) : R × R)
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The two affine dual section modules identify the dual inclusion with the
linear map `(x,y) ↦ (x,t*y)`. -/
theorem ElementaryKernelChart.exists_dualCoordinateEquivs {X : Scheme.{u}} {U : X.Opens}
    {M N : X.Modules} {f : M ⟶ N} (c : ElementaryKernelChart f U) (hU : IsAffineOpen U)
    (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hK : Scheme.Modules.isFiniteLocallyFree X (kernel f)) :
    let M' : FiniteLocallyFreeSheaf X := ⟨M, hM⟩
    let K' : FiniteLocallyFreeSheaf X := ⟨kernel f, hK⟩
    let j : K' ⟶ M' := ObjectProperty.homMk (kernel.ι f)
    ∃ (eM : Γ((dual M').obj, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)))
      (eK : Γ((dual K').obj, U) ≃ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U))),
      ∀ s : Γ((dual M').obj, U),
        eK (((Scheme.Modules.sectionsFunctor U).map (dualFunctor.map j.op).hom).hom s) =
          ((eM s).1, c.t * (eM s).2) := by
  intro M' K' j
  let e := elementaryKernelSectionsEquiv f U c.t c.a c.regular c.domainEquiv c.quotientEquiv c.row
  refine ⟨(affineOpenDualSectionsIso hU M').toLinearEquiv.symm.trans
      (pairDualCoordinates (c.domainEquiv.trans (adaptedPairEquiv c.a))),
    (affineOpenDualSectionsIso hU K').toLinearEquiv.symm.trans (pairDualCoordinates e), ?_⟩
  intro s
  simp only [LinearEquiv.trans_apply, pairDualCoordinates_apply, LinearEquiv.symm_trans_apply,
    adaptedPairEquiv_symm_first, adaptedPairEquiv_symm_second]
  exact Prod.ext (c.dual_inclusion hU hM hK s).1 (c.dual_inclusion hU hM hK s).2

end DualCoordinates

private def quotientOfDiagonal {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (l : M →ₗ[R] N) (t : R) (eM : M ≃ₗ[R] R × R) (eN : N ≃ₗ[R] R × R)
    (h : ∀ s, eN (l s) = ((eM s).1, t * (eM s).2)) :
    (N ⧸ LinearMap.range l) ≃ₗ[R] R ⧸ Ideal.span {t} := by
  let I : Ideal R := Ideal.span {t}
  let q : N →ₗ[R] R ⧸ I := I.mkQ.comp ((LinearMap.snd R R R).comp eN.toLinearMap)
  have hq (n : N) : q n = Ideal.Quotient.mk I (eN n).2 := rfl
  have hsurj : Function.Surjective q := by
    intro r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨eN.symm (0, s), by rw [hq, LinearEquiv.apply_symm_apply]⟩
  have hk : LinearMap.ker q = LinearMap.range l := by
    ext n
    rw [LinearMap.mem_ker, hq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨eM.symm ((eN n).1, y), eN.injective ?_⟩
      rw [h, LinearEquiv.apply_symm_apply]
      exact Prod.ext rfl hy.symm
    · rintro ⟨v, rfl⟩
      rw [h]
      exact dvd_mul_right _ _
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (q.quotKerEquivOfSurjective hsurj)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On each Cartier chart the cokernel of the actual dual inclusion is the
coefficient ring modulo the exceptional equation. -/
theorem threefoldBundleDualInclusion_cokernelSections (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) :
    Nonempty (Γ(cokernel (threefoldBundleDualInclusion o m a b hV).hom, U.val) ≃ₗ[Γ(B, U.val)]
      Γ(B, U.val) ⧸ Ideal.span {c.t}) := by
  let d := (threefoldBundleDualInclusion o m a b hV).hom
  have : (Q₀).obj.IsQuasicoherent := (Q₀).property
  have : (Q).obj.IsQuasicoherent := (Q).property
  obtain ⟨eM, eN, he⟩ := c.exists_dualCoordinateEquivs U.property
    (threefoldAmbientBundle o).property hV
  exact ⟨(Scheme.Modules.sectionsCokernelEquiv d U.property).trans
    (quotientOfDiagonal ((Scheme.Modules.sectionsFunctor U.val).map d).hom c.t eM eN he)⟩

private def extendRestrictScalarsIsoOfSurjective {R T : Type u} [CommRing R] [CommRing T]
    (φ : R →+* T) (hφ : Function.Surjective φ) (M : ModuleCat.{u} T) :
    (ModuleCat.restrictScalars φ ⋙ ModuleCat.extendScalars φ).obj M ≅ M := by
  letI : (ModuleCat.restrictScalars.{u} φ).Full := ⟨fun {A C} f ↦ by
    let l : A →ₗ[T] C :=
      { toFun := f.hom
        map_add' := f.hom.map_add
        map_smul' r x := by
          obtain ⟨r, rfl⟩ := hφ r
          exact f.hom.map_smul r x }
    refine ⟨ModuleCat.ofHom l, ?_⟩
    ext x
    rfl⟩
  exact asIso ((ModuleCat.extendRestrictScalarsAdj φ).counit.app M)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On the pullback of a Cartier chart to the exceptional curve, the target
center quotient has a free rank-one module of sections. -/
theorem threefoldTargetCenterQuotient_sections (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    Nonempty (Γ((threefoldTargetCenterQuotient o m a b hV).obj, i ⁻¹ᵁ U.val) ≃ₗ[Γ(E, i ⁻¹ᵁ U.val)]
      Γ(E, i ⁻¹ᵁ U.val)) := by
  let U' := i ⁻¹ᵁ U.val
  let R := Γ(B, U.val)
  let T := Γ(E, U')
  let φ : R →+* T := ((i).app U.val).hom
  let : Algebra R T := φ.toAlgebra
  have hφ : Function.Surjective φ := (threefoldExceptionalIdeal o).subschemeι_app_surjective U
  have hker : RingHom.ker φ = Ideal.span {c.t} :=
    ((threefoldExceptionalIdeal o).ker_subschemeι_app U).trans hI
  let d := threefoldBundleDualInclusion o m a b hV
  let C := cokernel d.hom
  have : (Q₀).obj.IsQuasicoherent := (Q₀).property
  have : (Q).obj.IsQuasicoherent := (Q).property
  have : C.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel _
  let D := (Scheme.Modules.pullback i).map d.hom
  let eC : (Scheme.Modules.pullback i).obj C ≅ (threefoldTargetCenterQuotient o m a b hV).obj :=
    PreservesCokernel.iso (Scheme.Modules.pullback i) d.hom ≪≫
      cokernel.mapIso D (threefoldResidualDualInclusion o m a b hV).hom
        (eqToIso (QuasicoherentSheaf.pullback_obj_obj i Q₀).symm)
        (eqToIso (QuasicoherentSheaf.pullback_obj_obj i Q).symm) (by
          change _ = _ ≫ ((QuasicoherentSheaf.pullback i).map d).hom
          rw [QuasicoherentSheaf.pullback_map_hom, eqToIso.hom, eqToIso.hom,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  obtain ⟨e₀⟩ := threefoldBundleDualInclusion_cokernelSections o m a b hV U c
  let e₁ : Γ(C, U.val) ≃ₗ[R] T := e₀.trans (
    ((Ideal.quotientEquivAlgOfEq R hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R T) hφ)).toLinearEquiv)
  let e₂ := (ModuleCat.extendScalars φ).mapIso e₁.toModuleIso ≪≫
    extendRestrictScalarsIsoOfSurjective φ hφ (ModuleCat.of T T)
  exact ⟨((Scheme.Modules.sectionsFunctor U').mapIso eC.symm).toLinearEquiv.trans
    (((i).pullbackSectionsEquiv C U.property (U.property.preimage i)).symm.trans e₂.toLinearEquiv)⟩

variable (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
  (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
include hab in
/-- The quotient defining the target center is a line bundle on the exceptional curve. -/
theorem threefoldTargetCenterQuotient_isInvertible :
    SheafOfModules.isInvertible E (threefoldTargetCenterQuotient o m a b hV).obj := by
  classical
  let M : (E).Modules := (threefoldTargetCenterQuotient o m a b hV).obj
  have : M.IsQuasicoherent := (threefoldTargetCenterQuotient o m a b hV).property
  have hc (y : E) : ∃ U : (E).affineOpens, y ∈ U.val ∧ Nonempty (Γ(M, U.val) ≃ₗ[Γ(E, U.val)] Γ(E, U.val)) := by
    obtain ⟨U, hy, c, ht⟩ :=
      threefoldElementaryKernel_exists_CartierChart o (threefoldExceptionalTwist o m) a b hab (i y)
    exact ⟨⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩, hy,
      threefoldTargetCenterQuotient_sections o m a b hV U c ht⟩
  choose U hy e using hc
  let 𝒰 := (Scheme.AffineOpenCover.ofIsOpenCover (fun y ↦ (U y).val)
    (top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hy y⟩)
    (fun y ↦ (U y).property)).openCover
  apply (SheafOfModules.isInvertible_iff_forall_restrict 𝒰 M).mpr
  intro y
  let A := Γ(E, (U y).val)
  let j := (U y).property.fromSpec
  let C : (Spec A).Modules := M.restrict j
  have : IsOpenImmersion j := (U y).property.isOpenImmersion_fromSpec
  have : C.IsQuasicoherent := inferInstance
  let e' := (M.fromSpecSectionsEquiv (U y).property).symm.trans (e y).some
  have : Module.Invertible A ((moduleSpecΓFunctor (R := A)).obj C) :=
    Module.Invertible.congr e'.symm
  have hC := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent C
  exact (SheafOfModules.isInvertible (Spec A)).prop_of_iso (asIso C.fromTildeΓ)
    (isInvertible_tilde ((moduleSpecΓFunctor (R := A)).obj C))

include hab in
/-- The projection of the target center is an isomorphism to the exceptional curve. -/
theorem threefoldTargetCenterProjection_isIso :
    IsIso (threefoldTargetCenterProjection o m a b hV) := by
  let L : InvertibleSheaf E :=
    ⟨_, threefoldTargetCenterQuotient_isInvertible o m a b hV hab⟩
  have h : invertibleQuasicoherent L = threefoldTargetCenterQuotient o m a b hV :=
    ObjectProperty.FullSubcategory.ext rfl
  exact (congrArg (fun Q' : QuasicoherentSheaf E ↦
    IsIso (((gradedSymmetricAlgebra E).obj Q').obj.relativeProjToBase)) h).mp
      (isIso_relativeProjToBase_invertible L)

include hab in
/-- The target center is a section of the exceptional projective bundle. -/
def threefoldTargetCenterSection : E ⟶ threefoldTargetExceptional o m a b hV :=
  have := threefoldTargetCenterProjection_isIso o m a b hV hab
  inv (threefoldTargetCenterProjection o m a b hV) ≫ threefoldTargetCenterExceptionalι o m a b hV

@[reassoc]
theorem threefoldTargetCenterSection_over :
    threefoldTargetCenterSection o m a b hV hab ≫ threefoldTargetExceptionalProjection o m a b hV = 𝟙 E := by
  have := threefoldTargetCenterProjection_isIso o m a b hV hab
  rw [threefoldTargetCenterSection, Category.assoc, threefoldTargetCenterExceptionalι_over,
    IsIso.inv_hom_id]

include hab in
/-- The target-side center is Cartier inside the exceptional projective bundle. -/
theorem threefoldTargetCenterExceptional_isEffectiveCartier :
    (threefoldTargetCenterExceptionalι o m a b hV).ker.IsEffectiveCartier := by
  let r := threefoldTargetExceptionalProjection o m a b hV
  have hπ := threefoldTargetProjection_smoothOfRelativeDimension o m a b hV
    (threefoldElementaryKernel_rank_of_noCommonZero o (threefoldExceptionalTwist o m) a b hV hab)
  have : SmoothOfRelativeDimension 1 r :=
    MorphismProperty.of_isPullback (threefoldTargetExceptional_isPullback o m a b hV) hπ
  have hY := threefoldTargetProjection_isProper o m a b hV
  have : IsSeparated r := MorphismProperty.of_isPullback
    (threefoldTargetExceptional_isPullback o m a b hV) (show IsSeparated π from inferInstance)
  have h := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (threefoldTargetCenterSection o m a b hV hab) (threefoldTargetCenterSection_over o m a b hV hab)
  have := threefoldTargetCenterProjection_isIso o m a b hV hab
  rw [threefoldTargetCenterSection, Scheme.Hom.ker_comp_of_isIso] at h
  exact h.isEffectiveCartier

include hab in
/-- The exceptional projective bundle is an effective Cartier divisor in the target. -/
theorem threefoldTargetExceptional_isEffectiveCartier :
    (threefoldTargetExceptionalι o m a b hV).ker.IsEffectiveCartier := by
  have hπ := threefoldTargetProjection_smoothOfRelativeDimension o m a b hV
    (threefoldElementaryKernel_rank_of_noCommonZero o (threefoldExceptionalTwist o m) a b hV hab)
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  rw [threefoldTargetExceptional_ker]
  exact (threefoldExceptionalIdeal_isEffectiveCartier o).comap π

include hab in
/-- The target center is a smooth curve over the ground field. -/
theorem threefoldTargetCenter_smooth [SmoothOfRelativeDimension 2 p] :
    SmoothOfRelativeDimension 1 (threefoldTargetCenterι o m a b hV ≫ π ≫ threefoldBaseBlowupMap o ≫ p) := by
  have := threefoldTargetCenterProjection_isIso o m a b hV hab
  have := threefoldExceptional_smooth o
  rw [threefoldTargetCenterι_over_assoc]
  change SmoothOfRelativeDimension (0 + 1)
    (threefoldTargetCenterProjection o m a b hV ≫ threefoldExceptionalToField o)
  infer_instance

include hab in
/-- Along the target center, the actual center ideal admits two affine equations
forming a weakly regular pair, with the first cutting out the exceptional bundle. -/
theorem threefoldTargetCenterIdeal_affine_regularPair (y : threefoldTargetCenter o m a b hV) :
    ∃ U : (Y).affineOpens, threefoldTargetCenterι o m a b hV y ∈ U.val ∧
      ∃ t z : Γ(Y, U), (threefoldTargetExceptionalι o m a b hV).ker.ideal U = Ideal.span {t} ∧
        (threefoldTargetCenterIdeal o m a b hV).ideal U = Ideal.span {t, z} ∧
        RingTheory.Sequence.IsWeaklyRegular Γ(Y, U) [t, z] := by
  have hj : ((threefoldTargetCenterIdeal o m a b hV).comap
      (threefoldTargetExceptionalι o m a b hV)).IsEffectiveCartier := by
    rw [threefoldTargetCenterIdeal_comap_exceptional]
    exact threefoldTargetCenterExceptional_isEffectiveCartier o m a b hV hab
  exact exists_affine_regularPair_of_nestedCartier
    (threefoldTargetExceptionalι o m a b hV) (threefoldTargetCenterIdeal o m a b hV)
    (threefoldTargetExceptional_isEffectiveCartier o m a b hV hab)
    (threefoldTargetExceptional_ker_le_centerIdeal o m a b hV) hj
    (threefoldTargetCenterExceptionalι o m a b hV y)

end DKInequality
