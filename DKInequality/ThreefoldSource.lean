module

public import DKInequality.ThreefoldResolution
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-! Higher direct images of the structure sheaf of the threefold source
`S × ℙ¹` under its projection to `S`. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section

noncomputable section

namespace DKInequality

universe u

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} (s : S ⟶ Spec (.of k))

local notation "pLine" => TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)

/-- The source projection in (three-point-support). -/
abbrev threefoldSourceProjection : threefoldProduct s ⟶ S :=
  pullback.fst s pLine

/-- Every field-valued base change of the projective line is integral. -/
theorem projectiveLine_geometricallyIntegral (R : Type u) [CommRing R] :
    GeometricallyIntegral (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)) := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_commRing]
  intro K _ _ Y f g h
  have hK := projectiveLine.isPullback_baseChangeProjection R K
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hK
  let e := h.isoIsPullback _ _ hK
  have : Nonempty Y := ⟨e.inv (Nonempty.some (inferInstance : Nonempty (projectiveLine K)))⟩
  exact isIntegral_of_isOpenImmersion e.hom

/-- The source product is integral over an integral locally noetherian surface. -/
theorem threefoldSource_integral [IsIntegral S] [IsLocallyNoetherian S] :
    IsIntegral (threefoldProduct s) := by
  have := projectiveLine_geometricallyIntegral k
  change IsIntegral (pullback s pLine)
  infer_instance

private theorem projectiveLine_unit_cohomology_succ (R : Type u) [CommRing R] (q : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit (projectiveLine R).ringCatSheaf) (q + 1)) := by
  let e := (cohomologyFunctor (projectiveLine R) (q + 1)).mapIso
    (Proj.unitIsoTwistingSheafZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)))
  have : Subsingleton ↑((cohomologyFunctor (projectiveLine R) (q + 1)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 0)) :=
    (Pi.basisFun R (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := 0) (by simp) (Nat.succ_pos q)
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- Each positive higher direct image of the structure sheaf under the source
projection vanishes. The proof checks on affine opens of the base, where the source
is the projective line over the corresponding section ring. -/
theorem threefoldSource_isZero_higherDirectImage_succ (q : ℕ) :
    IsZero (((threefoldSourceProjection s).higherDirectImage (q + 1)).obj
      (SheafOfModules.unit (threefoldProduct s).ringCatSheaf)) := by
  let π := threefoldSourceProjection s
  let M := SheafOfModules.unit (threefoldProduct s).ringCatSheaf
  refine π.isZero_higherDirectImage_succ_of_isBasis M q S.isBasis_affineOpens ?_
  intro U h
  have hU : IsAffineOpen U := h
  let R := Γ(S, U)
  let φ := Spec.preimage (hU.fromSpec ≫ s)
  let : Algebra k R := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap k R)) = hU.fromSpec ≫ s :=
    Spec.map_preimage _
  let fR := TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  let pR := projectiveLine.baseChangeProjection k R
  have hR : IsPullback pR fR pLine (hU.fromSpec ≫ s) := by
    rw [← hφ]
    exact projectiveLine.isPullback_baseChangeProjection k R
  let j : projectiveLine R ⟶ threefoldProduct s :=
    pullback.lift (fR ≫ hU.fromSpec) pR (by rw [Category.assoc]; exact hR.w.symm)
  have hj : IsPullback fR j hU.fromSpec π := by
    have hp : IsPullback (j ≫ pullback.snd s pLine) fR pLine (hU.fromSpec ≫ s) := by
      simpa only [j, pullback.lift_snd] using hR
    exact (hp.of_right (by simp [j]) (IsPullback.of_hasPullback s pLine).flip).flip
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj ‹IsOpenImmersion hU.fromSpec›
  have hjrange : j.opensRange = π ⁻¹ᵁ U := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.coe_opensRange, ← hj.isoPullback_hom_snd, ← Scheme.Hom.coe_opensRange,
      Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackSnd, hU.opensRange_fromSpec]
  rw [← hjrange]
  let e := Scheme.Modules.cohomologyOnOpensRangeIso j M (q + 1) ≪≫
    (cohomologyFunctor (projectiveLine R) (q + 1)).mapIso
      (Scheme.Modules.restrictUnitIso j)
  have : Subsingleton ↑((cohomologyFunctor (projectiveLine R) (q + 1)).obj
      (SheafOfModules.unit (projectiveLine R).ringCatSheaf)) :=
    projectiveLine_unit_cohomology_succ R q
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- The source projection induces an isomorphism on regular functions on every open
of the base. This uses the point at infinity on the proper integral projective line. -/
theorem threefoldSource_isIso_app (U : S.Opens) :
    IsIso ((threefoldSourceProjection s).app U) := by
  have h : projectiveLine.infinitySection k ≫ pLine = 𝟙 (Spec (.of k)) :=
    projectiveLine.infinitySection_over k
  exact isIso_app_pullback_fst_of_section pLine h s U

/-- Underived pushforward of the structure sheaf of the threefold source is the
structure sheaf of its surface base. The isomorphism is the pullback of functions. -/
def threefoldSourceUnitPushforwardIso :
    SheafOfModules.unit S.ringCatSheaf ≅
      (Scheme.Modules.pushforward (threefoldSourceProjection s)).obj
        (SheafOfModules.unit (threefoldProduct s).ringCatSheaf) := by
  let π := threefoldSourceProjection s
  let f : (SheafOfModules.unit S.ringCatSheaf : S.Modules) ⟶
      (Scheme.Modules.pushforward π).obj (SheafOfModules.unit (threefoldProduct s).ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom
  have : IsIso f := by
    apply (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := f)).mpr
    intro U
    have := threefoldSource_isIso_app s U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (π.app U))
  exact asIso f

/-- The zeroth higher direct image agrees with the structure sheaf of the surface. -/
def threefoldSourceHigherDirectImageZeroIso :
    (((threefoldSourceProjection s).higherDirectImage 0).obj
      (SheafOfModules.unit (threefoldProduct s).ringCatSheaf)) ≅
      SheafOfModules.unit S.ringCatSheaf :=
  ((threefoldSourceProjection s).higherDirectImageZeroIso.app
    (SheafOfModules.unit (threefoldProduct s).ringCatSheaf)) ≪≫
      (threefoldSourceUnitPushforwardIso s).symm

end DKInequality
