module

public import DKInequality.HigherDimensional
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction

/-! Structure sheaf cohomology for projection from a product with projective space. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

universe u

section BaseChange

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] (m : ℕ)

/-- Projective space over a ring in the symmetric algebra convention. -/
abbrev projectiveSpaceOverRing (A : Type u) [CommRing A] (n : ℕ) :=
  Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin (n + 1) → A))

/-- Extension of the coefficient ring takes homogeneous coordinates to
the corresponding homogeneous coordinates. -/
def projectiveSpaceScalarProjection :
    projectiveSpaceOverRing T m ⟶ projectiveSpaceOverRing R m :=
  (Proj.symmetricAlgebraMapIso T (TensorProduct.piScalarRight R T T (Fin (m + 1)))).hom ≫
    (Proj.symmetricAlgebraScalarTensorIso R T (Fin (m + 1) → R)).hom ≫
      Proj.baseChangeProjection
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)) T

theorem projectiveSpaceScalarProjection_cartesian :
    IsPullback (projectiveSpaceScalarProjection R T m)
      (TauCeti.SymmetricAlgebra.projToSpec T (Fin (m + 1) → T))
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin (m + 1) → R))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) := by
  refine (Proj.isPullback_symmetricAlgebra_baseChange R T (Fin (m + 1) → R)).of_iso
    (Proj.symmetricAlgebraMapIso T (TensorProduct.piScalarRight R T T (Fin (m + 1)))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, projectiveSpaceScalarProjection,
      Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]

/-- The unit sheaf on projective space over any coefficient ring has
vanishing positive cohomology, including in projective dimension zero. -/
theorem projectiveSpaceOverRing_unit_cohomology_succ (q : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit (projectiveSpaceOverRing R m).ringCatSheaf)
      (q + 1)) := by
  let X := projectiveSpaceOverRing R m
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)
  let e := (cohomologyFunctor X (q + 1)).mapIso (Proj.unitIsoTwistingSheafZero A)
  have : Subsingleton ↑((cohomologyFunctor X (q + 1)).obj (Proj.twistingSheaf A 0)) :=
    (Pi.basisFun R (Fin (m + 1))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := 0) (by simp; omega) (Nat.succ_pos q)
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

end BaseChange

variable {k : Type u} [Field k] {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (m : ℕ)

/-- The inverse image of an affine open is a projective space over the
section ring of that open, with its actual projection to the base. -/
theorem projectiveSpaceProduct_affine_chart {U : S.Opens} (hU : IsAffineOpen U) :
    ∃ j : projectiveSpaceOverRing Γ(S, U) m ⟶ projectiveSpaceProduct s m,
      IsOpenImmersion j ∧ Set.range j = (pullback.fst s (projectiveSpaceMap k m)) ⁻¹' (U : Set S) ∧
        IsPullback (TauCeti.SymmetricAlgebra.projToSpec Γ(S, U) (Fin (m + 1) → Γ(S, U)))
          j hU.fromSpec (pullback.fst s (projectiveSpaceMap k m)) := by
  let π := pullback.fst s (projectiveSpaceMap k m)
  let R := Γ(S, U)
  let φ := Spec.preimage (hU.fromSpec ≫ s)
  let _ : Algebra k R := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap k R)) = hU.fromSpec ≫ s :=
    Spec.map_preimage _
  let fR := TauCeti.SymmetricAlgebra.projToSpec R (Fin (m + 1) → R)
  let pR := projectiveSpaceScalarProjection k R m
  have hR : IsPullback pR fR (projectiveSpaceMap k m) (hU.fromSpec ≫ s) := by
    rw [← hφ]
    exact projectiveSpaceScalarProjection_cartesian k R m
  let j : projectiveSpaceOverRing R m ⟶ projectiveSpaceProduct s m :=
    pullback.lift (fR ≫ hU.fromSpec) pR (by rw [Category.assoc]; exact hR.w.symm)
  have hj : IsPullback fR j hU.fromSpec π := by
    have hp : IsPullback (j ≫ pullback.snd s (projectiveSpaceMap k m)) fR
        (projectiveSpaceMap k m) (hU.fromSpec ≫ s) := by
      simpa only [j, pullback.lift_snd] using hR
    exact (hp.of_right (by simp [j]) (IsPullback.of_hasPullback s (projectiveSpaceMap k m)).flip).flip
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj ‹IsOpenImmersion hU.fromSpec›
  refine ⟨j, inferInstance, ?_, hj⟩
  rw [← hj.isoPullback_hom_snd, ← Scheme.Hom.coe_opensRange,
    Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackSnd,
    hU.opensRange_fromSpec]
  rfl

theorem projectiveSpaceProduct_unit_cohomologyOn_succ {U : S.Opens}
    (hU : IsAffineOpen U) (q : ℕ) :
    Subsingleton (cohomologyOn (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf)
      (q + 1) (pullback.fst s (projectiveSpaceMap k m) ⁻¹ᵁ U)) := by
  obtain ⟨j, hj, hr, _⟩ := projectiveSpaceProduct_affine_chart s m hU
  have h : j.opensRange = pullback.fst s (projectiveSpaceMap k m) ⁻¹ᵁ U :=
    SetLike.coe_injective hr
  rw [← h]
  let M := SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf
  let X := projectiveSpaceOverRing Γ(S, U) m
  let e := Scheme.Modules.cohomologyOnOpensRangeIso j M (q + 1) ≪≫
    (cohomologyFunctor X (q + 1)).mapIso (Scheme.Modules.restrictUnitIso j)
  have : Subsingleton ↑((cohomologyFunctor X (q + 1)).obj (SheafOfModules.unit X.ringCatSheaf)) :=
    projectiveSpaceOverRing_unit_cohomology_succ Γ(S, U) m q
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- Positive cohomology vanishes for every affine base scheme. -/
theorem projectiveSpaceProduct_unit_cohomology_succ [IsAffine S] (q : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf)
      (q + 1)) := by
  let M := SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf
  have h := projectiveSpaceProduct_unit_cohomologyOn_succ s m (isAffineOpen_top S) q
  rw [Scheme.Hom.preimage_top] at h
  exact (cohomologyOnTopIso M (q + 1)).symm.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- The computation on affine opens gives vanishing of higher direct images
without any noetherian or separatedness assumption on the base. -/
theorem projectiveSpaceProduct_isZero_higherDirectImage_succ (q : ℕ) :
    IsZero (((pullback.fst s (projectiveSpaceMap k m)).higherDirectImage (q + 1)).obj
      (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf)) :=
  (pullback.fst s (projectiveSpaceMap k m)).isZero_higherDirectImage_succ_of_isBasis
    _ q S.isBasis_affineOpens fun _ h ↦ projectiveSpaceProduct_unit_cohomologyOn_succ s m h q

/-- Regular functions on an open of the base and on its entire inverse image
are identified by pullback. -/
theorem projectiveSpaceProduct_isIso_app (U : S.Opens) :
    IsIso ((pullback.fst s (projectiveSpaceMap k m)).app U) := by
  have := projectiveSpaceMap_geometricallyIntegral k m
  have : IsIso (projectiveSpaceMap k m).appTop :=
    (projectiveSpaceMap k m).isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  exact isIso_app_pullback_fst_of_isIso_appTop (projectiveSpaceMap k m) s U

/-- The structure morphism of the projection induces the identification of
the unit with the pushforward of the unit. -/
def projectiveSpaceProductUnitPushforwardIso :
    SheafOfModules.unit S.ringCatSheaf ≅
      (Scheme.Modules.pushforward (pullback.fst s (projectiveSpaceMap k m))).obj
        (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf) := by
  let π := pullback.fst s (projectiveSpaceMap k m)
  let f : (SheafOfModules.unit S.ringCatSheaf : S.Modules) ⟶
      (Scheme.Modules.pushforward π).obj
        (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom
  have : IsIso f := by
    apply (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := f)).mpr
    intro U
    have := projectiveSpaceProduct_isIso_app s m U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (π.app U))
  exact asIso f

theorem projectiveSpaceProductUnitPushforwardIso_hom :
    (projectiveSpaceProductUnitPushforwardIso s m).hom =
      SheafOfModules.unitToPushforwardObjUnit
        (pullback.fst s (projectiveSpaceMap k m)).toRingCatSheafHom := rfl

def projectiveSpaceProductHigherDirectImageZeroIso :
    (((pullback.fst s (projectiveSpaceMap k m)).higherDirectImage 0).obj
      (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf)) ≅
      SheafOfModules.unit S.ringCatSheaf :=
  ((pullback.fst s (projectiveSpaceMap k m)).higherDirectImageZeroIso.app
    (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf)) ≪≫
      (projectiveSpaceProductUnitPushforwardIso s m).symm

open scoped MonoidalCategory in
/-- For every vector bundle on the base the projection formula identifies
its pullback followed by pushforward with the original vector bundle. -/
def projectiveSpaceProductBundlePushforwardIso (E : FiniteLocallyFreeSheaf S) :
    E.obj ≅ (Scheme.Modules.pushforward (pullback.fst s (projectiveSpaceMap k m))).obj
      ((Scheme.Modules.pullback (pullback.fst s (projectiveSpaceMap k m))).obj E.obj) := by
  let π := pullback.fst s (projectiveSpaceMap k m)
  have e : 𝟙_ S.Modules ≅ (Scheme.Modules.pushforward π).obj
      (𝟙_ (projectiveSpaceProduct s m).Modules) := by
    exact eqToIso (TauCeti.SheafOfModules.tensorUnit_eq S.sheaf) ≪≫
      projectiveSpaceProductUnitPushforwardIso s m ≪≫
      (Scheme.Modules.pushforward π).mapIso
        (eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (projectiveSpaceProduct s m).sheaf).symm)
  exact (ρ_ E.obj).symm ≪≫ (MonoidalCategory.tensorLeft E.obj).mapIso e ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso π E ≪≫
      (Scheme.Modules.pushforward π).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E))

end DKInequality
