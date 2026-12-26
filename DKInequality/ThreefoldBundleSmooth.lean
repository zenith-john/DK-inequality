module

public import DKInequality.ThreefoldTarget
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-! Smoothness of the relative projective spectrum of a rank-two symmetric algebra. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry DirectSum

public section

noncomputable section

namespace DKInequality

universe u

variable {X : Scheme.{u}} (F : QuasicoherentSheaf X)

set_option quotPrecheck false

local notation "A" => ((gradedSymmetricAlgebra X).obj F).obj
local notation "R[" U "]" => Γ(X, U)
local notation "M[" U "]" => ((Scheme.Modules.sectionsFunctor U).obj F.obj)
local notation "G[" U "]" => CommMon.gradedSectionsGrading A U
local notation "S[" U "]" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R[U] M[U]

variable {U : X.Opens} (hU : IsAffineOpen U)

/-- The graded symmetric-algebra comparison on affine sections. -/
@[expose] def symmetricSectionsGradedHom : S[U] →+*ᵍ G[U] where
  toRingHom := (gradedSymmetricAlgebraSectionsEquiv F hU).toRingHom
  map_mem {i} p hp := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU i p).mpr hp

/-- The inverse graded symmetric-algebra comparison on affine sections. -/
@[expose] def symmetricSectionsGradedInv : G[U] →+*ᵍ S[U] where
  toRingHom := (gradedSymmetricAlgebraSectionsEquiv F hU).symm.toRingHom
  map_mem {i} p hp := by
    apply (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU i _).mp
    change (gradedSymmetricAlgebraSectionsEquiv F hU)
      ((gradedSymmetricAlgebraSectionsEquiv F hU).symm p) ∈ G[U] i
    rwa [AlgEquiv.apply_symm_apply]

/-- Over an affine open the relative symmetric Proj chart agrees with the projective
spectrum of the symmetric algebra of the module of sections. -/
@[expose] def symmetricSectionsProjIso : Proj G[U] ≅ Proj S[U] :=
  Proj.mapIso (symmetricSectionsGradedHom F hU) (symmetricSectionsGradedInv F hU)
    (gradedSymmetricAlgebraSectionsEquiv F hU).apply_symm_apply
    (gradedSymmetricAlgebraSectionsEquiv F hU).symm_apply_apply

theorem symmetricSectionsProjIso_over :
    (symmetricSectionsProjIso F hU).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec R[U] M[U] = Proj.toSpecCoeff G[U] := by
  have hh : ∃ hf, (symmetricSectionsProjIso F hU).hom =
      Proj.map (symmetricSectionsGradedHom F hU) hf :=
    ⟨_, Proj.mapIso_hom (symmetricSectionsGradedHom F hU) (symmetricSectionsGradedInv F hU)
      (gradedSymmetricAlgebraSectionsEquiv F hU).apply_symm_apply
      (gradedSymmetricAlgebraSectionsEquiv F hU).symm_apply_apply⟩
  obtain ⟨hf, hh⟩ := hh
  rw [hh, TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  exact (gradedSymmetricAlgebraSectionsEquiv F hU).commutes r

set_option backward.isDefEq.respectTransparency false in
theorem symmetricSectionsProjIso_hom_map {G : QuasicoherentSheaf X} (q : F ⟶ G)
    (h₁ : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map
      (CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra X).map q).hom U))
    (h₂ : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map
      (_root_.SymmetricAlgebra.gradedMap (X.presheaf.obj (.op U))
        ((Scheme.Modules.sectionsFunctor U).map q.hom).hom)) :
    Proj.map (CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra X).map q).hom U) h₁ ≫
      (symmetricSectionsProjIso F hU).hom =
    (symmetricSectionsProjIso G hU).hom ≫
      Proj.map (_root_.SymmetricAlgebra.gradedMap (X.presheaf.obj (.op U))
        ((Scheme.Modules.sectionsFunctor U).map q.hom).hom) h₂ := by
  rw [symmetricSectionsProjIso, symmetricSectionsProjIso, Proj.mapIso_hom, Proj.mapIso_hom,
    ← Proj.map_comp, ← Proj.map_comp]
  apply Proj.map_congr
  apply DFunLike.ext
  intro r
  simp only [GradedRingHom.comp_apply, CommMon.gradedSectionsGradedHom_apply,
    _root_.SymmetricAlgebra.gradedMap_apply]
  exact gradedSymmetricAlgebraSectionsEquiv_naturality F q hU r

include hU in
/-- When the module of sections over an affine open is free of rank two, its chart
of relative Proj is smooth of relative dimension one. -/
theorem symmetricSectionsProj_smoothOfRelativeDimension
    (e : (Fin 2 → R[U]) ≃ₗ[R[U]] M[U]) :
    SmoothOfRelativeDimension 1 (Proj.toSpecCoeff G[U]) := by
  let e' := Proj.symmetricAlgebraMapIso R[U] e
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hp : SmoothOfRelativeDimension 1
      (TauCeti.SymmetricAlgebra.projToSpec R[U] (Fin 2 → R[U])) := by
    rw [← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    exact projectiveLine.smoothOfRelativeDimension R[U]
  have hh := Proj.symmetricAlgebraMapIso_hom_projToSpec R[U] e
  have h : SmoothOfRelativeDimension 1
      (TauCeti.SymmetricAlgebra.projToSpec R[U] M[U]) := by
    rw [← hh]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) e'.hom _).2 hp
  rw [← symmetricSectionsProjIso_over F hU]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1)
    (symmetricSectionsProjIso F hU).hom _).2 h

private theorem finiteLocallyFree_affineTrivialization (E : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V), x ∈ V ∧
      ∃ I : Type u, Finite I ∧ Nat.card I = E.rank x ∧
        Nonempty ((Scheme.Modules.pullback hV.fromSpec).obj E.obj ≅ SheafOfModules.free I) := by
  obtain ⟨U, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  let j := IsOpenImmersion.lift U.ι hV.fromSpec (by rwa [hV.range_fromSpec, Scheme.Opens.range_ι])
  have hj : j ≫ U.ι = hV.fromSpec := IsOpenImmersion.lift_fac _ _ _
  let eU := E.obj.restrictIsoFreeOfOverIsoFree U (asIso σ.π).symm
  refine ⟨V, hV, hxV, σ.I, hI, (E.rank_apply_eq_natCard hx σ).symm, ⟨?_⟩⟩
  exact ((Scheme.Modules.pullbackCongr hj).app E.obj).symm ≪≫
    ((Scheme.Modules.pullbackComp j U.ι).app E.obj).symm ≪≫
      (Scheme.Modules.pullback j).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E.obj).symm ≪≫ eU) ≪≫
      SheafOfModules.pullbackObjFreeIso j.toRingCatSheafHom σ.I

/-- Dualization preserves the pointwise rank of a finite locally free sheaf. -/
theorem finiteLocallyFree_rank_dual (E : FiniteLocallyFreeSheaf X) (x : X) :
    (FiniteLocallyFreeSheaf.dual E).rank x = E.rank x := by
  obtain ⟨U, hU, hx, I, hI, hr, ⟨e⟩⟩ := finiteLocallyFree_affineTrivialization E x
  let Y := Spec Γ(X, U)
  let f : Y ⟶ X := hU.fromSpec
  have hx' : x ∈ Set.range f := hU.range_fromSpec.symm ▸ hx
  obtain ⟨y, hy⟩ := hx'
  let e' : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ FiniteLocallyFreeSheaf.free Y I :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≪≫ e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj Y I).symm)
  let d : (FiniteLocallyFreeSheaf.pullback f).obj (FiniteLocallyFreeSheaf.dual E) ≅
      FiniteLocallyFreeSheaf.free Y I :=
    FiniteLocallyFreeSheaf.pullbackDualIso f E ≪≫
      FiniteLocallyFreeSheaf.dualFunctor.mapIso e'.op.symm ≪≫
      (FiniteLocallyFreeSheaf.freeIsoDual Y I).symm
  have hd := congrArg (fun r : LocallyConstant Y ℕ => r y)
    (FiniteLocallyFreeSheaf.rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso d))
  calc
    (FiniteLocallyFreeSheaf.dual E).rank x =
      ((FiniteLocallyFreeSheaf.pullback f).obj (FiniteLocallyFreeSheaf.dual E)).rank y :=
        hy ▸ (FiniteLocallyFreeSheaf.rank_pullback_apply f (FiniteLocallyFreeSheaf.dual E) y).symm
    _ = (FiniteLocallyFreeSheaf.free Y I).rank y := hd
    _ = Nat.card I := FiniteLocallyFreeSheaf.rank_free_apply I y
    _ = E.rank x := hr

private theorem rankTwo_exists_affineSectionsEquiv (E : FiniteLocallyFreeSheaf.FixedRank X 2)
    (x : X) :
    ∃ (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧
      Nonempty ((Fin 2 → R[U]) ≃ₗ[R[U]] Γ(E.obj.obj, U)) := by
  obtain ⟨U, hU, hx, I, hI, hr, ⟨e⟩⟩ := finiteLocallyFree_affineTrivialization E.obj x
  have : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = 2 := (Nat.card_eq_fintype_card (α := I)).symm.trans
    (hr.trans (FiniteLocallyFreeSheaf.FixedRank.rank_apply E x))
  let e₀ := E.obj.obj.fromSpecSectionsEquiv hU
  let e₁ := (moduleSpecΓFunctor.mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E.obj.obj ≪≫ e)).toLinearEquiv
  let e₂ := (moduleSpecΓFunctorFreeIso (R := R[U]) I).toLinearEquiv
  let e₃ := Finsupp.linearEquivFunOnFinite (R := R[U]) (α := I) (M := R[U])
  let e₄ : (I → R[U]) ≃ₗ[R[U]] Fin 2 → R[U] :=
    LinearEquiv.piCongrLeft' R[U] (fun _ => R[U]) (Fintype.equivFinOfCardEq hcard)
  exact ⟨U, hU, hx, ⟨(e₀.trans (e₁.trans (e₂.trans (e₃.trans e₄)))).symm⟩⟩

/-- The relative Proj of the symmetric algebra of a rank-two bundle is smooth
of relative dimension one. -/
theorem symmetricProj_rankTwo_smoothOfRelativeDimension (E : FiniteLocallyFreeSheaf.FixedRank X 2) :
    SmoothOfRelativeDimension 1
      ((gradedSymmetricAlgebra X).obj ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj)).obj.relativeProjToBase := by
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj
  let B := ((gradedSymmetricAlgebra X).obj F).obj
  let P : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 1
  have : IsZariskiLocalAtTarget P :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension 1)
  have : MorphismProperty.RespectsIso P := MorphismProperty.IsStableUnderBaseChange.respectsIso
  choose U hU hx he using rankTwo_exists_affineSectionsEquiv E
  change P B.relativeProjToBase
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := P) U
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  intro x
  have h := B.isPullback_relativeProjCover ⟨U x, hU x⟩
  have h' := isPullback_morphismRestrict B.relativeProjToBase (U x)
  rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
    h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso]
  exact symmetricSectionsProj_smoothOfRelativeDimension F (hU x) (he x).some

/-- The projective bundle of a rank-two bundle over an integral scheme is integral. -/
theorem symmetricProj_rankTwo_integral [IsIntegral X] (E : FiniteLocallyFreeSheaf.FixedRank X 2) :
    IsIntegral ((gradedSymmetricAlgebra X).obj
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj)).obj.relativeProj := by
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.obj
  let B := ((gradedSymmetricAlgebra X).obj F).obj
  have : SmoothOfRelativeDimension 1 B.relativeProjToBase :=
    symmetricProj_rankTwo_smoothOfRelativeDimension E
  have := SmoothOfRelativeDimension.smooth 1 B.relativeProjToBase
  have := B.relativeProjToBase.isReduced_of_smooth
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := rankTwo_exists_affineSectionsEquiv E x
  let V : X.AffineZariskiSite := ⟨U, hU⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let R := X.presheaf.obj (Opposite.op U)
  let e' : (Fin 2 → R) ≃ₗ[R] ((Scheme.Modules.sectionsFunctor U).obj F.obj) := e
  let iso : Proj (CommMon.gradedSectionsGrading B U) ≅ projectiveLine R :=
    symmetricSectionsProjIso F hU ≪≫ Proj.symmetricAlgebraMapIso R e'
  have : IsIntegral (B.relativeProjCover.X V) := by
    change IsIntegral (Proj (CommMon.gradedSectionsGrading B U))
    have : IsIntegral (projectiveLine R) := inferInstance
    have : Nonempty (Proj (CommMon.gradedSectionsGrading B U)) :=
      ⟨iso.inv (Nonempty.some (inferInstance : Nonempty (projectiveLine R)))⟩
    exact isIntegral_of_isOpenImmersion iso.hom
  have hDense : Dense (Set.range (B.relativeProjCover.f V)) := by
    rw [← Scheme.Hom.coe_opensRange, ← B.relativeProjToBase_preimage]
    exact (U.isOpen.dense ⟨x, hx⟩).preimage B.relativeProjToBase.isOpenMap
  have hIrred : IrreducibleSpace B.relativeProj := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hDense.closure_eq, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _
      (B.relativeProjCover.f V).continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s)

/-- For the actual elementary-transform kernel of rank two, the projection of
the constructed target to the point blowup is smooth of relative dimension one. -/
theorem threefoldTargetProjection_smoothOfRelativeDimension (m : ℕ)
    (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂))
    (hrank : ∀ x,
      FiniteLocallyFreeSheaf.rank
        ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂, hV⟩ x = 2) :
    SmoothOfRelativeDimension 1 (threefoldTargetProjection o m σ₁ σ₂ hV) := by
  let V : FiniteLocallyFreeSheaf (threefoldBlownUpBase o) :=
    ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂, hV⟩
  let E : FiniteLocallyFreeSheaf.FixedRank (threefoldBlownUpBase o) 2 :=
    ⟨FiniteLocallyFreeSheaf.dual V,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x =>
        (finiteLocallyFree_rank_dual V x).trans (hrank x)⟩
  exact symmetricProj_rankTwo_smoothOfRelativeDimension E

/-- The actual target is integral when the point blowup is integral and
the elementary-transform kernel is locally free of rank two. -/
theorem threefoldTarget_integral [IsIntegral (threefoldBlownUpBase o)] (m : ℕ)
    (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂))
    (hrank : ∀ x,
      FiniteLocallyFreeSheaf.rank
        ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂, hV⟩ x = 2) :
    IsIntegral (threefoldTarget o m σ₁ σ₂ hV) := by
  let V : FiniteLocallyFreeSheaf (threefoldBlownUpBase o) :=
    ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂, hV⟩
  let E : FiniteLocallyFreeSheaf.FixedRank (threefoldBlownUpBase o) 2 :=
    ⟨FiniteLocallyFreeSheaf.dual V,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x =>
        (finiteLocallyFree_rank_dual V x).trans (hrank x)⟩
  exact symmetricProj_rankTwo_integral E

/-- Once the point blowup is a smooth surface, its rank-two projective bundle
is a smooth threefold over the ground field. -/
theorem threefoldTarget_smoothOfRelativeDimension
    [SmoothOfRelativeDimension 2 (threefoldBaseBlowupMap o ≫ s)] (m : ℕ)
    (σ₁ σ₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂))
    (hrank : ∀ x,
      FiniteLocallyFreeSheaf.rank
        ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) σ₁ σ₂, hV⟩ x = 2) :
    SmoothOfRelativeDimension 3
      (threefoldTargetProjection o m σ₁ σ₂ hV ≫ threefoldBaseBlowupMap o ≫ s) := by
  have : SmoothOfRelativeDimension 1 (threefoldTargetProjection o m σ₁ σ₂ hV) :=
    threefoldTargetProjection_smoothOfRelativeDimension o m σ₁ σ₂ hV hrank
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 2)
    (threefoldTargetProjection o m σ₁ σ₂ hV ≫ threefoldBaseBlowupMap o ≫ s))

end DKInequality
