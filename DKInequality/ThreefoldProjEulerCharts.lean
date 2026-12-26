module

public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.ProjectiveSpaceCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-! Cohomology of the structure sheaf of a rank-two projective bundle.
The computations use actual charts of the symmetric relative Proj. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {X Y : Scheme.{0}}

/-- On a neighborhood of each base point, every affine open has the same
functions as its preimage and that preimage has acyclic structure sheaf. -/
@[expose] def AcyclicProjection (p : Y ⟶ X) : Prop :=
  ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ U : X.Opens, U ≤ V → IsAffineOpen U →
    IsIso (p.app U) ∧ ∀ q : ℕ, Subsingleton
      (cohomologyOn (SheafOfModules.unit Y.ringCatSheaf) (q + 1) (p ⁻¹ᵁ U))

namespace AcyclicProjection

variable {p : Y ⟶ X}

private theorem chart (U : X.Opens) (hU : IsAffineOpen U)
    (j : projectiveLine Γ(X, U) ⟶ Y) [IsOpenImmersion j]
    (hr : j.opensRange = p ⁻¹ᵁ U)
    (hj : j ≫ p = (projectiveLine Γ(X, U) ↘ Spec (.of Γ(X, U))) ≫ hU.fromSpec) :
    IsIso (p.app U) ∧ ∀ q : ℕ, Subsingleton
      (cohomologyOn (SheafOfModules.unit Y.ringCatSheaf) (q + 1) (p ⁻¹ᵁ U)) := by
  let R := Γ(X, U)
  let l := projectiveLine R ↘ Spec (.of R)
  constructor
  · have hl : IsIso l.appTop := by
      have : IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ l.appTop) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr (by
          convert projectiveLine.bijective_baseRingToGlobalSections R using 1
          exact funext fun r ↦ (baseRingToGlobalSections_apply R (projectiveLine R) r).symm)
      exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of R)).inv _
    have ht (W) (hw : W = ⊤) : IsIso (l.app W) := by subst W; exact hl
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    have hb : IsIso (hU.fromSpec.app U) := hU.fromSpec.isIso_app U hU.opensRange_fromSpec.ge
    have : IsIso (j.app (p ⁻¹ᵁ U)) := j.isIso_app _ hr.ge
    have h := Scheme.Hom.congr_app hj U
    rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at h
    have : IsIso (p.app U ≫ j.app (p ⁻¹ᵁ U)) := by
      rw [h]
      exact IsIso.comp_isIso' (IsIso.comp_isIso' hb (ht _ hU.fromSpec_preimage_self))
        (Functor.map_isIso _ _)
    exact IsIso.of_isIso_comp_right _ (j.app (p ⁻¹ᵁ U))
  · intro q
    rw [← hr]
    let M := SheafOfModules.unit Y.ringCatSheaf
    let e := cohomologyOnOpensRangeIso j M (q + 1) ≪≫
      (cohomologyFunctor (projectiveLine R) (q + 1)).mapIso (restrictUnitIso j)
    exact @Function.Injective.subsingleton _ _ _ e.addCommGroupIsoToAddEquiv.injective
      (projectiveSpaceOverRing_unit_cohomology_succ R 1 q)

private theorem basis (h : AcyclicProjection p) :
    ∃ (B : Set X.Opens), Opens.IsBasis B ∧ ∀ U ∈ B, IsIso (p.app U) ∧ ∀ q : ℕ,
      Subsingleton (cohomologyOn (SheafOfModules.unit Y.ringCatSheaf) (q + 1) (p ⁻¹ᵁ U)) := by
  choose V hx hv using h
  let B : Set X.Opens := {U | IsAffineOpen U ∧ ∃ x, U ≤ V x}
  refine ⟨B, Opens.isBasis_iff_nbhd.mpr ?_, ?_⟩
  · intro W x hW
    obtain ⟨U, hU, hu, hle⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W ⊓ V x from ⟨hW, hx x⟩)
    exact ⟨U, ⟨hU, x, le_trans hle inf_le_right⟩, hu, le_trans hle inf_le_left⟩
  · rintro U ⟨hU, x, hle⟩
    exact hv x U hle hU

theorem isIso_app (h : AcyclicProjection p) (U : X.Opens) : IsIso (p.app U) := by
  obtain ⟨B, hb, hv⟩ := h.basis
  have hB : Opens.IsBasis (Set.range fun i : B ↦ i.val) := by
    rwa [Subtype.range_coe]
  exact p.isIso_app_of_isBasis hB (fun i ↦ (hv i i.property).1) U

theorem higher (h : AcyclicProjection p) (q : ℕ) :
    IsZero ((p.higherDirectImage (q + 1)).obj (SheafOfModules.unit Y.ringCatSheaf)) := by
  obtain ⟨B, hb, hv⟩ := h.basis
  exact p.isZero_higherDirectImage_succ_of_isBasis _ _ hb (fun U hU ↦ (hv U hU).2 q)

def pushforwardUnitIso (h : AcyclicProjection p) :
    𝟙_ X.Modules ≅ (pushforward p).obj (𝟙_ Y.Modules) := by
  let u : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom
  have : IsIso u := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    have := h.isIso_app U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (p.app U))
  exact eqToIso (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf) ≪≫ asIso u ≪≫
    (pushforward p).mapIso (eqToIso (TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf).symm)

def pushforwardBundleIso (h : AcyclicProjection p) (E : FiniteLocallyFreeSheaf X) :
    E.obj ≅ (pushforward p).obj ((Scheme.Modules.pullback p).obj E.obj) :=
  (ρ_ E.obj).symm ≪≫ (tensorLeft E.obj).mapIso h.pushforwardUnitIso ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso p E ≪≫
    (pushforward p).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p E))

/-- A frame at a point can be used on every smaller affine chart. -/
theorem frame (E : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ I : Type, Finite I ∧ Nat.card I = E.rank x ∧
      ∀ U : X.Opens, U ≤ V → ∀ hU : IsAffineOpen U,
        Nonempty ((Scheme.Modules.pullback hU.fromSpec).obj E.obj ≅ SheafOfModules.free I) := by
  obtain ⟨V, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
  refine ⟨V, hx, σ.I, hI, (E.rank_apply_eq_natCard hx σ).symm, fun U hle hU ↦ ?_⟩
  let j := IsOpenImmersion.lift V.ι hU.fromSpec (by rwa [hU.range_fromSpec, Scheme.Opens.range_ι])
  have hj : j ≫ V.ι = hU.fromSpec := IsOpenImmersion.lift_fac _ _ _
  let e := E.obj.restrictIsoFreeOfOverIsoFree V (asIso σ.π).symm
  exact ⟨((pullbackCongr hj).app E.obj).symm ≪≫ ((pullbackComp j V.ι).app E.obj).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (((restrictFunctorIsoPullback V.ι).app E.obj).symm ≪≫ e) ≪≫
    SheafOfModules.pullbackObjFreeIso j.toRingCatSheafHom σ.I⟩

/-- The projectivization of an arbitrary rank-two bundle satisfies the
local structure sheaf comparison. -/
theorem symmetric (E : FiniteLocallyFreeSheaf X) (hr : ∀ x : X, E.rank x = 2) :
    AcyclicProjection ((gradedSymmetricAlgebra X).obj
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)).obj.relativeProjToBase := by
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let A := ((gradedSymmetricAlgebra X).obj F).obj
  intro x
  obtain ⟨V, hx, I, hI, hi, he⟩ := frame E x
  refine ⟨V, hx, fun U hu hU ↦ ?_⟩
  let R := Γ(X, U)
  have : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = 2 := (Nat.card_eq_fintype_card (α := I)).symm.trans
    (hi.trans (hr x))
  obtain ⟨e⟩ := he U hu hU
  let a := E.obj.fromSpecSectionsEquiv hU
  let b := (moduleSpecΓFunctor.mapIso
    ((restrictFunctorIsoPullback hU.fromSpec).app E.obj ≪≫ e)).toLinearEquiv
  let c := (moduleSpecΓFunctorFreeIso (R := R) I).toLinearEquiv
  let d := Finsupp.linearEquivFunOnFinite (R := R) (α := I) (M := R)
  let g : (I → R) ≃ₗ[R] Fin 2 → R :=
    LinearEquiv.piCongrLeft' R (fun _ => R) (Fintype.equivFinOfCardEq hcard)
  let v : (Fin 2 → R) ≃ₗ[R] ((sectionsFunctor U).obj F.obj) :=
    (a.trans (b.trans (c.trans (d.trans g)))).symm
  let i : X.AffineZariskiSite := ⟨U, hU⟩
  let z : Proj (A.gradedSectionsGrading U) ≅ projectiveLine R :=
    symmetricSectionsProjIso F hU ≪≫ Proj.symmetricAlgebraMapIso R v
  have hz : z.hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      Proj.toSpecCoeff (A.gradedSectionsGrading U) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    change ((symmetricSectionsProjIso F hU).hom ≫ (Proj.symmetricAlgebraMapIso R v).hom) ≫ _ = _
    rw [Category.assoc, Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over F hU
  apply chart U hU (z.inv ≫ A.relativeProjCover.f i)
  · rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact (A.relativeProjToBase_preimage i).symm
  · change (z.inv ≫ A.relativeProjCover.f i) ≫ A.relativeProjToBase = _
    rw [Category.assoc, CommMon.relativeProjCover_f_relativeProjToBase]
    exact (congrArg (z.inv ≫ ·) ((hz.symm =≫ hU.fromSpec))).trans
      (by rw [Category.assoc, Iso.inv_hom_id_assoc])

end AcyclicProjection
end DKInequality