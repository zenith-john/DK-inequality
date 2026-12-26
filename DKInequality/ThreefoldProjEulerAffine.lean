module

public import DKInequality.ThreefoldProjEulerGraded

/-! On every affine base frame, the relative twists restrict to the usual
twists on a projective line. These frames form a basis. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.ProjectiveTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

variable {X : Scheme.{0}} (F : QuasicoherentSheaf X)
set_option quotPrecheck false
local notation "A" => ((gradedSymmetricAlgebra X).obj F).obj
local notation "π" => (A).relativeProjToBase

def IsFrame (U : X.Opens) : Prop :=
  IsAffineOpen U ∧ Nonempty (Module.Basis (Fin 2) Γ(X, U) ((sectionsFunctor U).obj F.obj))

theorem frames (E : FiniteLocallyFreeSheaf X) (hr : ∀ x : X, E.rank x = 2) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ U : X.Opens, U ≤ V → IsAffineOpen U →
      IsFrame ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) U := by
  obtain ⟨V, hx, I, hI, hi, he⟩ := AcyclicProjection.frame E x
  refine ⟨V, hx, fun U hu hU ↦ ⟨hU, ?_⟩⟩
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
  let v := (a.trans (b.trans (c.trans (d.trans g)))).symm
  exact ⟨(Pi.basisFun R (Fin 2)).map v⟩

theorem frames_basis (E : FiniteLocallyFreeSheaf X) (hr : ∀ x : X, E.rank x = 2) :
    Opens.IsBasis (Set.range fun i : {U // IsFrame
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) U} ↦ i.val) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hx ↦ ?_
  obtain ⟨D, hD, hd⟩ := frames E hr x
  obtain ⟨U, hU, hu, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ D from ⟨hx, hD⟩)
  exact ⟨U, ⟨⟨U, hd U (le_trans hle inf_le_right) hU⟩, rfl⟩, hu, le_trans hle inf_le_left⟩

variable {U : X.Opens}

theorem frame_vanishing (hu : IsFrame F U) (m : ℤ) (hm : -1 ≤ m)
    (n : ℕ) (hn : 0 < n ∨ m < 0) :
    Subsingleton (cohomologyOn ((A).relativeProjTwistingSheaf m) n ((π) ⁻¹ᵁ U)) := by
  obtain ⟨hU, ⟨b⟩⟩ := hu
  let i : X.AffineZariskiSite := ⟨U, hU⟩
  let M := (A).relativeProjTwistingSheaf m
  let S := TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj F.obj)
  have hv : Subsingleton (Cohomology (Proj.twistingSheaf S m) n) := by
    by_cases h : 0 < n
    · exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (by simp; omega) h
    obtain rfl : n = 0 := by omega
    have : Subsingleton Γ(Proj.twistingSheaf S m, ⊤) := subsingleton_of_forall_eq 0
      (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg (hn.resolve_left h) b)
    exact (cohomologyZeroEquiv _).injective.subsingleton
  have he := vanishing_of_graded_iso (symmetricSectionsGradedInv F hU)
    (symmetricSectionsGradedHom F hU) (gradedSymmetricAlgebraSectionsEquiv F hU).symm_apply_apply
    (gradedSymmetricAlgebraSectionsEquiv F hU).apply_symm_apply m n hv
  let j := (A).relativeProjCover.f i
  let e := cohomologyOnOpensRangeIso j M n ≪≫
    (cohomologyFunctor _ n).mapIso ((A).restrictRelativeProjTwistingSheafIso m i)
  rw [show (π) ⁻¹ᵁ U = j.opensRange from (A).relativeProjToBase_preimage i]
  exact @Function.Injective.subsingleton _ _ _ e.addCommGroupIsoToAddEquiv.injective he

theorem frame_no_sections (hu : IsFrame F U) (m : ℤ) (hm : m < 0) :
    Subsingleton Γ((A).relativeProjTwistingSheaf m, (π) ⁻¹ᵁ U) := by
  obtain ⟨hU, ⟨b⟩⟩ := hu
  let i : X.AffineZariskiSite := ⟨U, hU⟩
  let S := TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj F.obj)
  have : Subsingleton Γ(Proj.twistingSheaf S m, ⊤) := subsingleton_of_forall_eq 0
    (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hm b)
  have hv : Subsingleton (Cohomology (Proj.twistingSheaf S m) 0) :=
    (cohomologyZeroEquiv _).injective.subsingleton
  have hg := vanishing_of_graded_iso (symmetricSectionsGradedInv F hU)
    (symmetricSectionsGradedHom F hU) (gradedSymmetricAlgebraSectionsEquiv F hU).symm_apply_apply
    (gradedSymmetricAlgebraSectionsEquiv F hU).apply_symm_apply m 0 hv
  let M := (A).relativeProjTwistingSheaf m
  let j := (A).relativeProjCover.f i
  let e := (sectionsFunctor ⊤).mapIso ((A).restrictRelativeProjTwistingSheafIso m i)
  have hz : Subsingleton Γ(Proj.twistingSheaf ((A).gradedSectionsGrading U) m, ⊤) :=
    (cohomologyZeroEquiv _).symm.injective.subsingleton
  have h : Subsingleton Γ(M, j ''ᵁ ⊤) :=
    @Function.Injective.subsingleton _ _ _ e.toLinearEquiv.injective hz
  rw [Scheme.Hom.image_top_eq_opensRange, show j.opensRange = (π) ⁻¹ᵁ U from
    ((A).relativeProjToBase_preimage i).symm] at h
  exact h

theorem frame_bijective (hu : IsFrame F U) (n : ℕ) :
    Function.Bijective (((A).relativeProjToTwistingSheaf (rfl : (n : ℤ) = n)).app U) := by
  obtain ⟨hU, ⟨b⟩⟩ := hu
  let i : X.AffineZariskiSite := ⟨U, hU⟩
  have ht := bijective_of_graded_iso (symmetricSectionsGradedInv F hU)
    (symmetricSectionsGradedHom F hU) (gradedSymmetricAlgebraSectionsEquiv F hU).symm_apply_apply
    (gradedSymmetricAlgebraSectionsEquiv F hU).apply_symm_apply n
    (TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top n b)
  let g : Γ((A).X n, U) → (A).gradedSectionsGrading U n :=
    fun a ↦ ⟨DirectSum.of _ n a, (A).of_mem_gradedSectionsGrading n a⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ he ↦ DirectSum.of_injective n (congrArg Subtype.val he)
    · intro a
      obtain ⟨w, hw⟩ := DirectSum.mem_summand.mp a.property
      exact ⟨w, Subtype.ext hw⟩
  have hj := ((A).relativeProjTwistingSheafGlueData n).bijective_π_app
    ((A).bijective_relativeProjTwistingSheafGlueData_map_app n)
    ((A).relativeProjToBase_preimage i).le
  have he : colimit.ι (A).relativeProjGluingData.functor i ⁻¹ᵁ ((π) ⁻¹ᵁ U) = ⊤ := by
    change (A).relativeProjCover.f i ⁻¹ᵁ ((π) ⁻¹ᵁ i.toOpens) = ⊤
    rw [CommMon.relativeProjToBase_preimage, Scheme.Hom.preimage_opensRange]
  apply (hj.of_comp_iff' _).mp
  have ht' : Function.Bijective (Proj.toTwistingSheaf ((A).gradedSectionsGrading U)
      (rfl : (n : ℤ) = n) (colimit.ι (A).relativeProjGluingData.functor i ⁻¹ᵁ ((π) ⁻¹ᵁ U))) := by
    rw [he]
    exact ht
  refine (congrArg Function.Bijective ?_).mp (ht'.comp hg)
  exact funext fun t ↦ ((A).π_app_relativeProjToTwistingSheaf_app (rfl : (n : ℤ) = n) i t).symm

end DKInequality.ProjectiveTwist