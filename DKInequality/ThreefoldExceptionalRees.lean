module

public import DKInequality.ThreefoldCanonicalPicard
public import TauCeti.AlgebraicGeometry.Blowup.Exceptional
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-! The exceptional ideal of an affine blowup is the positive Rees twist. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry reesAlgebra Proj

@[expose] public section
noncomputable section
namespace DKInequality.Blowup

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {R : Type u} [CommRing R] (I : Ideal R)

theorem rees_cover :
    ⨆ a : I, basicOpen (grade I) (monomialDegreeOne a.property) = ⊤ := by
  have h := iSup_opensRange_affineBlowupι (R := R) (I := I)
    (s := fun a : I ↦ (a : R)) (by simp)
  simp_rw [opensRange_affineBlowupι] at h
  exact h

/-- The positive twist on the Rees spectrum. -/
def reesTwist : InvertibleSheaf (Proj (grade I)) :=
  ⟨twistingSheaf (grade I) 1, isInvertible_twistingSheaf_of_iSup_eq_top
    (fun a : I ↦ monomialDegreeOne a.property)
    (fun a ↦ monomialDegreeOne_mem_grade a.property) (rees_cover I) 1⟩

theorem exists_parameter (x : Proj (grade I)) :
    ∃ a : I, x ∈ basicOpen (grade I) (monomialDegreeOne a.property) := by
  rw [← TopologicalSpace.Opens.mem_iSup, rees_cover]
  trivial

theorem cross (a b : I) :
    algebraMap R (reesAlgebra I) a * monomialDegreeOne b.property =
      algebraMap R (reesAlgebra I) b * monomialDegreeOne a.property := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq,
    coe_monomialDegreeOne, Polynomial.C_mul_monomial, mul_comm]

def parameter (x : Proj (grade I)) := (exists_parameter I x).choose

theorem parameter_mem (x : Proj (grade I)) :
    x ∈ basicOpen (grade I) (monomialDegreeOne (parameter I x).property) :=
  (exists_parameter I x).choose_spec

/-- The local expressions `a / (aT)` agree on the overlaps of the Rees charts. -/
def reciprocal (U : (Proj (grade I)).Opens) :
    Γ(twistingSheaf (grade I) (-1), U) := by
  refine ⟨fun x ↦ Localization.mk (algebraMap R (reesAlgebra I) (parameter I x.val))
    ⟨monomialDegreeOne (parameter I x.val).property, parameter_mem I x.val⟩, fun x ↦ ?_⟩
  let a := parameter I x.val
  refine ⟨U ⊓ basicOpen (grade I) (monomialDegreeOne a.property),
    ⟨x.property, parameter_mem I x.val⟩, homOfLE inf_le_left, 1, 0, by norm_num,
    gradeZeroEquiv I a, ⟨_, monomialDegreeOne_mem_grade a.property⟩, fun y ↦ y.property.2,
    fun y ↦ ?_⟩
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  rw [mul_comm, mul_comm _ ((↑(gradeZeroEquiv I a) : reesAlgebra I))]
  rw [gradeZeroEquiv_apply, SetLike.GradeZero.coe_algebraMap]
  exact cross I (parameter I y.val) a

/-- Division by the formal Rees variable, sending `aT` to `a`. -/
def reesEvaluation : twistingSheaf (grade I) 1 ⟶
    SheafOfModules.unit (Proj (grade I)).ringCatSheaf :=
  (show twistingSheaf (grade I) 1 ⟶ twistingSheaf (grade I) 0 from
    ⟨{ app := fun U ↦ by
         let f := ModuleCat.ofHom (twistingSheaf.mul (grade I) U.unop (-1) 1 (reciprocal I U.unop))
         exact f
       naturality := fun _ ↦ rfl }⟩) ≫ (unitIsoTwistingSheafZero (grade I)).inv

theorem reesEvaluation_parameter (a : I) (U : (Proj (grade I)).Opens) :
    (reesEvaluation I).app U (toTwistingSheaf (grade I) (j := 1) rfl U
      ⟨_, monomialDegreeOne_mem_grade a.property⟩) =
      (toSpecCoeff (grade I)).appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv a) := by
  let p := toSpecCoeff (grade I)
  have he : p.appLE ⊤ U le_top = p.appTop ≫ (Proj (grade I)).presheaf.map U.leTop.op := by
    rw [← show p.appLE ⊤ ⊤ le_top = p.appTop from Scheme.Hom.appLE_eq_app _,
      Scheme.Hom.appLE_map]
  rw [he, ConcreteCategory.comp_apply]
  let t := toTwistingSheaf (grade I) (j := 1) rfl U
    ⟨_, monomialDegreeOne_mem_grade a.property⟩
  change (sectionsLinearEquivTwistingSheafZero (grade I) U).symm
    (twistingSheaf.mul (grade I) U (-1) 1 (reciprocal I U) t) = _
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  rw [sectionsLinearEquivTwistingSheafZero_symm_apply_val, twistingSheaf.mul_apply]
  let y : (⊤ : (Proj (grade I)).Opens) := ⟨x.val, trivial⟩
  let b := parameter I x.val
  change Localization.mk (algebraMap R (reesAlgebra I) b)
      ⟨monomialDegreeOne b.property, parameter_mem I x.val⟩ *
      Localization.mk (monomialDegreeOne a.property) 1 =
    ((p.appTop ((Scheme.ΓSpecIso (.of R)).inv a)).val y).val
  rw [val_toSpecCoeff_appTop_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simpa [mul_comm] using cross I b a

theorem parameter_generator (a : I) (U : (Proj (grade I)).Opens)
    (hU : U ≤ basicOpen (grade I) (monomialDegreeOne a.property)) :
    twistingSheaf.chartGenerator 1 _ (monomialDegreeOne_mem_grade a.property) U hU =
      toTwistingSheaf (grade I) (j := 1) rfl U
        ⟨_, monomialDegreeOne_mem_grade a.property⟩ := by
  apply twistingSheaf.ext
  intro x
  rw [twistingSheaf.chartGenerator_apply, toTwistingSheaf_apply_apply]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp

/-- On each standard chart the image of evaluation is generated by its
parameter. Conversely every generator of the center is hit by evaluation. -/
theorem reesEvaluation_image :
    let _ := (reesTwist I).property
    (reesEvaluation I).imageIdealSheaf = affineBlowupExceptionalIdeal R I := by
  let _ := (reesTwist I).property
  let V (a : I) : (Proj (grade I)).affineOpens :=
    ⟨_, Proj.isAffineOpen_basicOpen _ _ (monomialDegreeOne_mem_grade a.property) one_pos⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V (rees_cover I) fun a ↦ ?_
  let W : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  rw [affineBlowupExceptionalIdeal_def, ← toSpecCoeff_reesAlgebra,
    Scheme.IdealSheafData.ideal_comap_of_le _ _ W (V a) le_top,
    Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.Modules.Hom.imageIdealSheaf_ideal]
  simp [W]
  apply le_antisymm
  · intro r hr
    obtain ⟨s, rfl⟩ := (Scheme.Modules.Hom.mem_imageIdeal _).mp hr
    obtain ⟨c, rfl⟩ := (twistingSheaf.chartSectionsLinearEquiv 1 _
      (monomialDegreeOne_mem_grade a.property) (V a).val le_rfl).surjective s
    rw [twistingSheaf.chartSectionsLinearEquiv_apply, parameter_generator,
      Scheme.Modules.Hom.app_smul, reesEvaluation_parameter]
    exact Submodule.smul_mem _ c (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ a.property))
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact (Scheme.Modules.Hom.mem_imageIdeal _).mpr ⟨_, reesEvaluation_parameter I ⟨r, hr⟩ (V a).val⟩

/-- The Cartier ideal line bundle on a nonempty affine blowup of a domain
is the positive twist on the Rees spectrum. -/
theorem reesTwist_class [IsDomain R] (x : Proj (grade I)) :
    LineBundleClass.mk (reesTwist I) = LineBundleClass.mk
      (isEffectiveCartier_affineBlowupExceptionalIdeal (I := I)).toInvertibleSheaf := by
  have : IsIntegral (Proj (grade I)) := Proj.isIntegral_of_isDomain _
    (fun h ↦ x.not_irrelevant_le (h ▸ bot_le))
  let L := reesTwist I
  let _ := L.property
  let φ : L.obj ⟶ SheafOfModules.unit _ := reesEvaluation I
  have he : φ.imageIdealSheaf = affineBlowupExceptionalIdeal R I := reesEvaluation_image I
  have hI : φ.imageIdealSheaf.IsEffectiveCartier := he.symm ▸
    isEffectiveCartier_affineBlowupExceptionalIdeal
  have : Epi φ.toImageIdealSheaf := Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _
    fun U hU s ↦ by
      have hs := φ.imageIdealSheaf.sheafι_app_mem U s
      rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨U, hU⟩,
        Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal] at hs
      obtain ⟨t, ht⟩ := hs
      exact ⟨t, φ.imageIdealSheaf.sheafι_app_injective U
        ((φ.toImageIdealSheaf_app_sheafι U t).trans ht)⟩
  exact (CanonicalPicard.class_eq_of_epi L hI.toInvertibleSheaf
    (φ.toImageIdealSheaf ≫ (eqToIso hI.toInvertibleSheaf_obj).inv)).trans
    (LineBundleClass.mk_toInvertibleSheaf_congr hI _ he)

end DKInequality.Blowup