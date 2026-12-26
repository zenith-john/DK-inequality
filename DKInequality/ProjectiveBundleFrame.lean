module

import all TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import all DKInequality.ThreefoldProjEulerAffine
public import DKInequality.ProjectiveBundleGeneration
public import DKInequality.ThreefoldProjEulerTwist
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-! The trivialization of a projective bundle over a rank-two frame,
including the comparison of the twists after arbitrary base change. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveGeneration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

def lineTwist (R : Type) [CommRing R] (m : ℤ) : (projectiveLine R).Modules :=
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) m

theorem lineTwist_baseChange (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (m : ℤ) :
    Nonempty ((Scheme.Modules.pullback (projectiveLine.baseChangeProjection R T)).obj
      (lineTwist R m) ≅ lineTwist T m) := by
  unfold lineTwist
  rw [projectiveLine.baseChangeProjection, Proj.symmetricAlgebraMapIso_hom,
    Proj.symmetricAlgebraScalarTensorIso_hom, Proj.baseChangeProjection_def, ← Proj.map_comp,
    ← Proj.map_comp]
  exact ⟨asIso (Proj.pullbackTwistingSheafMap _ _ m)⟩

variable {B : Scheme.{0}} (F : QuasicoherentSheaf B) {U : B.Opens}
local notation "A" => ((gradedSymmetricAlgebra B).obj F).obj
local notation "R" => Γ(B,U)
local notation "G" => (A).gradedSectionsGrading U
local notation "M" => ((sectionsFunctor U).obj F.obj)

theorem frame_twist (hU : IsAffineOpen U) (v : (Fin 2 → R) ≃ₗ[R] M) (m : ℤ) :
    let z := symmetricSectionsProjIso F hU ≪≫ Proj.symmetricAlgebraMapIso (R) v
    Nonempty ((Scheme.Modules.pullback z.inv).obj (Proj.twistingSheaf (G) m) ≅ lineTwist (R) m) := by
  intro z
  unfold z lineTwist
  rw [Iso.trans_inv, Proj.symmetricAlgebraMapIso_inv, symmetricSectionsProjIso,
    Proj.mapIso_inv, ← Proj.map_comp]
  have hg := CommMon.isGeneratedInDegreeOne_iff.mp (symmetricAlgebraGeneratedInDegreeOne F) U hU
  exact ⟨Proj.pullbackTwistingSheafIso _ _ (fun x : (G) 1 ↦ x.val)
    (fun x ↦ x.property) (Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ hg) m⟩

theorem frame_chart (hu : ProjectiveTwist.IsFrame F U) (m : ℤ) :
    ∃ (hU : IsAffineOpen U) (u : projectiveLine (R) ⟶ (A).relativeProj),
      IsPullback u (projectiveLine (R) ↘ Spec (.of (R))) (A).relativeProjToBase hU.fromSpec ∧
      Nonempty ((Scheme.Modules.pullback u).obj ((A).relativeProjTwistingSheaf m) ≅
        lineTwist (R) m) := by
  obtain ⟨hU,⟨b⟩⟩ := hu
  let v : (Fin 2 → R) ≃ₗ[R] M := b.equivFun.symm
  let i : B.AffineZariskiSite := ⟨U,hU⟩
  let z := symmetricSectionsProjIso F hU ≪≫ Proj.symmetricAlgebraMapIso (R) v
  have hz : z.hom ≫ (projectiveLine (R) ↘ Spec (.of (R))) = Proj.toSpecCoeff (G) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    change ((symmetricSectionsProjIso F hU).hom ≫ (Proj.symmetricAlgebraMapIso (R) v).hom) ≫ _ = _
    rw [Category.assoc, Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over F hU
  let t := (A).relativeProjCover.f i
  refine ⟨hU,z.inv ≫ t,?_,?_⟩
  · refine ((A).isPullback_relativeProjCover i).flip.of_iso z (Iso.refl _) hU.isoSpec
      (Iso.refl _) ?_ ?_ (by simp) ?_
    · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · rw [hz, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
  · obtain ⟨d⟩ := frame_twist F hU v m
    exact ⟨((pullbackComp z.inv t).app _).symm ≪≫
      (Scheme.Modules.pullback z.inv).mapIso (((restrictFunctorIsoPullback t).app _).symm ≪≫
        (A).restrictRelativeProjTwistingSheafIso m i) ≪≫ d⟩

end DKInequality.ProjectiveGeneration
