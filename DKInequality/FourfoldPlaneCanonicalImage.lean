module

public import DKInequality.FourfoldPlaneCanonicalChart
public import DKInequality.FourfoldCanonicalImages
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Global canonical images for the two blowups of the surface centers. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- On a smooth fourfold with a center locally pulled back from the plane origin
along smooth maps, the canonical image is the exceptional ideal times top forms. -/
theorem blowupImage_of_plane_model {S : Scheme} [S.Over (Spec (.of ℂ))]
    [SmoothOfRelativeDimension 4 (S ↘ Spec (.of ℂ))] (I : S.IdealSheafData)
    (h : ∀ x ∈ I.support, PlaneModelAt (S ↘ Spec (.of ℂ)) I x) :
    CanonicalPicard.BlowupImage ℂ 4 I := by
  let W := I.blowup
  let q := I.blowupToBase
  let _ : W.Over (Spec (.of ℂ)) := ⟨q ≫ (S ↘ Spec (.of ℂ))⟩
  have : q.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  let N := forms ℂ W 4
  let f : _ ⟶ N := canonicalPullbackMap ℂ q 4
  let g : _ ⟶ N := idealAction (I.comap q) N
  have hlocal (x : W) : ∃ (T : Scheme) (j : T ⟶ W),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
        imageSubobject ((Scheme.Modules.pullback j).map f) =
          imageSubobject ((Scheme.Modules.pullback j).map g) := by
    by_cases hx : q x ∈ I.support
    · exact PlaneModelAt.exists_canonical_chart I x (h _ hx)
    · let V := q ⁻¹ᵁ I.support.compl
      let _ : V.toScheme.Over (Spec (.of ℂ)) := ⟨V.ι ≫ q ≫ (S ↘ Spec (.of ℂ))⟩
      have : V.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
      have : IsOpenImmersion (V.ι ≫ q) := by
        rw [← morphismRestrict_ι q I.support.compl]
        have : IsIso (q ∣_ I.support.compl) :=
          inferInstanceAs (IsIso (I.blowupToBase ∣_ I.support.compl))
        infer_instance
      refine ⟨V.toScheme, V.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      exact canonical_image_on_open ℂ q (I.comap q) 4 V.ι
        (blowupExceptionalIdeal_comap_complement I)
  choose T j hj hcover himage using hlocal
  let _ (x : W) : IsOpenImmersion (j x) := hj x
  have hU : TopologicalSpace.IsOpenCover fun x ↦ (j x).opensRange := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (j x).mem_opensRange.mpr (hcover x)⟩
  exact moduleImageSubobject_eq_of_openCover j hU f g himage

namespace AbelianFourfoldModel

variable (B : AbelianFourfoldModel)

/-- The image of the canonical pullback for π is cut out by D with multiplicity one. -/
theorem blowup_canonical_image : HasCanonicalImage B.Y B.Z B.π rfl B.D := by
  have : IsProper fourfoldAbelianBase.toOver.hom := by
    have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
    exact Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension 4 (B.Z.scheme ↘ Spec (.of ℂ)) := B.Z.smoothDimension
  exact blowupImage_of_plane_model (S := B.Z.scheme) B.I
    (B.general.component_image_planeModel fourfoldAbelianBase.toOver.hom B.V)

/-- The strict transform center gives the same coefficient on the roof. -/
theorem strict_blowup_canonical_image : HasCanonicalImage B.W B.U B.μ rfl B.F := by
  have : IsProper fourfoldAbelianBase.toOver.hom := by
    have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
    exact Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension 4 (B.U.scheme ↘ Spec (.of ℂ)) := B.U.smoothDimension
  exact blowupImage_of_plane_model (S := B.U.scheme) B.J
    (B.general.component_strict_planeModel fourfoldAbelianBase.toOver.hom B.V)

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
