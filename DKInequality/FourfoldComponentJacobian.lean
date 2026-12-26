module

public import DKInequality.FourfoldGlobalJacobian
public import DKInequality.FourfoldCanonicalImages
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The canonical image ideals on the selected abelian incidence components. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem canonical_image_restrict (k : Type) [Field k] {X Y X' Y' : Scheme}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [X'.Over (Spec (.of k))] [Y'.Over (Spec (.of k))]
    (q : X ⟶ Y) [q.IsOver (Spec (.of k))]
    (i : X' ⟶ X) [i.IsOver (Spec (.of k))] [IsOpenImmersion i]
    (j : Y' ⟶ Y) [j.IsOver (Spec (.of k))] [IsOpenImmersion j]
    (g : X' ⟶ Y') [g.IsOver (Spec (.of k))]
    (w : i ≫ q = g ≫ j) (n : ℕ) (I : X.IdealSheafData)
    (h : imageSubobject (canonicalPullbackMap k q n) =
      imageSubobject (idealAction I (forms k X n))) :
    imageSubobject (canonicalPullbackMap k g n) =
      imageSubobject (idealAction (I.comap i) (forms k X' n)) := by
  let F := Scheme.Modules.pullback i
  have hm : imageSubobject (F.map (canonicalPullbackMap k q n)) =
      imageSubobject (F.map (idealAction I (forms k X n))) := by
    rw [moduleImageSubobject_pullback, moduleImageSubobject_pullback, h]
  obtain ⟨e₁, e₂, he⟩ := canonicalPullbackMap_openSquare k q i j g w n
  have hh := congrArg (Subobject.map e₂.hom).obj
    (hm.trans (idealAction_pullback_imageSubobject i I (forms k X n)))
  rw [moduleImageSubobject_comp_iso, moduleImageSubobject_comp_iso,
    idealAction_imageSubobject_comp_iso] at hh
  have he' := congrArg (fun m ↦ @imageSubobject X'.Modules _ _ _ m (HasImages.has_image m)) he
  exact (imageSubobject_iso_comp e₁.hom (canonicalPullbackMap k g n)).symm.trans
    (he'.symm.trans hh)

namespace AbelianFourfoldModel

local notation "a₆" => fourfoldAbelianBase.toOver.hom

theorem incidence_canonical_images (B : AbelianFourfoldModel) :
    HasCanonicalImage B.U B.X B.bX B.bX_over B.E ∧
    HasCanonicalImage B.U B.Z B.bZ B.bZ_over (B.E ^ 2) := by
  let f := B.f
  let s := simultaneousToImage a₆ f
  let t := simultaneousToRow a₆ f
  let i := (simultaneousComponentOpen a₆ f B.V).ι
  let j := (rowIncidenceToBase a₆ f ⁻¹ᵁ B.V).ι
  let l := (imageIncidenceToBase a₆ f ⁻¹ᵁ B.V).ι
  let E := simultaneousVertexIdeal a₆ f
  let _ : (simultaneousIncidence a₆ f).Over (Spec (.of ℂ)) :=
    ⟨s ≫ imageIncidenceToBase a₆ f ≫ a₆⟩
  let _ : (imageIncidence a₆ f).Over (Spec (.of ℂ)) := ⟨imageIncidenceToBase a₆ f ≫ a₆⟩
  let _ : (rowIncidence a₆ f).Over (Spec (.of ℂ)) := ⟨rowIncidenceToBase a₆ f ≫ a₆⟩
  have : s.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : t.IsOver (Spec (.of ℂ)) := ⟨(pullback.condition_assoc a₆).symm⟩
  have : B.bX.IsOver (Spec (.of ℂ)) := ⟨B.bX_over⟩
  have : B.bZ.IsOver (Spec (.of ℂ)) := ⟨B.bZ_over⟩
  have : Smooth a₆ := SmoothOfRelativeDimension.smooth 6 _
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a₆ f).mp
    (B.general.transverseVertices a₆)
  obtain ⟨hx, hz⟩ := simultaneous_canonical_images a₆ f
  have hi : (show B.U.scheme ⟶ _ from i).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hj : (show B.X.scheme ⟶ _ from j).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hl : (show B.Z.scheme ⟶ _ from l).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  constructor
  · exact canonical_image_restrict ℂ (X' := B.U.scheme) (Y' := B.X.scheme)
      t i j B.bX (simultaneousComponentToRow_ι a₆ f B.V).symm 4 E hx
  · have h := canonical_image_restrict ℂ (X' := B.U.scheme) (Y' := B.Z.scheme)
      s i l B.bZ (morphismRestrict_ι _ _).symm 4 (E ^ 2) hz
    rw [pow_two, comap_mul] at h
    rw [pow_two]
    exact h

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
