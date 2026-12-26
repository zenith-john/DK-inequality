module

public import DKInequality.FourfoldCenterLineCartier
import DKInequality.FourfoldPivotCoverage
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The quadratic coordinate relation on the center of the target blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Scheme.{0}}

private theorem sectionZeroIdeal_neg (L : InvertibleSheaf X) (s : LineSection L) :
    sectionZeroIdeal L (-s) = sectionZeroIdeal L s := by
  have h (t : LineSection L) : sectionZeroIdeal L (-t) ≤ sectionZeroIdeal L t := by
    let I := sectionZeroIdeal L t
    change _ ≤ I
    rw [← I.ker_subschemeι, ← map_bot, le_map_iff_comap_le, le_bot_iff,
      sectionZeroIdeal_comap_eq_bot_iff, Functor.map_neg, neg_eq_zero,
      ← sectionZeroIdeal_comap_eq_bot_iff, ← le_bot_iff, ← le_map_iff_comap_le,
      map_bot, ker_subschemeι]
  exact le_antisymm (h s) (by simpa using h (-s))

private theorem sup_mul_ideal (I J K : X.IdealSheafData) :
    (I ⊔ J) * K = I * K ⊔ J * K := by
  ext U : 2
  exact Ideal.sup_mul (I.ideal U) (J.ideal U) (K.ideal U)

private theorem eliminate_coordinate (A B S T : X.IdealSheafData)
    (h : A * S = B * T) (hc : S ⊔ T = ⊤) : (A ⊔ B) * S = B := by
  rw [sup_mul_ideal, h, mul_comm B T, mul_comm B S, ← sup_mul_ideal, sup_comm, hc,
    Scheme.IdealSheafData.top_mul]

namespace AbelianFourfoldModel
local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "P₁" => Proj (projectiveGrading ℂ 1)
variable (B : AbelianFourfoldModel)

abbrev imageDirection : B.Z.scheme ⟶ P₁ :=
  (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι ≫ (imageIncidenceIdeal a₆ B.f).subschemeι ≫
    incidenceProjectiveProjection a₆ 1

theorem vertexLine_direction : B.vertexLine ≫ B.imageDirection = 𝟙 _ := by
  rw [imageDirection, ← Category.assoc, B.vertexLine_to_image, imageLineLift, Category.assoc,
    imageIncidenceVertexLift, IsClosedImmersion.lift_fac_assoc, projectiveSpaceProductMap,
    incidenceProjectiveProjection, pullback.lift_snd]
  exact (rationalProjectiveSpaceProductIso B.vertexPoint B.vertexPoint_over 1).inv_hom_id

abbrev centerToBase := B.I.subschemeι ≫ B.imageToBase
abbrev centerDirection := B.I.subschemeι ≫ B.imageDirection

theorem centerLine_direction : B.centerLine ≫ B.centerDirection = 𝟙 _ := by
  rw [centerDirection, ← Category.assoc, centerLine_comp, vertexLine_direction]

theorem centerLine_cartesian :
    IsPullback B.centerLine (projectiveSpaceMap ℂ 1) B.centerToBase B.vertexPoint := by
  have h : IsPullback B.centerLine (𝟙 _) B.I.subschemeι B.vertexLine :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp, centerLine_comp]⟩
  simpa only [Category.id_comp] using h.paste_vert B.vertexLine_cartesian

abbrev centerEntry (i : Fin 2) (j : Fin 3) :=
  (sectionZeroIdeal _ (B.f i j)).comap B.centerToBase

theorem center_entry_relation (j : Fin 3) :
    B.centerEntry 1 j * rulingIdeal B.centerDirection 0 =
      B.centerEntry 0 j * rulingIdeal B.centerDirection 1 := by
  let u := B.I.subschemeι ≫ (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι
  let g := u ≫ (imageIncidenceIdeal a₆ B.f).subschemeι
  let s := incidenceMonomial a₆ 1 (B.f 1 j) 0
  let t := incidenceMonomial a₆ 1 (B.f 0 j) 1
  have hk : sectionZeroIdeal _ (s - t) ≤ g.ker := by
    have h : sectionZeroIdeal _ (s - t) ≤ imageIncidenceIdeal a₆ B.f := le_iSup_of_le j le_rfl
    exact h.trans ((imageIncidenceIdeal a₆ B.f).ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _))
  have he := row_zero_ideals_eq g s t hk
  dsimp only [s, t] at he
  rw [incidenceMonomial_zeroIdeal, incidenceMonomial_zeroIdeal] at he
  simpa only [g, u, centerEntry, centerToBase, imageToBase, rulingIdeal, centerDirection,
    imageDirection, imageIncidenceToBase, Category.assoc] using he

theorem center_vertex_equations :
    B.centerEntry 0 2 = ⊥ ∧ B.centerEntry 1 2 = ⊥ ∧ B.centerEntry 0 0 = B.centerEntry 1 1 := by
  have h : (centerBaseIdeal B.f).comap B.centerToBase ≤ ⊥ := by
    rw [centerToBase, comap_comp, ← le_map_iff_comap_le, map_bot, ker_subschemeι]
    rw [imageToBase, comap_comp]
    exact le_rfl
  rw [centerBaseIdeal, comap_sup, comap_sup, sup_le_iff, sup_le_iff] at h
  refine ⟨le_bot_iff.mp h.1.1, le_bot_iff.mp h.1.2, ?_⟩
  have hz : sectionZeroIdeal _ (B.f 0 0 - -B.f 1 1) ≤ B.centerToBase.ker := by
    rw [sub_neg_eq_add, ← map_bot, le_map_iff_comap_le]
    exact h.2
  simpa only [sectionZeroIdeal_neg] using row_zero_ideals_eq B.centerToBase _ _ hz

theorem center_vertex_square :
    (vertexIdeal B.f).comap B.centerToBase * (rulingIdeal B.centerDirection 0) ^ 2 =
      B.centerEntry 0 1 := by
  obtain ⟨h₀, h₁, ht⟩ := B.center_vertex_equations
  let A := B.centerEntry 0 0
  let C := B.centerEntry 1 0
  let D := B.centerEntry 0 1
  let S := rulingIdeal B.centerDirection 0
  let T := rulingIdeal B.centerDirection 1
  have he : (vertexIdeal B.f).comap B.centerToBase = (C ⊔ A) ⊔ (A ⊔ D) := by
    rw [vertexIdeal, (map_gc B.centerToBase).l_iSup]
    simp only [(map_gc B.centerToBase).l_iSup]
    change (⨆ i, ⨆ j, B.centerEntry i j) = _
    have hs (f : Fin 2 → B.I.subscheme.IdealSheafData) : (⨆ i, f i) = f 0 ⊔ f 1 := by
      refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup _ _) (le_iSup _ _))
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    simp only [hs, iSup_fin_three, h₀, h₁, sup_bot_eq, ← ht]
    exact sup_comm _ _
  have hc : S ⊔ T = ⊤ := rulingIdeal_cover _
  have ha : A * S = D * T := by rw [show A = _ from ht]; exact B.center_entry_relation 1
  have hb := eliminate_coordinate C A S T (B.center_entry_relation 0) hc
  have hd := eliminate_coordinate A D S T ha hc
  rw [he, pow_two, ← mul_assoc, sup_mul_ideal, hb, hd, hd]

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
