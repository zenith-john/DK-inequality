module

public import DKInequality.FourfoldPlaneRows
import DKInequality.FourfoldProductVertexReduced
import DKInequality.FourfoldPivotCoverage
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The equations of a row identify the product of its ideal with each
coordinate ideal with the ideal of the corresponding entry. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Scheme}

private theorem row_sum_mul (I : Fin 3 → X.IdealSheafData) (J : X.IdealSheafData) :
    (⨆ i, I i) * J = ⨆ i, I i * J := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [ideal_mul, ideal_iSup, Pi.mul_apply, iSup_apply, Ideal.iSup_mul]

/-- A homogeneous triple of coordinates generates the unit ideal after
any base change to projective space. -/
theorem coordinate_ideals_span (p : X ⟶ Proj (projectiveGrading ℂ 2)) :
    (⨆ j : Fin 3, (sectionZeroIdeal _ (projectiveCoordinate ℂ 2 j)).comap p) = ⊤ := by
  rw [← support_eq_bot_iff, support_iSup]
  apply bot_unique
  intro x hx
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_projectiveChartAt ℂ 2).ge (Set.mem_univ (p x)))
  rw [← lineSectionOpen_projectiveCoordinate, lineSectionOpen_eq_support_compl] at hj
  have hm : x ∈ ((sectionZeroIdeal _ (projectiveCoordinate ℂ 2 j)).comap p).support :=
    TopologicalSpace.Closeds.mem_iInf.mp hx j
  rw [support_comap] at hm
  exact hj hm

theorem row_zero_ideals_eq (g : X ⟶ Y) {L : InvertibleSheaf Y}
    (s t : LineSection L) (h : sectionZeroIdeal L (s - t) ≤ g.ker) :
    (sectionZeroIdeal L s).comap g = (sectionZeroIdeal L t).comap g := by
  have hz : (sectionZeroIdeal L (s - t)).comap g = ⊥ := by
    rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot]
    exact h
  have he := (sectionZeroIdeal_comap_eq_bot_iff g (s - t)).mp hz
  rw [Functor.map_sub, sub_eq_zero] at he
  rw [sectionZeroIdeal_comap, sectionZeroIdeal_comap, pullbackLineSection,
    pullbackLineSection, he]

variable {A : Scheme} (a : A ⟶ Spec (.of ℂ)) {L : InvertibleSheaf A}

/-- Each incidence monomial cuts out the product of two pulled-back ideals. -/
theorem incidenceMonomial_zeroIdeal {m : ℕ} (s : LineSection L) (j : Fin (m + 1))
    (g : X ⟶ projectiveSpaceProduct a m) :
    (sectionZeroIdeal _ (incidenceMonomial a m s j)).comap g =
      (sectionZeroIdeal _ s).comap (g ≫ incidenceBaseProjection a m) *
        (sectionZeroIdeal _ (projectiveCoordinate ℂ m j)).comap
          (g ≫ incidenceProjectiveProjection a m) := by
  have he : sectionZeroIdeal _ (incidenceMonomial a m s j) =
      (sectionZeroIdeal L s).comap (incidenceBaseProjection a m) *
        (sectionZeroIdeal _ (projectiveCoordinate ℂ m j)).comap
          (incidenceProjectiveProjection a m) := by
    rw [sectionZeroIdeal_comap, sectionZeroIdeal_comap]
    exact sectionZeroIdeal_tensor (pullbackLineSection (incidenceBaseProjection a m) s)
      (pullbackLineSection (incidenceProjectiveProjection a m) (projectiveCoordinate ℂ m j))
  rw [he, comap_mul, comap_comp, comap_comp]

/-- On the row incidence, the two-by-two minors give the identities
of ideals (fᵢⱼ)(uₗ) = (fᵢₗ)(uⱼ), including their multiplicities. -/
theorem row_entry_coordinate_identity (f : SectionMatrix L) (u : X ⟶ rowIncidence a f)
    (i : Fin 2) (j l : Fin 3) :
    let b := u ≫ rowIncidenceToBase a f
    let p := u ≫ (rowIncidenceIdeal a f).subschemeι ≫ incidenceProjectiveProjection a 2
    (sectionZeroIdeal _ (f i j)).comap b *
      (sectionZeroIdeal _ (projectiveCoordinate ℂ 2 l)).comap p =
    (sectionZeroIdeal _ (f i l)).comap b *
      (sectionZeroIdeal _ (projectiveCoordinate ℂ 2 j)).comap p := by
  let g := u ≫ (rowIncidenceIdeal a f).subschemeι
  let s := incidenceMonomial a 2 (f i j) l
  let t := incidenceMonomial a 2 (f i l) j
  have hk : sectionZeroIdeal _ (s - t) ≤ g.ker := by
    have h : sectionZeroIdeal _ (s - t) ≤ rowIncidenceIdeal a f :=
      le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le l le_rfl))
    exact h.trans ((rowIncidenceIdeal a f).ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _))
  have he := row_zero_ideals_eq g s t hk
  dsimp only [s, t] at he
  rw [incidenceMonomial_zeroIdeal, incidenceMonomial_zeroIdeal] at he
  simpa only [g, rowIncidenceToBase, Category.assoc] using he

namespace AbelianFourfoldModel

local notation "a₆" => fourfoldAbelianBase.toOver.hom
variable (B : AbelianFourfoldModel) (V : fourfoldAbelianBase.toScheme.affineOpens)

/-- Summing the three homogeneous row relations eliminates the coordinate ideal.
No global choice of an invertible projective coordinate is needed. -/
theorem localRowIdeal_mul_coordinate (i : Fin 2) (l : Fin 3) :
    let j := (B.planeNeighborhood V).ι
    B.localRowIdeal V i *
        (sectionZeroIdeal _ (projectiveCoordinate ℂ 2 l)).comap (j ≫ B.rowDirection) =
      (sectionZeroIdeal _ (B.f i l)).comap (j ≫ B.rowToBase) := by
  intro j
  let b := j ≫ B.rowToBase
  let p := j ≫ B.rowDirection
  let u := j ≫ (rowIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι
  let M (k : Fin 3) := (sectionZeroIdeal _ (B.f i k)).comap b
  let U (k : Fin 3) := (sectionZeroIdeal _ (projectiveCoordinate ℂ 2 k)).comap p
  have hm : B.localRowIdeal V i = ⨆ k, M k := (map_gc b).l_iSup
  have hu : (⨆ k, U k) = ⊤ := coordinate_ideals_span p
  have he (k : Fin 3) : M k * U l = U k * M l := by
    rw [mul_comm (U k)]
    simpa only [M, U, p, b, u, rowToBase, rowDirection, Category.assoc] using
      row_entry_coordinate_identity a₆ B.f u i k l
  change B.localRowIdeal V i * U l = M l
  rw [hm, row_sum_mul, iSup_congr he, ← row_sum_mul, hu, Scheme.IdealSheafData.top_mul]

/-- On the open where the l-th homogeneous coordinate generates O(1),
the l-th entry generates the entire row ideal. -/
theorem localRowIdeal_on_chart (i : Fin 2) (l : Fin 3) :
    let j := (B.planeNeighborhood V).ι
    let U := (j ≫ B.rowDirection) ⁻¹ᵁ (projectiveChartAt ℂ 2 l).val
    (B.localRowIdeal V i).comap U.ι =
      (sectionZeroIdeal _ (B.f i l)).comap (U.ι ≫ j ≫ B.rowToBase) := by
  intro j U
  let K := (sectionZeroIdeal _ (projectiveCoordinate ℂ 2 l)).comap (j ≫ B.rowDirection)
  have hu : U = K.support.compl := by
    dsimp only [U, K]
    rw [compl_support_comap, ← lineSectionOpen_eq_support_compl, lineSectionOpen_projectiveCoordinate]
  have hK : K.comap U.ι = ⊤ := (comap_eq_top_iff K U.ι).mpr (by rw [← hu]; exact U.ι_preimage_self)
  rw [comap_comp, ← B.localRowIdeal_mul_coordinate V i l, comap_mul, hK,
    Scheme.IdealSheafData.mul_top]

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
