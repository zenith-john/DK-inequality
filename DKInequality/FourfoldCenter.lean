module

public import DKInequality.FourfoldIncidence
public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The center in the two affine image-line charts of the local fourfold. -/

@[expose] public section
noncomputable section

namespace DKInequality.LocalFourfold

open MvPolynomial AlgebraicGeometry CategoryTheory

variable (k : Type*) [CommRing k]

abbrev CenterChartRing := MvPolynomial (Fin 2) k

/-- In the chart s = 1, the center is given by u₃ = 0 and u₁ + t u₂ = 0. -/
def centerIdealS : Ideal (ImageChartRing k) :=
  Ideal.span {X 2, X 0 + X 3 * X 1}

def centerCoordinatesS : Fin 4 → CenterChartRing k :=
  ![-(X 1 * X 0), X 0, 0, X 1]

def centerToPolynomialS : ImageChartRing k ⧸ centerIdealS k →ₐ[k] CenterChartRing k :=
  Ideal.Quotient.liftₐ (centerIdealS k) (aeval (centerCoordinatesS k)) (by
    intro x hx
    have h : centerIdealS k ≤ RingHom.ker (aeval (centerCoordinatesS k)).toRingHom := by
      rw [centerIdealS, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · change aeval (centerCoordinatesS k) (X 2) = 0
        rw [aeval_X]
        rfl
      · change aeval (centerCoordinatesS k) (X 0 + X 3 * X 1) = 0
        simp only [map_add, map_mul, aeval_X]
        change -(X 1 * X 0) + X 1 * X 0 = (0 : CenterChartRing k)
        exact neg_add_cancel _
    exact show aeval (centerCoordinatesS k) x = 0 from h hx)

private theorem centerToPolynomialS_X (i : Fin 4) :
    centerToPolynomialS k (Ideal.Quotient.mkₐ k (centerIdealS k) (X i)) =
      centerCoordinatesS k i := by
  change ((centerToPolynomialS k).comp (Ideal.Quotient.mkₐ k (centerIdealS k))) (X i) = _
  rw [centerToPolynomialS, Ideal.Quotient.liftₐ_comp]
  exact aeval_X _ _

def polynomialToCenterS : CenterChartRing k →ₐ[k] ImageChartRing k ⧸ centerIdealS k :=
  aeval ![Ideal.Quotient.mkₐ k (centerIdealS k) (X 1),
    Ideal.Quotient.mkₐ k (centerIdealS k) (X 3)]

/-- The s = 1 center chart is an affine plane with coordinates u₂ and t. -/
def centerChartEquivS : (ImageChartRing k ⧸ centerIdealS k) ≃ₐ[k] CenterChartRing k :=
  AlgEquiv.ofAlgHom (centerToPolynomialS k) (polynomialToCenterS k)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      change centerToPolynomialS k (polynomialToCenterS k (X i)) = X i
      rw [polynomialToCenterS, aeval_X]
      fin_cases i
      · exact centerToPolynomialS_X k 1
      · exact centerToPolynomialS_X k 3)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change polynomialToCenterS k
        (centerToPolynomialS k (Ideal.Quotient.mkₐ k (centerIdealS k) (X i))) = _
      rw [centerToPolynomialS_X]
      fin_cases i
      · change polynomialToCenterS k (-(X 1 * X 0)) = _
        rw [map_neg, map_mul, polynomialToCenterS, aeval_X, aeval_X]
        have h : Ideal.Quotient.mkₐ k (centerIdealS k) (X 0 + X 3 * X 1) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem (I := centerIdealS k)).mpr (Ideal.subset_span (by simp))
        rw [map_add, map_mul] at h
        exact (eq_neg_of_add_eq_zero_left h).symm
      · exact aeval_X _ 0
      · change polynomialToCenterS k 0 = _
        rw [map_zero]
        exact ((Ideal.Quotient.eq_zero_iff_mem (I := centerIdealS k)).mpr
          (Ideal.subset_span (by simp))).symm
      · exact aeval_X _ 1)

/-- Over the center chart, the vertex ideal becomes the single fiber coordinate. -/
theorem center_chart_vertex_ideal_S :
    ((vertexIdeal k).map ((centerChartEquivS k).toAlgHom.comp
      ((Ideal.Quotient.mkₐ k (centerIdealS k)).comp (coneToImageChart k))).toRingHom) =
      Ideal.span ({X 0} : Set (CenterChartRing k)) := by
  change (vertexIdeal k).map ((centerChartEquivS k).toRingEquiv.toRingHom.comp
    ((Ideal.Quotient.mkₐ k (centerIdealS k)).toRingHom.comp (coneToImageChart k).toRingHom)) = _
  rw [← Ideal.map_map, ← Ideal.map_map,
    image_chart_vertex_ideal, Ideal.map_map, Ideal.map_span]
  let e := ((centerChartEquivS k).toAlgHom.comp
    (Ideal.Quotient.mkₐ k (centerIdealS k))).toRingHom
  change Ideal.span (e '' {X 0, X 1, X 2}) = _
  have he (i : Fin 4) : e (X i) = centerCoordinatesS k i := centerToPolynomialS_X k i
  simp only [Set.image_insert_eq, Set.image_singleton, he]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · change -(X 1 * X 0) ∈ _
      exact (Ideal.span ({X 0} : Set (CenterChartRing k))).neg_mem
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · change X 0 ∈ _
      exact Ideal.subset_span (by simp)
    · change 0 ∈ _
      exact Ideal.zero_mem _
  · apply Ideal.span_mono
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- In the chart t = 1, the center is given by u₃ = 0 and s u₁ + u₂ = 0. -/
def centerIdealT : Ideal (ImageChartRing k) :=
  Ideal.span {X 2, X 1 + X 3 * X 0}

def swapFiberCoordinates : ImageChartRing k ≃ₐ[k] ImageChartRing k :=
  renameEquiv k (Equiv.swap 0 1)

theorem centerIdeal_map_swap :
    (centerIdealS k).map (swapFiberCoordinates k).toRingEquiv.toRingHom = centerIdealT k := by
  have h (i : Fin 4) : swapFiberCoordinates k (X i) = X (Equiv.swap 0 1 i) := rename_X _ _
  change (centerIdealS k).map (swapFiberCoordinates k).toAlgHom.toRingHom = _
  rw [centerIdealS, centerIdealT, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {swapFiberCoordinates k (X 2), swapFiberCoordinates k (X 0 + X 3 * X 1)} = _
  rw [map_add, map_mul, h, h, h, h, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 4) ≠ 0 by decide) (by decide),
    Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide) (by decide)]

/-- The t = 1 center chart is an affine plane with coordinates u₁ and s. -/
def centerChartEquivT : (ImageChartRing k ⧸ centerIdealT k) ≃ₐ[k] CenterChartRing k :=
  (Ideal.quotientEquivAlg (centerIdealS k) (centerIdealT k) (swapFiberCoordinates k)
    (centerIdeal_map_swap k).symm).symm.trans (centerChartEquivS k)

/-- The vertex subscheme of the center chart is an effective Cartier divisor. -/
theorem center_chart_vertex_cartier [IsDomain k] :
    let Xc := Spec (CommRingCat.of (CenterChartRing k))
    (Scheme.IdealSheafData.ofIdealTop (X := Xc)
      ((Ideal.span ({X 0} : Set (CenterChartRing k))).map
        (Scheme.ΓSpecIso (CommRingCat.of (CenterChartRing k))).inv.hom)).IsEffectiveCartier := by
  have h : IsSMulRegular (CenterChartRing k) (X 0 : CenterChartRing k) :=
    fun _ _ hab ↦ mul_left_cancel₀ (X_ne_zero 0) hab
  simp only [Ideal.map_span, Set.image_singleton]
  have hCartier := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop
    (𝟙 (Spec (CommRingCat.of (CenterChartRing k)))) (Scheme.isSMulRegular_ΓSpecIso_inv h)
  rwa [Scheme.Hom.id_appTop] at hCartier

abbrev ImageOverlapRing := Localization.Away (X 3 : ImageChartRing k)

def overlapCoordinate (i : Fin 4) : ImageOverlapRing k :=
  algebraMap (ImageChartRing k) (ImageOverlapRing k) (X i)

def overlapInverse : ImageOverlapRing k :=
  IsLocalization.Away.invSelf (X 3 : ImageChartRing k)

private theorem overlap_mul_inv :
    overlapCoordinate k 3 * overlapInverse k = 1 :=
  IsLocalization.Away.mul_invSelf (S := ImageOverlapRing k) (X 3)

def overlapCoordinates : Fin 4 → ImageOverlapRing k :=
  ![overlapCoordinate k 3 * overlapCoordinate k 0,
    overlapCoordinate k 3 * overlapCoordinate k 1,
    overlapCoordinate k 3 * overlapCoordinate k 2, overlapInverse k]

/-- On the overlap, (s,t) = (1,t) and (s',t') = (t⁻¹,1) describe the same
line. The primed fiber coordinates are t times the unprimed coordinates. -/
def overlapTransition : ImageOverlapRing k →ₐ[k] ImageOverlapRing k :=
  IsLocalization.Away.liftAlgHom (X 3 : ImageChartRing k) (f := aeval (overlapCoordinates k))
    (by
      rw [aeval_X]
      change IsUnit (overlapInverse k)
      exact isUnit_iff_exists_inv.mpr
        ⟨overlapCoordinate k 3, (mul_comm _ _).trans (overlap_mul_inv k)⟩)

theorem overlapTransition_X (i : Fin 4) :
    overlapTransition k (overlapCoordinate k i) = overlapCoordinates k i := by
  rw [overlapTransition, IsLocalization.Away.liftAlgHom_apply, overlapCoordinate,
    IsLocalization.Away.lift_eq]
  exact aeval_X _ _

private theorem overlapTransition_inv :
    overlapTransition k (overlapInverse k) = overlapCoordinate k 3 := by
  have h := congrArg (overlapTransition k) (overlap_mul_inv k)
  rw [map_mul, map_one, overlapTransition_X] at h
  change overlapInverse k * overlapTransition k (overlapInverse k) = 1 at h
  have h' := congrArg (fun z : ImageOverlapRing k ↦ overlapCoordinate k 3 * z) h
  simpa only [← mul_assoc, overlap_mul_inv, one_mul, mul_one] using h'

theorem overlapTransition_comp_self :
    (overlapTransition k).comp (overlapTransition k) = AlgHom.id k _ := by
  have recover (i : Fin 4) (hi : overlapCoordinates k i =
      overlapCoordinate k 3 * overlapCoordinate k i) :
      overlapTransition k (overlapCoordinates k i) = overlapCoordinate k i := by
    rw [hi, map_mul, overlapTransition_X, overlapTransition_X, hi]
    change overlapInverse k * (overlapCoordinate k 3 * overlapCoordinate k i) = _
    rw [← mul_assoc, mul_comm (overlapInverse k), overlap_mul_inv, one_mul]
  apply IsLocalization.algHom_ext (Submonoid.powers (X 3 : ImageChartRing k))
  apply MvPolynomial.algHom_ext
  intro i
  change overlapTransition k (overlapTransition k (overlapCoordinate k i)) =
    overlapCoordinate k i
  rw [overlapTransition_X]
  fin_cases i
  · exact recover 0 rfl
  · exact recover 1 rfl
  · exact recover 2 rfl
  · exact overlapTransition_inv k

/-- The change of charts is involutive, with the opposite chart using the same formula. -/
def overlapEquiv : ImageOverlapRing k ≃ₐ[k] ImageOverlapRing k :=
  AlgEquiv.ofAlgHom (overlapTransition k) (overlapTransition k)
    (overlapTransition_comp_self k) (overlapTransition_comp_self k)

/-- The two equations for the center agree as ideals on the chart overlap. -/
theorem centerIdeal_overlap :
    ((centerIdealT k).map (algebraMap (ImageChartRing k) (ImageOverlapRing k))).map
      (overlapEquiv k).toRingEquiv.toRingHom =
      (centerIdealS k).map (algebraMap (ImageChartRing k) (ImageOverlapRing k)) := by
  let t := overlapCoordinate k 3
  let u := overlapCoordinate k 2
  let a := overlapCoordinate k 0 + t * overlapCoordinate k 1
  have hS : algebraMap (ImageChartRing k) (ImageOverlapRing k) (X 0 + X 3 * X 1) = a := by
    rw [map_add, map_mul]
    rfl
  have hT : overlapTransition k
      (algebraMap (ImageChartRing k) (ImageOverlapRing k) (X 1 + X 3 * X 0)) = a := by
    rw [map_add, map_mul]
    change overlapTransition k (overlapCoordinate k 1 + t * overlapCoordinate k 0) = _
    rw [map_add, map_mul, overlapTransition_X, overlapTransition_X, overlapTransition_X]
    change t * overlapCoordinate k 1 +
      overlapInverse k * (t * overlapCoordinate k 0) = a
    rw [← mul_assoc, mul_comm (overlapInverse k), overlap_mul_inv, one_mul]
    exact add_comm _ _
  rw [centerIdealS, centerIdealT]
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {overlapTransition k u,
    overlapTransition k (algebraMap (ImageChartRing k) (ImageOverlapRing k) (X 1 + X 3 * X 0))} =
      Ideal.span {u, algebraMap (ImageChartRing k) (ImageOverlapRing k) (X 0 + X 3 * X 1)}
  rw [hS, hT, show overlapTransition k u = t * u from overlapTransition_X k 2]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · have h : overlapInverse k * (t * u) ∈ Ideal.span ({t * u, a} : Set (ImageOverlapRing k)) :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      rwa [← mul_assoc, mul_comm (overlapInverse k), overlap_mul_inv, one_mul] at h
    · exact Ideal.subset_span (by simp)

/-- In the chart t = 1, the bottom row contains the fiber coordinates and the
top row is their product with the affine base coordinate. -/
def imageChartEntryT : Fin 6 → ImageChartRing k :=
  ![X 3 * X 0, X 3 * X 1, X 3 * X 2, X 0, X 1, X 2]

def coneToImageChartT : ConeRing k →ₐ[k] ImageChartRing k :=
  Ideal.Quotient.liftₐ (minors k) (aeval (imageChartEntryT k)) (by
    intro r hr
    have h : minors k ≤ RingHom.ker (aeval (imageChartEntryT k)).toRingHom := by
      rw [minors, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      all_goals change aeval (imageChartEntryT k) _ = 0
      all_goals simp only [map_sub, map_mul, aeval_X]
      · change (X 3 * X 0) * X 1 - (X 3 * X 1) * X 0 = (0 : ImageChartRing k)
        ring
      · change (X 3 * X 0) * X 2 - (X 3 * X 2) * X 0 = (0 : ImageChartRing k)
        ring
      · change (X 3 * X 1) * X 2 - (X 3 * X 2) * X 1 = (0 : ImageChartRing k)
        ring
    exact show aeval (imageChartEntryT k) r = 0 from h hr)

theorem coneToImageChartT_entry (i : Fin 6) :
    coneToImageChartT k (entry k i) = imageChartEntryT k i := by
  change ((coneToImageChartT k).comp (Ideal.Quotient.mkₐ k (minors k))) (X i) = _
  rw [coneToImageChartT, Ideal.Quotient.liftₐ_comp]
  exact aeval_X _ _

def imageChartToConeT : Spec (CommRingCat.of (ImageChartRing k)) ⟶ cone k :=
  Spec.map (CommRingCat.ofHom (coneToImageChartT k).toRingHom)

/-- The two incidence maps agree after the change of image-line chart. -/
theorem coneToImageChart_overlap :
    (overlapTransition k).comp
        ((Algebra.algHom k (ImageChartRing k) (ImageOverlapRing k)).comp (coneToImageChartT k)) =
      (Algebra.algHom k (ImageChartRing k) (ImageOverlapRing k)).comp (coneToImageChart k) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  let loc := algebraMap (ImageChartRing k) (ImageOverlapRing k)
  change overlapTransition k (loc (coneToImageChartT k (entry k i))) =
    loc (coneToImageChart k (entry k i))
  rw [coneToImageChartT_entry, coneToImageChart_entry]
  have recover (j : Fin 4) (hj : overlapCoordinates k j =
      overlapCoordinate k 3 * overlapCoordinate k j) :
      overlapTransition k (loc (X 3 * X j)) = loc (X j) := by
    rw [map_mul]
    change overlapTransition k (overlapCoordinate k 3 * overlapCoordinate k j) =
      overlapCoordinate k j
    rw [map_mul, overlapTransition_X, overlapTransition_X, hj]
    change overlapInverse k * (overlapCoordinate k 3 * overlapCoordinate k j) = _
    rw [← mul_assoc, mul_comm (overlapInverse k), overlap_mul_inv, one_mul]
  have rescale (j : Fin 4) (hj : overlapCoordinates k j =
      overlapCoordinate k 3 * overlapCoordinate k j) :
      overlapTransition k (loc (X j)) = loc (X 3 * X j) := by
    rw [map_mul]
    exact (overlapTransition_X k j).trans hj
  fin_cases i
  · exact recover 0 rfl
  · exact recover 1 rfl
  · exact recover 2 rfl
  · exact rescale 0 rfl
  · exact rescale 1 rfl
  · exact rescale 2 rfl

/-- The common open of the two affine centers, with its coordinate-ring identification. -/
def centerOverlapEquiv :
    (ImageOverlapRing k ⧸
      (centerIdealT k).map (algebraMap (ImageChartRing k) (ImageOverlapRing k))) ≃ₐ[k]
    (ImageOverlapRing k ⧸
      (centerIdealS k).map (algebraMap (ImageChartRing k) (ImageOverlapRing k))) :=
  Ideal.quotientEquivAlg _ _ (overlapEquiv k) (centerIdeal_overlap k).symm

/-- The two affine scheme maps to the cone coincide on the overlap. -/
theorem image_chart_overlap_over_cone :
    Spec.map (CommRingCat.ofHom (overlapTransition k).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ImageChartRing k) (ImageOverlapRing k))) ≫
        imageChartToConeT k =
      Spec.map (CommRingCat.ofHom (algebraMap (ImageChartRing k) (ImageOverlapRing k))) ≫
        imageChartToCone k := by
  have h := congrArg AlgHom.toRingHom (coneToImageChart_overlap k)
  change (overlapTransition k).toRingHom.comp
      ((algebraMap (ImageChartRing k) (ImageOverlapRing k)).comp (coneToImageChartT k).toRingHom) =
    (algebraMap (ImageChartRing k) (ImageOverlapRing k)).comp (coneToImageChart k).toRingHom at h
  change Spec.map (CommRingCat.ofHom (overlapTransition k).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ImageChartRing k) (ImageOverlapRing k))) ≫
        Spec.map (CommRingCat.ofHom (coneToImageChartT k).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap (ImageChartRing k) (ImageOverlapRing k))) ≫
        Spec.map (CommRingCat.ofHom (coneToImageChart k).toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

end DKInequality.LocalFourfold
