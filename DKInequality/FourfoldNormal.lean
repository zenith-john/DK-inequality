module

public import DKInequality.FourfoldCenter
public import TauCeti.RingTheory.MvPolynomial.RegularSequence
public import TauCeti.RingTheory.Regular.Cotangent
public import TauCeti.RingTheory.Regular.AssociatedGraded
import Mathlib.Tactic.FinCases

/-! Local conormal data for the center of the fourfold blowup. -/

open MvPolynomial RingTheory.Sequence

@[expose] public section
noncomputable section

namespace DKInequality.LocalFourfold

variable (k : Type*) [CommRing k]

def shearS (q : ImageChartRing k) : ImageChartRing k →ₐ[k] ImageChartRing k :=
  aeval ![X 0 + q, X 1, X 2, X 3]

theorem shearS_X (q : ImageChartRing k) (i : Fin 4) :
    shearS k q (X i) = ![X 0 + q, X 1, X 2, X 3] i := aeval_X _ _

theorem shearS_comp (p q : ImageChartRing k)
    (hp : shearS k p q = q) :
    (shearS k p).comp (shearS k q) = shearS k (p + q) := by
  apply MvPolynomial.algHom_ext
  intro i
  change shearS k p (shearS k q (X i)) = shearS k (p + q) (X i)
  rw [shearS_X, shearS_X]
  fin_cases i
  · change shearS k p (X 0 + q) = X 0 + (p + q)
    rw [map_add, hp, shearS_X]
    exact add_assoc _ _ _
  · exact shearS_X k p 1
  · exact shearS_X k p 2
  · exact shearS_X k p 3

theorem shearS_zero : shearS k 0 = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [shearS_X]
  fin_cases i
  · exact add_zero _
  · rfl
  · rfl
  · rfl

theorem shearS_base_product (q : ImageChartRing k) : shearS k q (X 3 * X 1) = X 3 * X 1 := by
  rw [map_mul, shearS_X, shearS_X]
  rfl

/-- In the first affine chart the equation u₁ + t u₂ replaces u₁ in a polynomial
coordinate system. -/
def centerCoordinatesAmbientS : ImageChartRing k ≃ₐ[k] ImageChartRing k :=
  AlgEquiv.ofAlgHom (shearS k (X 3 * X 1)) (shearS k (-(X 3 * X 1)))
    (by rw [shearS_comp k _ _ (by rw [map_neg, shearS_base_product]), add_neg_cancel, shearS_zero])
    (by rw [shearS_comp k _ _ (shearS_base_product k _), neg_add_cancel, shearS_zero])

def centerRelationsS : List (ImageChartRing k) := [X 2, X 0 + X 3 * X 1]

def centerRelationsT : List (ImageChartRing k) := [X 2, X 1 + X 3 * X 0]

theorem centerRelationsS_ideal : Ideal.ofList (centerRelationsS k) = centerIdealS k := by
  rw [centerIdealS, centerRelationsS, Ideal.ofList]
  congr 1
  ext p
  simp

theorem centerRelationsT_ideal : Ideal.ofList (centerRelationsT k) = centerIdealT k := by
  rw [centerIdealT, centerRelationsT, Ideal.ofList]
  congr 1
  ext p
  simp

theorem centerRelationsS_weaklyRegular :
    IsWeaklyRegular (ImageChartRing k) (centerRelationsS k) := by
  let e := centerCoordinatesAmbientS k
  let l : List (ImageChartRing k) := [X 2, X 0]
  have hl : IsWeaklyRegular (ImageChartRing k) l :=
    isWeaklyRegular_map_X (R := k) ([2, 0] : List (Fin 4)) (by decide)
  have h := (e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      fun a _ x ↦ map_mul e a x)) :
      IsWeaklyRegular (ImageChartRing k) l ↔ IsWeaklyRegular (ImageChartRing k) (l.map e)).mp hl
  have hl' : l.map e = centerRelationsS k := by
    change [shearS k (X 3 * X 1) (X 2), shearS k (X 3 * X 1) (X 0)] = _
    rw [shearS_X, shearS_X]
    rfl
  exact hl' ▸ h

theorem centerRelationsT_weaklyRegular :
    IsWeaklyRegular (ImageChartRing k) (centerRelationsT k) := by
  let e := swapFiberCoordinates k
  have h := (e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      fun a _ x ↦ map_mul e a x)) :
      IsWeaklyRegular (ImageChartRing k) (centerRelationsS k) ↔
        IsWeaklyRegular (ImageChartRing k) ((centerRelationsS k).map e)).mp
          (centerRelationsS_weaklyRegular k)
  have he (i : Fin 4) : e (X i) = X (Equiv.swap 0 1 i) := rename_X _ _
  have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have hh : (centerRelationsS k).map e = centerRelationsT k := by
    simp only [centerRelationsS, centerRelationsT, List.map_cons, List.map_nil, map_add, map_mul, he,
      Equiv.swap_apply_left, Equiv.swap_apply_right, h2, h3]
  exact hh ▸ h

/-- The two equations give a conormal basis on the first chart. -/
def centerConormalBasisS :
    Module.Basis (Fin (centerRelationsS k).length)
      (ImageChartRing k ⧸ Ideal.ofList (centerRelationsS k))
      (Ideal.ofList (centerRelationsS k)).Cotangent :=
  (centerRelationsS_weaklyRegular k).cotangentBasis

/-- The two equations give a conormal basis on the second chart. -/
def centerConormalBasisT :
    Module.Basis (Fin (centerRelationsT k).length)
      (ImageChartRing k ⧸ Ideal.ofList (centerRelationsT k))
      (Ideal.ofList (centerRelationsT k)).Cotangent :=
  (centerRelationsT_weaklyRegular k).cotangentBasis

/-- Polynomial presentation of the normal cone over the first center chart. -/
def centerAssociatedGradedS :
    MvPolynomial (Fin (centerRelationsS k).length) (ImageChartRing k ⧸ centerIdealS k)
      ≃ₐ[ImageChartRing k ⧸ centerIdealS k] (centerIdealS k).AssociatedGraded :=
  (centerRelationsS_weaklyRegular k).associatedGradedEquiv (centerRelationsS_ideal k)

/-- Polynomial presentation of the normal cone over the second center chart. -/
def centerAssociatedGradedT :
    MvPolynomial (Fin (centerRelationsT k).length) (ImageChartRing k ⧸ centerIdealT k)
      ≃ₐ[ImageChartRing k ⧸ centerIdealT k] (centerIdealT k).AssociatedGraded :=
  (centerRelationsT_weaklyRegular k).associatedGradedEquiv (centerRelationsT_ideal k)

theorem centerAssociatedGradedS_isHomogeneous (n : ℕ)
    (p : MvPolynomial (Fin (centerRelationsS k).length) (ImageChartRing k ⧸ centerIdealS k)) :
    p.IsHomogeneous n ↔ centerAssociatedGradedS k p ∈
      Set.range (DirectSum.of (centerIdealS k).GradedPiece n) :=
  (centerRelationsS_weaklyRegular k).isHomogeneous_iff_associatedGradedEquiv_mem_range
    (centerRelationsS_ideal k) n p

theorem centerAssociatedGradedT_isHomogeneous (n : ℕ)
    (p : MvPolynomial (Fin (centerRelationsT k).length) (ImageChartRing k ⧸ centerIdealT k)) :
    p.IsHomogeneous n ↔ centerAssociatedGradedT k p ∈
      Set.range (DirectSum.of (centerIdealT k).GradedPiece n) :=
  (centerRelationsT_weaklyRegular k).isHomogeneous_iff_associatedGradedEquiv_mem_range
    (centerRelationsT_ideal k) n p

abbrev centerIdealOnOverlap : Ideal (ImageOverlapRing k) :=
  (centerIdealS k).map (algebraMap (ImageChartRing k) (ImageOverlapRing k))

def chartSToOverlap : ImageChartRing k →ₐ[k] ImageOverlapRing k :=
  Algebra.algHom k _ _

def chartTToOverlap : ImageChartRing k →ₐ[k] ImageOverlapRing k :=
  (overlapTransition k).comp (chartSToOverlap k)

theorem chartS_ideal_le_comap : centerIdealS k ≤
    (centerIdealOnOverlap k).comap (chartSToOverlap k) :=
  Ideal.le_comap_map

theorem chartT_ideal_le_comap : centerIdealT k ≤
    (centerIdealOnOverlap k).comap (chartTToOverlap k) := by
  have h := centerIdeal_overlap k
  change ((centerIdealT k).map (chartSToOverlap k).toRingHom).map
    (overlapTransition k).toRingHom = _ at h
  rw [Ideal.map_map] at h
  exact Ideal.map_le_iff_le_comap.mp h.le

def conormalSOnOverlap : (centerIdealS k).Cotangent →ₗ[k] (centerIdealOnOverlap k).Cotangent :=
  Ideal.mapCotangent _ _ (chartSToOverlap k) (chartS_ideal_le_comap k)

def conormalTOnOverlap : (centerIdealT k).Cotangent →ₗ[k] (centerIdealOnOverlap k).Cotangent :=
  Ideal.mapCotangent _ _ (chartTToOverlap k) (chartT_ideal_le_comap k)

theorem chartT_thirdFiberOnOverlap :
    chartTToOverlap k (X 2) = overlapCoordinate k 3 * chartSToOverlap k (X 2) :=
  overlapTransition_X k 2

theorem chartT_linearEquationOnOverlap :
    chartTToOverlap k (X 1 + X 3 * X 0) = chartSToOverlap k (X 0 + X 3 * X 1) := by
  rw [map_add, map_mul, map_add, map_mul]
  change overlapTransition k (overlapCoordinate k 1) +
    overlapTransition k (overlapCoordinate k 3) * overlapTransition k (overlapCoordinate k 0) =
      overlapCoordinate k 0 + overlapCoordinate k 3 * overlapCoordinate k 1
  rw [overlapTransition_X, overlapTransition_X, overlapTransition_X]
  change overlapCoordinate k 3 * overlapCoordinate k 1 +
    overlapInverse k * (overlapCoordinate k 3 * overlapCoordinate k 0) = _
  have h : overlapCoordinate k 3 * overlapInverse k = 1 :=
    IsLocalization.Away.mul_invSelf (S := ImageOverlapRing k) (X 3 : ImageChartRing k)
  rw [← mul_assoc, mul_comm (overlapInverse k), h, one_mul, add_comm]

/-- On the overlap, the conormal generator given by the third fiber coordinate
transforms by the affine base coordinate. -/
theorem conormal_thirdFiber_transition :
    conormalTOnOverlap k ((centerIdealT k).toCotangent ⟨X 2, Ideal.subset_span (by simp)⟩) =
      overlapCoordinate k 3 • conormalSOnOverlap k
        ((centerIdealS k).toCotangent ⟨X 2, Ideal.subset_span (by simp)⟩) := by
  rw [conormalSOnOverlap, conormalTOnOverlap, Ideal.mapCotangent_toCotangent,
    Ideal.mapCotangent_toCotangent, ← map_smul]
  congr 1
  exact Subtype.ext (chartT_thirdFiberOnOverlap k)

/-- The conormal generator given by the linear incidence equation is invariant on
the overlap. -/
theorem conormal_linearEquation_transition :
    conormalTOnOverlap k
      ((centerIdealT k).toCotangent ⟨X 1 + X 3 * X 0, Ideal.subset_span (by simp)⟩) =
      conormalSOnOverlap k
        ((centerIdealS k).toCotangent ⟨X 0 + X 3 * X 1, Ideal.subset_span (by simp)⟩) := by
  rw [conormalSOnOverlap, conormalTOnOverlap, Ideal.mapCotangent_toCotangent,
    Ideal.mapCotangent_toCotangent]
  congr 1
  exact Subtype.ext (chartT_linearEquationOnOverlap k)

/-- On the center overlap the coordinate u₁ of the second chart becomes
−t²u₂ in the first chart. This is the degree-two transition for the zero section
inside the center. -/
theorem center_zeroSection_transition :
    Ideal.Quotient.mk (centerIdealOnOverlap k) (chartTToOverlap k (X 0)) =
      -(Ideal.Quotient.mk (centerIdealOnOverlap k) (overlapCoordinate k 3) ^ 2 *
        Ideal.Quotient.mk (centerIdealOnOverlap k) (chartSToOverlap k (X 1))) := by
  let q := Ideal.Quotient.mk (centerIdealOnOverlap k)
  have h : q (chartSToOverlap k (X 0 + X 3 * X 1)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := centerIdealOnOverlap k)).mpr
      (chartS_ideal_le_comap k (Ideal.subset_span (by simp)))
  change q ((chartSToOverlap k) (X 0 + X 3 * X 1)) = 0 at h
  rw [map_add, map_mul, map_add, map_mul] at h
  change q (chartSToOverlap k (X 0)) +
    q (overlapCoordinate k 3) * q (chartSToOverlap k (X 1)) = 0 at h
  have rel := eq_neg_of_add_eq_zero_left h
  change q (overlapTransition k (overlapCoordinate k 0)) = _
  rw [overlapTransition_X]
  change q (overlapCoordinate k 3 * chartSToOverlap k (X 0)) = _
  rw [map_mul, rel]
  change q (overlapCoordinate k 3) *
    -(q (overlapCoordinate k 3) * q (chartSToOverlap k (X 1))) =
    -(q (overlapCoordinate k 3) ^ 2 * q (chartSToOverlap k (X 1)))
  exact (mul_neg _ _).trans (congrArg Neg.neg ((mul_assoc _ _ _).symm.trans (by rw [pow_two])))

end DKInequality.LocalFourfold
