module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Affine equations for the rank-one locus where the upper-left pivot is invertible. -/

open MvPolynomial AlgebraicGeometry CategoryTheory

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {R : Type*} [CommRing R]

/-- A two-by-three matrix with invertible upper-left entry. -/
structure PivotMatrix (R : Type*) [CommRing R] where
  pivot : Rˣ
  upperMiddle : R
  upperRight : R
  lowerLeft : R
  lowerMiddle : R
  lowerRight : R

namespace PivotMatrix

variable (M : PivotMatrix R)

def determinantIdeal : Ideal R :=
  Ideal.span {(M.pivot : R) * M.lowerMiddle - M.upperMiddle * M.lowerLeft,
    (M.pivot : R) * M.lowerRight - M.upperRight * M.lowerLeft,
    M.upperMiddle * M.lowerRight - M.upperRight * M.lowerMiddle}

def imageGraphIdeal : Ideal (MvPolynomial Unit R) :=
  Ideal.span {C M.lowerLeft - C (M.pivot : R) * X (),
    C M.lowerMiddle - C M.upperMiddle * X (),
    C M.lowerRight - C M.upperRight * X ()}

def rowGraphIdeal : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {C M.upperMiddle - C (M.pivot : R) * X 0,
    C M.upperRight - C (M.pivot : R) * X 1,
    C M.lowerMiddle - C M.lowerLeft * X 0,
    C M.lowerRight - C M.lowerLeft * X 1}

abbrev DeterminantalRing := R ⧸ M.determinantIdeal

abbrev ImageGraphRing := MvPolynomial Unit R ⧸ M.imageGraphIdeal

abbrev RowGraphRing := MvPolynomial (Fin 2) R ⧸ M.rowGraphIdeal

theorem det_lowerMiddle : algebraMap R M.DeterminantalRing (M.pivot : R) *
    algebraMap R M.DeterminantalRing M.lowerMiddle =
      algebraMap R M.DeterminantalRing M.upperMiddle * algebraMap R M.DeterminantalRing M.lowerLeft := by
  have h : Ideal.Quotient.mk M.determinantIdeal
      ((M.pivot : R) * M.lowerMiddle - M.upperMiddle * M.lowerLeft) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simp only [map_sub, map_mul, sub_eq_zero] at h
  exact h

theorem det_lowerRight : algebraMap R M.DeterminantalRing (M.pivot : R) *
    algebraMap R M.DeterminantalRing M.lowerRight =
      algebraMap R M.DeterminantalRing M.upperRight * algebraMap R M.DeterminantalRing M.lowerLeft := by
  have h : Ideal.Quotient.mk M.determinantIdeal
      ((M.pivot : R) * M.lowerRight - M.upperRight * M.lowerLeft) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simp only [map_sub, map_mul, sub_eq_zero] at h
  exact h

theorem pivot_mul_inv {S : Type*} [CommRing S] [Algebra R S] :
    algebraMap R S (M.pivot : R) * algebraMap R S (↑M.pivot⁻¹ : R) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

def pivotRatio {S : Type*} [CommRing S] [Algebra R S] (v : R) : S :=
  algebraMap R S (↑M.pivot⁻¹ : R) * algebraMap R S v

theorem pivot_mul_ratio {S : Type*} [CommRing S] [Algebra R S] (v : R) :
    algebraMap R S (M.pivot : R) * M.pivotRatio (S := S) v = algebraMap R S v := by
  rw [pivotRatio, ← mul_assoc, M.pivot_mul_inv, one_mul]

theorem equation_from_pivot {S : Type*} [CommRing S] [Algebra R S] {v w z : R}
    (h : algebraMap R S (M.pivot : R) * algebraMap R S z =
      algebraMap R S v * algebraMap R S w) :
    algebraMap R S z = algebraMap R S v * M.pivotRatio (S := S) w := by
  calc
    algebraMap R S z =
      algebraMap R S (↑M.pivot⁻¹ : R) * (algebraMap R S (M.pivot : R) * algebraMap R S z) := by
        rw [← mul_assoc, mul_comm _ (algebraMap R S (M.pivot : R)), M.pivot_mul_inv, one_mul]
    _ = _ := by rw [h, pivotRatio]; ring

private theorem detIdeal_le_of_factorization {S : Type*} [CommRing S] [Algebra R S] {t : S}
    (hl : algebraMap R S M.lowerLeft = algebraMap R S (M.pivot : R) * t)
    (hm : algebraMap R S M.lowerMiddle = algebraMap R S M.upperMiddle * t)
    (hr : algebraMap R S M.lowerRight = algebraMap R S M.upperRight * t) :
    M.determinantIdeal ≤ RingHom.ker (algebraMap R S) := by
  rw [determinantIdeal, Ideal.span_le]
  intro r hrmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrmem
  rcases hrmem with rfl | rfl | rfl
  all_goals change algebraMap R S _ = 0
  all_goals rw [map_sub, map_mul, map_mul]
  · rw [hl, hm]; ring
  · rw [hl, hr]; ring
  · rw [hm, hr]; ring

def imageCoordinate : M.ImageGraphRing := Ideal.Quotient.mk M.imageGraphIdeal (X ())

theorem imageGraph_equations :
    algebraMap R M.ImageGraphRing M.lowerLeft = algebraMap R M.ImageGraphRing (M.pivot : R) * M.imageCoordinate ∧
    algebraMap R M.ImageGraphRing M.lowerMiddle = algebraMap R M.ImageGraphRing M.upperMiddle * M.imageCoordinate ∧
    algebraMap R M.ImageGraphRing M.lowerRight = algebraMap R M.ImageGraphRing M.upperRight * M.imageCoordinate := by
  have eq (v w : R) (h : C v - C w * X () ∈ M.imageGraphIdeal) :
      algebraMap R M.ImageGraphRing v = algebraMap R M.ImageGraphRing w * M.imageCoordinate := by
    have h' := (Ideal.Quotient.eq_zero_iff_mem (I := M.imageGraphIdeal)).mpr h
    simp only [map_sub, map_mul, sub_eq_zero] at h'
    exact h'
  exact ⟨eq _ _ (Ideal.subset_span (by simp)), eq _ _ (Ideal.subset_span (by simp)),
    eq _ _ (Ideal.subset_span (by simp))⟩

def imageToDet : M.ImageGraphRing →ₐ[R] M.DeterminantalRing :=
  Ideal.Quotient.liftₐ M.imageGraphIdeal (aeval fun _ ↦ M.pivotRatio M.lowerLeft) (by
    intro p hp
    have h : M.imageGraphIdeal ≤ RingHom.ker (aeval fun _ : Unit ↦
        M.pivotRatio (S := M.DeterminantalRing) M.lowerLeft).toRingHom := by
      rw [imageGraphIdeal, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      all_goals change aeval (fun _ : Unit ↦ M.pivotRatio (S := M.DeterminantalRing) M.lowerLeft) _ = 0
      all_goals simp only [map_sub, map_mul, aeval_C, aeval_X, sub_eq_zero]
      · exact (M.pivot_mul_ratio _).symm
      · exact M.equation_from_pivot M.det_lowerMiddle
      · exact M.equation_from_pivot M.det_lowerRight
    exact show aeval (fun _ : Unit ↦ M.pivotRatio (S := M.DeterminantalRing) M.lowerLeft) p = 0 from h hp)

def detToImage : M.DeterminantalRing →ₐ[R] M.ImageGraphRing :=
  Ideal.Quotient.liftₐ M.determinantIdeal (Algebra.ofId R M.ImageGraphRing) (by
    intro x hx
    exact show algebraMap R M.ImageGraphRing x = 0 from
      M.detIdeal_le_of_factorization M.imageGraph_equations.1 M.imageGraph_equations.2.1
        M.imageGraph_equations.2.2 hx)

theorem imageToDet_coordinate : M.imageToDet M.imageCoordinate = M.pivotRatio M.lowerLeft := by
  change (M.imageToDet.comp (Ideal.Quotient.mkₐ R M.imageGraphIdeal)) (X ()) = _
  rw [imageToDet, Ideal.Quotient.liftₐ_comp]
  exact aeval_X _ _

theorem detToImage_ratio : M.detToImage (M.pivotRatio M.lowerLeft) = M.imageCoordinate := by
  rw [pivotRatio, map_mul, AlgHom.commutes, AlgHom.commutes, M.imageGraph_equations.1,
    ← mul_assoc, mul_comm _ (algebraMap R M.ImageGraphRing (M.pivot : R)), M.pivot_mul_inv, one_mul]

/-- The first image chart has exactly the determinantal coordinate ring where
the pivot is a unit. -/
def imageGraphEquiv : M.ImageGraphRing ≃ₐ[R] M.DeterminantalRing :=
  AlgEquiv.ofAlgHom M.imageToDet M.detToImage
    (by
      apply Ideal.Quotient.algHom_ext
      ext)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      cases i
      change M.detToImage (M.imageToDet M.imageCoordinate) = M.imageCoordinate
      rw [M.imageToDet_coordinate, M.detToImage_ratio])

def rowCoordinate (i : Fin 2) : M.RowGraphRing := Ideal.Quotient.mk M.rowGraphIdeal (X i)

theorem rowGraph_equations :
    algebraMap R M.RowGraphRing M.upperMiddle = algebraMap R M.RowGraphRing (M.pivot : R) * M.rowCoordinate 0 ∧
    algebraMap R M.RowGraphRing M.upperRight = algebraMap R M.RowGraphRing (M.pivot : R) * M.rowCoordinate 1 ∧
    algebraMap R M.RowGraphRing M.lowerMiddle = algebraMap R M.RowGraphRing M.lowerLeft * M.rowCoordinate 0 ∧
    algebraMap R M.RowGraphRing M.lowerRight = algebraMap R M.RowGraphRing M.lowerLeft * M.rowCoordinate 1 := by
  have eq (v w : R) (i : Fin 2) (h : C v - C w * X i ∈ M.rowGraphIdeal) :
      algebraMap R M.RowGraphRing v = algebraMap R M.RowGraphRing w * M.rowCoordinate i := by
    have h' := (Ideal.Quotient.eq_zero_iff_mem (I := M.rowGraphIdeal)).mpr h
    simp only [map_sub, map_mul, sub_eq_zero] at h'
    exact h'
  exact ⟨eq _ _ _ (Ideal.subset_span (by simp)), eq _ _ _ (Ideal.subset_span (by simp)),
    eq _ _ _ (Ideal.subset_span (by simp)), eq _ _ _ (Ideal.subset_span (by simp))⟩

def rowRatioValue : Fin 2 → R := ![M.upperMiddle, M.upperRight]

def rowToDet : M.RowGraphRing →ₐ[R] M.DeterminantalRing :=
  Ideal.Quotient.liftₐ M.rowGraphIdeal (aeval fun i ↦ M.pivotRatio (M.rowRatioValue i)) (by
    intro p hp
    let c : Fin 2 → M.DeterminantalRing := fun i ↦ M.pivotRatio (M.rowRatioValue i)
    have h : M.rowGraphIdeal ≤ RingHom.ker (aeval c).toRingHom := by
      rw [rowGraphIdeal, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals change aeval c _ = 0
      all_goals simp only [map_sub, map_mul, aeval_C, aeval_X, sub_eq_zero]
      · exact (M.pivot_mul_ratio _).symm
      · exact (M.pivot_mul_ratio _).symm
      · exact M.equation_from_pivot ((M.det_lowerMiddle).trans (mul_comm _ _))
      · exact M.equation_from_pivot ((M.det_lowerRight).trans (mul_comm _ _))
    exact show aeval c p = 0 from h hp)

def detToRow : M.DeterminantalRing →ₐ[R] M.RowGraphRing :=
  Ideal.Quotient.liftₐ M.determinantIdeal (Algebra.ofId R M.RowGraphRing) (by
    intro x hx
    have h : M.determinantIdeal ≤ RingHom.ker (algebraMap R M.RowGraphRing) := by
      rw [determinantIdeal, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      all_goals change algebraMap R M.RowGraphRing _ = 0
      all_goals rw [map_sub, map_mul, map_mul]
      · rw [M.rowGraph_equations.1, M.rowGraph_equations.2.2.1]; ring
      · rw [M.rowGraph_equations.2.1, M.rowGraph_equations.2.2.2]; ring
      · rw [M.rowGraph_equations.1, M.rowGraph_equations.2.1,
          M.rowGraph_equations.2.2.1, M.rowGraph_equations.2.2.2]; ring
    exact show algebraMap R M.RowGraphRing x = 0 from h hx)

theorem rowToDet_coordinate (i : Fin 2) :
    M.rowToDet (M.rowCoordinate i) = M.pivotRatio (M.rowRatioValue i) := by
  change (M.rowToDet.comp (Ideal.Quotient.mkₐ R M.rowGraphIdeal)) (X i) = _
  rw [rowToDet, Ideal.Quotient.liftₐ_comp]
  exact aeval_X _ _

theorem detToRow_ratio (i : Fin 2) :
    M.detToRow (M.pivotRatio (M.rowRatioValue i)) = M.rowCoordinate i := by
  have h : algebraMap R M.RowGraphRing (M.rowRatioValue i) =
      algebraMap R M.RowGraphRing (M.pivot : R) * M.rowCoordinate i := by
    fin_cases i
    · exact M.rowGraph_equations.1
    · exact M.rowGraph_equations.2.1
  rw [pivotRatio, map_mul, AlgHom.commutes, AlgHom.commutes, h,
    ← mul_assoc, mul_comm _ (algebraMap R M.RowGraphRing (M.pivot : R)), M.pivot_mul_inv, one_mul]

/-- The first row chart also has exactly the determinantal coordinate ring where
the pivot is a unit. -/
def rowGraphEquiv : M.RowGraphRing ≃ₐ[R] M.DeterminantalRing :=
  AlgEquiv.ofAlgHom M.rowToDet M.detToRow
    (by
      apply Ideal.Quotient.algHom_ext
      ext)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change M.detToRow (M.rowToDet (M.rowCoordinate i)) = M.rowCoordinate i
      rw [M.rowToDet_coordinate, M.detToRow_ratio])

/-- The image incidence chart and determinantal locus are isomorphic as schemes. -/
def imageGraphSchemeIso :
    Spec (CommRingCat.of M.ImageGraphRing) ≅ Spec (CommRingCat.of M.DeterminantalRing) :=
  Scheme.Spec.mapIso M.imageGraphEquiv.toRingEquiv.toCommRingCatIso.symm.op

/-- The row incidence chart and determinantal locus are isomorphic as schemes. -/
def rowGraphSchemeIso :
    Spec (CommRingCat.of M.RowGraphRing) ≅ Spec (CommRingCat.of M.DeterminantalRing) :=
  Scheme.Spec.mapIso M.rowGraphEquiv.toRingEquiv.toCommRingCatIso.symm.op

theorem imageGraphSchemeIso_over_base :
    M.imageGraphSchemeIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R M.DeterminantalRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap R M.ImageGraphRing)) := by
  have h : M.detToImage.toRingHom.comp (algebraMap R M.DeterminantalRing) =
      algebraMap R M.ImageGraphRing := RingHom.ext fun r ↦ M.detToImage.commutes r
  change Spec.map (CommRingCat.ofHom M.detToImage.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem rowGraphSchemeIso_over_base :
    M.rowGraphSchemeIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R M.DeterminantalRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap R M.RowGraphRing)) := by
  have h : M.detToRow.toRingHom.comp (algebraMap R M.DeterminantalRing) =
      algebraMap R M.RowGraphRing := RingHom.ext fun r ↦ M.detToRow.commutes r
  change Spec.map (CommRingCat.ofHom M.detToRow.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- In the first row chart the other two row-line minors follow from the four
equations involving the first projective coordinate. -/
theorem rowGraph_remaining_minors :
    algebraMap R M.RowGraphRing M.upperMiddle * M.rowCoordinate 1 =
      algebraMap R M.RowGraphRing M.upperRight * M.rowCoordinate 0 ∧
    algebraMap R M.RowGraphRing M.lowerMiddle * M.rowCoordinate 1 =
      algebraMap R M.RowGraphRing M.lowerRight * M.rowCoordinate 0 := by
  constructor
  · rw [M.rowGraph_equations.1, M.rowGraph_equations.2.1]
    ring
  · rw [M.rowGraph_equations.2.2.1, M.rowGraph_equations.2.2.2]
    ring

/-- In the first projective row chart, all six incidence minors generate the
same ideal as the four equations involving the first coordinate. -/
theorem rowGraphIdeal_all_minors :
    M.rowGraphIdeal = Ideal.span ({C M.upperMiddle - C (M.pivot : R) * X 0,
      C M.upperRight - C (M.pivot : R) * X 1,
      C M.lowerMiddle - C M.lowerLeft * X 0,
      C M.lowerRight - C M.lowerLeft * X 1,
      C M.upperMiddle * X 1 - C M.upperRight * X 0,
      C M.lowerMiddle * X 1 - C M.lowerRight * X 0} :
        Set (MvPolynomial (Fin 2) R)) := by
  apply le_antisymm
  · rw [rowGraphIdeal]
    apply Ideal.span_mono
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  · rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · apply (Ideal.Quotient.eq_zero_iff_mem (I := M.rowGraphIdeal)).mp
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact M.rowGraph_remaining_minors.1
    · apply (Ideal.Quotient.eq_zero_iff_mem (I := M.rowGraphIdeal)).mp
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact M.rowGraph_remaining_minors.2

private theorem isUnit_of_span_eq_top_of_dvd {S : Type*} [CommRing S] (s : S)
    {v : Set S} (hv : Ideal.span v = ⊤) (hs : ∀ a ∈ v, s ∣ a) : IsUnit s := by
  have hle : Ideal.span v ≤ Ideal.span {s} :=
    Ideal.span_le.mpr fun a ha ↦ Ideal.mem_span_singleton.mpr (hs a ha)
  have hone : (1 : S) ∈ Ideal.span {s} := hle (by rw [hv]; trivial)
  exact isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp hone)

private theorem dvd_of_pivot_relation {S : Type*} [CommRing S] [Algebra R S]
    {s t : S} {c : R} (h : algebraMap R S (M.pivot : R) * t = algebraMap R S c * s) :
    s ∣ t := by
  refine ⟨M.pivotRatio c, ?_⟩
  calc
    t = algebraMap R S (↑M.pivot⁻¹ : R) *
        (algebraMap R S (M.pivot : R) * t) := by
      rw [← mul_assoc, mul_comm _ (algebraMap R S (M.pivot : R)), M.pivot_mul_inv, one_mul]
    _ = _ := by rw [h, pivotRatio]; ring

/-- A unimodular image-line coordinate tuple satisfying the pivot equation
lies in the first projective chart. -/
theorem imageLine_first_coordinate_unit {S : Type*} [CommRing S] [Algebra R S] {s t : S}
    (hspan : Ideal.span ({s, t} : Set S) = ⊤)
    (h : algebraMap R S (M.pivot : R) * t = algebraMap R S M.lowerLeft * s) :
    IsUnit s := by
  apply isUnit_of_span_eq_top_of_dvd s hspan
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · exact dvd_rfl
  · exact M.dvd_of_pivot_relation h

/-- A unimodular row-line coordinate tuple satisfying the pivot row equations
also lies in the first projective chart. -/
theorem rowLine_first_coordinate_unit {S : Type*} [CommRing S] [Algebra R S] {s t w : S}
    (hspan : Ideal.span ({s, t, w} : Set S) = ⊤)
    (ht : algebraMap R S (M.pivot : R) * t = algebraMap R S M.upperMiddle * s)
    (hw : algebraMap R S (M.pivot : R) * w = algebraMap R S M.upperRight * s) :
    IsUnit s := by
  apply isUnit_of_span_eq_top_of_dvd s hspan
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · exact dvd_rfl
  · exact M.dvd_of_pivot_relation ht
  · exact M.dvd_of_pivot_relation hw

end PivotMatrix
end DKInequality.ProjectiveFourfold
