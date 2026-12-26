module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The affine determinantal cone in the local fourfold construction. -/

@[expose] public section
noncomputable section

namespace DKInequality.LocalFourfold

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- The coordinates of the two rows are numbered consecutively. -/
def minors : Ideal (MvPolynomial (Fin 6) k) :=
  Ideal.span {X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3, X 1 * X 5 - X 2 * X 4}

abbrev ConeRing := MvPolynomial (Fin 6) k ⧸ minors k

def entry (i : Fin 6) : ConeRing k := Ideal.Quotient.mk (minors k) (X i)

theorem pivot_relation_four :
    entry k 0 * entry k 4 = entry k 1 * entry k 3 := by
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := minors k)).mpr
    (Ideal.subset_span (by simp : X 0 * X 4 - X 1 * X 3 ∈
      ({X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3, X 1 * X 5 - X 2 * X 4} :
        Set (MvPolynomial (Fin 6) k))))
  exact sub_eq_zero.mp (by simpa only [map_sub, map_mul, entry] using h)

theorem pivot_relation_five :
    entry k 0 * entry k 5 = entry k 2 * entry k 3 := by
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := minors k)).mpr
    (Ideal.subset_span (by simp : X 0 * X 5 - X 2 * X 3 ∈
      ({X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 2 * X 3, X 1 * X 5 - X 2 * X 4} :
        Set (MvPolynomial (Fin 6) k))))
  exact sub_eq_zero.mp (by simpa only [map_sub, map_mul, entry] using h)

abbrev PivotRing := Localization.Away (entry k 0)
abbrev ChartRing := Localization.Away (X 0 : MvPolynomial (Fin 4) k)

def chartCoordinate (i : Fin 4) : ChartRing k :=
  algebraMap (MvPolynomial (Fin 4) k) (ChartRing k) (X i)

noncomputable def chartEntry : Fin 6 → ChartRing k :=
  ![chartCoordinate k 0, chartCoordinate k 1, chartCoordinate k 2, chartCoordinate k 3,
    IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 4) k) *
      (chartCoordinate k 1 * chartCoordinate k 3),
    IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 4) k) *
      (chartCoordinate k 2 * chartCoordinate k 3)]

private theorem chartCoordinate_zero_mul_inv :
    chartCoordinate k 0 * IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 4) k) =
      (1 : ChartRing k) :=
  IsLocalization.Away.mul_invSelf (S := ChartRing k) (X 0)

noncomputable def coneToChart : ConeRing k →ₐ[k] ChartRing k :=
  Ideal.Quotient.liftₐ (minors k) (aeval (chartEntry k)) (by
    intro p hp
    have h : minors k ≤ RingHom.ker (aeval (chartEntry k)).toRingHom := by
      rw [minors, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      all_goals change aeval (chartEntry k) _ = 0
      all_goals simp only [map_sub, map_mul, aeval_X]
      · change chartCoordinate k 0 * (_ * (chartCoordinate k 1 * chartCoordinate k 3)) -
          chartCoordinate k 1 * chartCoordinate k 3 = 0
        rw [← mul_assoc, chartCoordinate_zero_mul_inv, one_mul, sub_self]
      · change chartCoordinate k 0 * (_ * (chartCoordinate k 2 * chartCoordinate k 3)) -
          chartCoordinate k 2 * chartCoordinate k 3 = 0
        rw [← mul_assoc, chartCoordinate_zero_mul_inv, one_mul, sub_self]
      · change chartCoordinate k 1 * (_ * (chartCoordinate k 2 * chartCoordinate k 3)) -
          chartCoordinate k 2 * (_ * (chartCoordinate k 1 * chartCoordinate k 3)) = 0
        ring
    exact h hp)

@[simp] theorem coneToChart_entry (i : Fin 6) : coneToChart k (entry k i) = chartEntry k i := by
  change ((coneToChart k).comp (Ideal.Quotient.mkₐ k (minors k))) (X i) = _
  rw [coneToChart, Ideal.Quotient.liftₐ_comp]
  exact aeval_X _ _

noncomputable def pivotToChart : PivotRing k →ₐ[k] ChartRing k :=
  IsLocalization.Away.liftAlgHom (entry k 0) (f := coneToChart k) (by
    rw [coneToChart_entry]
    exact IsLocalization.Away.algebraMap_isUnit (S := ChartRing k) (X 0))

noncomputable def chartToPivot : ChartRing k →ₐ[k] PivotRing k :=
  IsLocalization.Away.liftAlgHom (X 0 : MvPolynomial (Fin 4) k)
    (f := aeval fun i => algebraMap (ConeRing k) (PivotRing k) (entry k (i.castLE (by decide))))
    (by rw [aeval_X]
        exact IsLocalization.Away.algebraMap_isUnit (S := PivotRing k) (entry k 0))

def pivotEntry (i : Fin 6) : PivotRing k := algebraMap (ConeRing k) (PivotRing k) (entry k i)

@[simp] theorem pivotToChart_entry (i : Fin 6) :
    pivotToChart k (pivotEntry k i) = chartEntry k i := by
  rw [pivotToChart, IsLocalization.Away.liftAlgHom_apply, pivotEntry,
    IsLocalization.Away.lift_eq]
  exact coneToChart_entry k i

@[simp] theorem chartToPivot_coordinate (i : Fin 4) :
    chartToPivot k (chartCoordinate k i) = pivotEntry k (i.castLE (by decide)) := by
  rw [chartToPivot, IsLocalization.Away.liftAlgHom_apply, chartCoordinate,
    IsLocalization.Away.lift_eq]
  exact aeval_X _ _

private theorem chartToPivot_entry (i : Fin 6) :
    chartToPivot k (chartEntry k i) = pivotEntry k i := by
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := PivotRing k) (entry k 0)
  have hcancel {x y : PivotRing k} (h : pivotEntry k 0 * x = pivotEntry k 0 * y) : x = y := by
    obtain ⟨u, hu⟩ := hunit
    change (↑u : PivotRing k) = pivotEntry k 0 at hu
    rw [← hu] at h
    have h' := congrArg (fun z : PivotRing k => (↑u⁻¹ : PivotRing k) * z) h
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h'
  have hinv : pivotEntry k 0 * chartToPivot k
      (IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 4) k)) = 1 := by
    have h := congrArg (chartToPivot k) (chartCoordinate_zero_mul_inv k)
    rw [map_mul, map_one, chartToPivot_coordinate] at h
    exact h
  fin_cases i
  · exact chartToPivot_coordinate k 0
  · exact chartToPivot_coordinate k 1
  · exact chartToPivot_coordinate k 2
  · exact chartToPivot_coordinate k 3
  · apply hcancel
    change _ * chartToPivot k (_ * (chartCoordinate k 1 * chartCoordinate k 3)) = _
    rw [map_mul, map_mul, chartToPivot_coordinate, chartToPivot_coordinate, ← mul_assoc, hinv, one_mul]
    have h := congrArg (algebraMap (ConeRing k) (PivotRing k)) (pivot_relation_four k).symm
    rw [map_mul, map_mul] at h
    exact h
  · apply hcancel
    change _ * chartToPivot k (_ * (chartCoordinate k 2 * chartCoordinate k 3)) = _
    rw [map_mul, map_mul, chartToPivot_coordinate, chartToPivot_coordinate, ← mul_assoc, hinv, one_mul]
    have h := congrArg (algebraMap (ConeRing k) (PivotRing k)) (pivot_relation_five k).symm
    rw [map_mul, map_mul] at h
    exact h

/-- Inverting the upper left entry leaves that entry and three other independent
coordinates. The last two entries are determined by the two minors involving the pivot. -/
noncomputable def pivotChartEquiv : PivotRing k ≃ₐ[k] ChartRing k :=
  AlgEquiv.ofAlgHom (pivotToChart k) (chartToPivot k)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 4) k))
      apply MvPolynomial.algHom_ext
      intro i
      change pivotToChart k (chartToPivot k (chartCoordinate k i)) = chartCoordinate k i
      rw [chartToPivot_coordinate, pivotToChart_entry]
      fin_cases i <;> rfl)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (entry k 0))
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change chartToPivot k (pivotToChart k (pivotEntry k i)) = pivotEntry k i
      rw [pivotToChart_entry, chartToPivot_entry])

abbrev ImageChartRing := MvPolynomial (Fin 4) k

/-- In the chart where an image line is generated by `(1,t)`, the coordinates are
`(u₁,u₂,u₃,t)` and the rows are `(u₁,u₂,u₃)` and `t(u₁,u₂,u₃)`. -/
def imageChartEntry : Fin 6 → ImageChartRing k :=
  ![X 0, X 1, X 2, X 3 * X 0, X 3 * X 1, X 3 * X 2]

/-- Pullback of functions under the incidence morphism on the chart `s = 1`. -/
def coneToImageChart : ConeRing k →ₐ[k] ImageChartRing k :=
  Ideal.Quotient.liftₐ (minors k) (aeval (imageChartEntry k)) (by
    intro p hp
    have h : minors k ≤ RingHom.ker (aeval (imageChartEntry k)).toRingHom := by
      rw [minors, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      all_goals change aeval (imageChartEntry k) _ = 0
      all_goals simp only [map_sub, map_mul, aeval_X]
      · change X 0 * (X 3 * X 1) - X 1 * (X 3 * X 0) = (0 : ImageChartRing k)
        ring
      · change X 0 * (X 3 * X 2) - X 2 * (X 3 * X 0) = (0 : ImageChartRing k)
        ring
      · change X 1 * (X 3 * X 2) - X 2 * (X 3 * X 1) = (0 : ImageChartRing k)
        ring
    exact h hp)

@[simp] theorem coneToImageChart_entry (i : Fin 6) :
    coneToImageChart k (entry k i) = imageChartEntry k i := by
  change ((coneToImageChart k).comp (Ideal.Quotient.mkₐ k (minors k))) (X i) = _
  rw [coneToImageChart, Ideal.Quotient.liftₐ_comp]
  exact aeval_X _ _

/-- The ideal cutting out the zero matrix in the determinantal cone. -/
def vertexIdeal : Ideal (ConeRing k) := Ideal.span (Set.range (entry k))

/-- Scheme-theoretically, the fiber over the zero matrix on this chart is cut out
by the three fiber coordinates. -/
theorem image_chart_vertex_ideal :
    (vertexIdeal k).map (coneToImageChart k).toRingHom =
      Ideal.span ({X 0, X 1, X 2} : Set (ImageChartRing k)) := by
  rw [vertexIdeal, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change (coneToImageChart k) (entry k i) ∈ _
    rw [coneToImageChart_entry]
    fin_cases i
    · change X 0 ∈ _
      exact Ideal.subset_span (by simp)
    · change X 1 ∈ _
      exact Ideal.subset_span (by simp)
    · change X 2 ∈ _
      exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨0, coneToImageChart_entry k 0⟩
    · exact Ideal.subset_span ⟨1, coneToImageChart_entry k 1⟩
    · exact Ideal.subset_span ⟨2, coneToImageChart_entry k 2⟩

/-- Localize the image-line chart map where the first entry is invertible. -/
def pivotToImageChart : PivotRing k →ₐ[k] ChartRing k :=
  IsLocalization.Away.liftAlgHom (entry k 0)
    (f := (Algebra.algHom k (ImageChartRing k) (ChartRing k)).comp (coneToImageChart k))
    (by
      change IsUnit (algebraMap (ImageChartRing k) (ChartRing k)
        ((coneToImageChart k) (entry k 0)))
      rw [coneToImageChart_entry]
      exact IsLocalization.Away.algebraMap_isUnit (S := ChartRing k) (X 0))

private theorem pivotToImageChart_entry (i : Fin 6) :
    pivotToImageChart k (pivotEntry k i) =
      algebraMap (ImageChartRing k) (ChartRing k) (imageChartEntry k i) := by
  rw [pivotToImageChart, pivotEntry, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  change algebraMap (ImageChartRing k) (ChartRing k) ((coneToImageChart k) (entry k i)) = _
  rw [coneToImageChart_entry]

/-- The row ratio on the cone chart is the lower-left entry divided by the pivot. -/
def imageRatio : PivotRing k :=
  pivotEntry k 3 * IsLocalization.Away.invSelf (entry k 0)

private theorem pivotEntry_mul_inv :
    pivotEntry k 0 * IsLocalization.Away.invSelf (entry k 0) = (1 : PivotRing k) :=
  IsLocalization.Away.mul_invSelf (S := PivotRing k) (entry k 0)

private theorem imageRatio_mul_pivot :
    imageRatio k * pivotEntry k 0 = pivotEntry k 3 := by
  rw [imageRatio, mul_assoc, mul_comm (IsLocalization.Away.invSelf (entry k 0)),
    pivotEntry_mul_inv, mul_one]

def imageChartToPivot : ChartRing k →ₐ[k] PivotRing k :=
  IsLocalization.Away.liftAlgHom (X 0 : ImageChartRing k)
    (f := aeval ![pivotEntry k 0, pivotEntry k 1, pivotEntry k 2, imageRatio k])
    (by
      rw [aeval_X]
      exact IsLocalization.Away.algebraMap_isUnit (S := PivotRing k) (entry k 0))

private theorem imageChartToPivot_coordinate (i : Fin 4) :
    imageChartToPivot k (chartCoordinate k i) =
      ![pivotEntry k 0, pivotEntry k 1, pivotEntry k 2, imageRatio k] i := by
  rw [imageChartToPivot, IsLocalization.Away.liftAlgHom_apply, chartCoordinate,
    IsLocalization.Away.lift_eq]
  exact aeval_X _ _

private theorem pivotToImageChart_ratio :
    pivotToImageChart k (imageRatio k) = chartCoordinate k 3 := by
  have h := congrArg (pivotToImageChart k) (imageRatio_mul_pivot k)
  rw [map_mul, pivotToImageChart_entry, pivotToImageChart_entry] at h
  change pivotToImageChart k (imageRatio k) * chartCoordinate k 0 =
    algebraMap (ImageChartRing k) (ChartRing k) (X 3 * X 0) at h
  rw [map_mul] at h
  have h' := congrArg (fun z : ChartRing k =>
    z * IsLocalization.Away.invSelf (X 0 : ImageChartRing k)) h
  simpa only [mul_assoc, chartCoordinate, IsLocalization.Away.mul_invSelf, mul_one] using h'

private theorem imageRatio_mul_other (i j : Fin 6)
    (h : entry k 0 * entry k j = entry k i * entry k 3) :
    imageRatio k * pivotEntry k i = pivotEntry k j := by
  have h' := congrArg (algebraMap (ConeRing k) (PivotRing k)) h
  rw [map_mul, map_mul] at h'
  change pivotEntry k 0 * pivotEntry k j = pivotEntry k i * pivotEntry k 3 at h'
  calc
    imageRatio k * pivotEntry k i =
        (pivotEntry k i * pivotEntry k 3) * IsLocalization.Away.invSelf (entry k 0) := by
          unfold imageRatio
          ring
    _ = pivotEntry k j := by
      rw [← h', mul_comm (pivotEntry k 0), mul_assoc, pivotEntry_mul_inv, mul_one]

/-- The incidence chart map is an isomorphism where its upper-left entry is nonzero. -/
def pivotImageChartEquiv : PivotRing k ≃ₐ[k] ChartRing k :=
  AlgEquiv.ofAlgHom (pivotToImageChart k) (imageChartToPivot k)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (X 0 : ImageChartRing k))
      apply MvPolynomial.algHom_ext
      intro i
      change pivotToImageChart k (imageChartToPivot k (chartCoordinate k i)) = chartCoordinate k i
      rw [imageChartToPivot_coordinate]
      fin_cases i
      · exact pivotToImageChart_entry k 0
      · exact pivotToImageChart_entry k 1
      · exact pivotToImageChart_entry k 2
      · exact pivotToImageChart_ratio k)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (entry k 0))
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change imageChartToPivot k (pivotToImageChart k (pivotEntry k i)) = pivotEntry k i
      rw [pivotToImageChart_entry]
      fin_cases i
      · exact imageChartToPivot_coordinate k 0
      · exact imageChartToPivot_coordinate k 1
      · exact imageChartToPivot_coordinate k 2
      · change imageChartToPivot k (algebraMap (ImageChartRing k) (ChartRing k) (X 3 * X 0)) = _
        rw [map_mul, map_mul]
        change imageChartToPivot k (chartCoordinate k 3) *
          imageChartToPivot k (chartCoordinate k 0) = _
        rw [imageChartToPivot_coordinate, imageChartToPivot_coordinate]
        exact imageRatio_mul_pivot k
      · change imageChartToPivot k (algebraMap (ImageChartRing k) (ChartRing k) (X 3 * X 1)) = _
        rw [map_mul, map_mul]
        change imageChartToPivot k (chartCoordinate k 3) *
          imageChartToPivot k (chartCoordinate k 1) = _
        rw [imageChartToPivot_coordinate, imageChartToPivot_coordinate]
        exact imageRatio_mul_other k 1 4 (pivot_relation_four k)
      · change imageChartToPivot k (algebraMap (ImageChartRing k) (ChartRing k) (X 3 * X 2)) = _
        rw [map_mul, map_mul]
        change imageChartToPivot k (chartCoordinate k 3) *
          imageChartToPivot k (chartCoordinate k 2) = _
        rw [imageChartToPivot_coordinate, imageChartToPivot_coordinate]
        exact imageRatio_mul_other k 2 5 (pivot_relation_five k))

open AlgebraicGeometry CategoryTheory

/-- The affine scheme defined by the three two-by-two minors. -/
def cone : Scheme := Spec (CommRingCat.of (ConeRing k))

/-- The morphism from the `s = 1` image-line chart to the cone. -/
def imageChartToCone : Spec (CommRingCat.of (ImageChartRing k)) ⟶ cone k :=
  Spec.map (CommRingCat.ofHom (coneToImageChart k).toRingHom)

/-- The pivot open subscheme is the spectrum of the explicit Laurent chart ring. -/
def conePivotOpenIso : Scheme.Opens.toScheme (X := cone k)
      (PrimeSpectrum.basicOpen (entry k 0)) ≅ Spec (CommRingCat.of (ChartRing k)) :=
  (basicOpenIsoSpecAway (R := CommRingCat.of (ConeRing k)) (entry k 0)) ≪≫
    Scheme.Spec.mapIso (pivotChartEquiv k).toRingEquiv.toCommRingCatIso.symm.op

/-- The localized incidence isomorphism commutes with the maps to the cone, so its
morphism is the restriction of the image-line incidence morphism. -/
theorem pivot_incidence_over_cone :
    Spec.map (CommRingCat.ofHom (pivotImageChartEquiv k).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ConeRing k) (PivotRing k))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ImageChartRing k) (ChartRing k))) ≫
        imageChartToCone k := by
  have h : (pivotToImageChart k).toRingHom.comp (algebraMap (ConeRing k) (PivotRing k)) =
      (algebraMap (ImageChartRing k) (ChartRing k)).comp (coneToImageChart k).toRingHom := by
    rw [pivotToImageChart, IsLocalization.Away.liftAlgHom_toRingHom,
      IsLocalization.Away.lift_comp]
    rfl
  change Spec.map (CommRingCat.ofHom (pivotToImageChart k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ConeRing k) (PivotRing k))) =
    Spec.map (CommRingCat.ofHom (algebraMap (ImageChartRing k) (ChartRing k))) ≫
      Spec.map (CommRingCat.ofHom (coneToImageChart k).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, h]

end DKInequality.LocalFourfold
