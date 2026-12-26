module

public import DKInequality.FourfoldRegularPair
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic.FinCases

/-! Derivations of an image incidence chart fixing its slope. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TrivSqZeroExt

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {R S : Type} [CommRing R] [CommRing S]

/-- An infinitesimal deformation of the identity is a rational derivation. -/
private theorem derivation_of_dual [Algebra ℚ S] (φ : S →+* DualNumber S)
    (h : ∀ x, (φ x).fst = x) :
    ∃ d : Derivation ℚ S S, ∀ x, d x = (φ x).snd := by
  let d : S →+ S := { toFun x := (φ x).snd
                      map_zero' := by simp
                      map_add' := by intros; simp }
  have hd (x y : S) :
      d.toRatLinearMap (x * y) = x • d.toRatLinearMap y + y • d.toRatLinearMap x := by
    change (φ (x * y)).snd = x * (φ y).snd + y * (φ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, mul_comm (φ x).snd]
  exact ⟨Derivation.mk' d.toRatLinearMap hd, fun _ ↦ rfl⟩

private def deformPair [Algebra ℚ R] (f : R →+* S) (t : S)
    (d e : Derivation ℚ R R) : R →+* DualNumber S where
  toFun x := ((f x, f (d x) + t * f (e x)) : DualNumber S)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add f x y
    · change f (d (x + y)) + t * f (e (x + y)) =
        f (d x) + t * f (e x) + (f (d y) + t * f (e y))
      simp only [map_add]
      ring
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f x y
    · change f (d (x*y)) + t * f (e (x*y)) =
        f x * (f (d y) + t * f (e y)) + (f (d x) + t * f (e x)) * f y
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring

abbrev imageSlope (r : Fin 2 → Fin 3 → R) : ImageChartQuotient r :=
  Ideal.Quotient.mk _ (X ())

theorem imageEntry_eq_slope (r : Fin 2 → Fin 3 → R) (j : Fin 3) :
    algebraMap _ (ImageChartQuotient r) (r 1 j) =
      algebraMap _ (ImageChartQuotient r) (r 0 j) * imageSlope r := by
  have h := (Ideal.Quotient.eq_zero_iff_mem
    (I := Ideal.span (Set.range (imageChartEquation r)))).mpr
      (Ideal.subset_span (Set.mem_range_self j))
  rw [imageChartEquation, map_sub, map_mul, sub_eq_zero] at h
  exact h

set_option maxHeartbeats 600000 in
/-- A vector field preserving the slope and all incidence equations
induces a derivation on the chart quotient. -/
theorem imageChart_derivation_of_tangent [Algebra ℚ R] (r : Fin 2 → Fin 3 → R)
    (d e : Derivation ℚ R R) :
    let f := algebraMap R (ImageChartQuotient r)
    let t := imageSlope r
    (∀ n, f (d (r 1 n)) + t * f (e (r 1 n)) =
      (f (d (r 0 n)) + t * f (e (r 0 n))) * t) →
    ∃ D : Derivation ℚ (ImageChartQuotient r) (ImageChartQuotient r),
      D t = 0 ∧ ∀ x, D (f x) = f (d x) + t * f (e x) := by
  intro f t ht
  let I := Ideal.span (Set.range (imageChartEquation r))
  let B := ImageChartQuotient r
  let q := Ideal.Quotient.mk I
  let g := deformPair f t d e
  let F := eval₂Hom g (fun _ : Unit ↦ (inl t : DualNumber B))
  have hg : I ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change F (imageChartEquation r n) = 0
    rw [imageChartEquation, map_sub, map_mul, sub_eq_zero]
    dsimp only [F]
    rw [eval₂Hom_C, eval₂Hom_C, eval₂Hom_X']
    apply TrivSqZeroExt.ext
    · change f (r 1 n) = f (r 0 n) * t
      exact imageEntry_eq_slope r n
    · rw [DualNumber.snd_mul]
      rw [snd_inl, fst_inl, mul_zero, zero_add]
      exact ht n
  let φ : B →+* DualNumber B := Ideal.Quotient.lift I F hg
  have hφ (x) : φ (q x) = F x := Ideal.Quotient.lift_mk _ _ _
  have hf : (fstHom B B B).toRingHom.comp φ = RingHom.id B := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      change (φ (q (C x))).fst = f x
      rw [hφ]
      dsimp only [F]
      rw [eval₂Hom_C]
      rfl
    · intro i
      obtain rfl : i = () := Subsingleton.elim _ _
      change (φ (q (X ()))).fst = t
      rw [hφ]
      dsimp only [F]
      rw [eval₂Hom_X']
      rfl
  obtain ⟨D, hD⟩ := derivation_of_dual φ (fun x ↦ RingHom.congr_fun hf x)
  refine ⟨D, ?_, fun n ↦ ?_⟩
  · change D (q (X ())) = 0
    rw [hD, hφ]
    dsimp only [F]
    rw [eval₂Hom_X', snd_inl]
  · change D (q (C n)) = _
    rw [hD, hφ]
    dsimp only [F]
    rw [eval₂Hom_C]
    rfl

/-- Translating one pivot-row coordinate and translating its opposite
entry by the same amount times the slope preserves every equation. -/
theorem imageChart_derivation [Algebra ℚ R] (r : Fin 2 → Fin 3 → R)
    (d : Fin 2 → Fin 3 → Derivation ℚ R R)
    (hd : ∀ i j m n, d i j (r m n) = if (m, n) = (i, j) then 1 else 0)
    (j : Fin 3) :
    let f := algebraMap R (ImageChartQuotient r)
    ∃ D : Derivation ℚ (ImageChartQuotient r) (ImageChartQuotient r),
      D (imageSlope r) = 0 ∧ ∀ n, D (f (r 0 n)) = if n = j then 1 else 0 := by
  intro f
  have ht (n) : f (d 0 j (r 1 n)) + imageSlope r * f (d 1 j (r 1 n)) =
      (f (d 0 j (r 0 n)) + imageSlope r * f (d 1 j (r 0 n))) * imageSlope r := by
    by_cases h : n = j <;> simp [hd, h]
  obtain ⟨D, hD, hdf⟩ := imageChart_derivation_of_tangent r (d 0 j) (d 1 j) ht
  refine ⟨D, hD, fun n ↦ ?_⟩
  rw [show f = algebraMap R (ImageChartQuotient r) from rfl, hdf]
  by_cases h : n = j <;> simp [hd, h]

/-- The two equations for the center on the chart with pivot row 0
or pivot row 1, expressed in the original matrix order. -/
theorem imageChart_center_pair [Algebra ℚ R] (r : Fin 2 → Fin 3 → R)
    (d : Fin 2 → Fin 3 → Derivation ℚ R R)
    (hd : ∀ i j m n, d i j (r m n) = if (m, n) = (i, j) then 1 else 0)
    (c : Fin 2) :
    let f := algebraMap R (ImageChartQuotient r)
    let ρ := projectivePivotIndex c
    ∃ a b : ImageChartQuotient r, IndependentPair a b ∧
      (Ideal.span {r (ρ.symm 0) 2, r (ρ.symm 1) 2,
        r (ρ.symm 0) 0 + r (ρ.symm 1) 1}).map f = Ideal.span {a, b} := by
  intro f ρ
  obtain ⟨D, _, hdD⟩ := imageChart_derivation r d hd 2
  obtain ⟨E, hE, hdE⟩ := imageChart_derivation r d hd (if c = 0 then 0 else 1)
  change ∀ n, D (f (r 0 n)) = if n = 2 then 1 else 0 at hdD
  change ∀ n, E (f (r 0 n)) = if n = (if c = 0 then 0 else 1) then 1 else 0 at hdE
  let a := f (r 0 2)
  let b := f (r (ρ.symm 0) 0) + f (r (ρ.symm 1) 1)
  have hs (j : Fin 3) : f (r 1 j) = f (r 0 j) * imageSlope r := imageEntry_eq_slope r j
  have hb : E b = 1 := by
    dsimp only [b, ρ]
    fin_cases c
    · change E (f (r 0 0) + f (r 1 1)) = 1
      simp [hs, Derivation.leibniz, hdE, hE]
    · change E (f (r 1 0) + f (r 0 1)) = 1
      simp [hs, Derivation.leibniz, hdE, hE]
  refine ⟨a, b, ?_, ?_⟩
  · rw [IndependentPair]
    refine ⟨D, E, by simp [a, hdD], ?_, ?_⟩
    · fin_cases c <;> simp [a, hdE]
    · intro P hP _ _
      rw [hb]
      exact P.one_notMem
  · rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, map_add]
    have hmem : f (r 1 2) ∈ Ideal.span {a, b} := by
      rw [hs]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have h₀ : f (r 0 2) ∈ Ideal.span {a, b} := Ideal.subset_span (Set.mem_insert _ _)
    have h₁ : b ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
    change Ideal.span {f (r (ρ.symm 0) 2), f (r (ρ.symm 1) 2), b} = _
    apply le_antisymm
    · apply Ideal.span_le.mpr
      dsimp only [ρ]
      fin_cases c
      · change ({f (r 0 2), f (r 1 2), b} : Set _) ⊆ _
        simp [Set.insert_subset_iff, h₀, hmem, h₁]
      · change ({f (r 1 2), f (r 0 2), b} : Set _) ⊆ _
        simp [Set.insert_subset_iff, h₀, hmem, h₁]
    · apply Ideal.span_mono
      dsimp only [ρ]
      fin_cases c
      · change ({a, b} : Set _) ⊆ {a, f (r 1 2), b}
        simp [Set.insert_subset_iff]
      · change ({a, b} : Set _) ⊆ {f (r 1 2), a, b}
        simp

end DKInequality.ProjectiveFourfold
