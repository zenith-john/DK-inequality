module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring

/-! The two projective-bundle pushforward calculations in (lem:three-numbers).
Here the base intersection ring is `S` and the total-space intersection ring is `R`.
The projective-bundle relation, pushforward on the two generators, and projection
formula (expressed as `S`-linearity) are hypotheses. -/

@[expose] public section

namespace DKInequality

section
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
variable (push : R →ₗ[S] S)

private theorem push_base_mul (a : S) (r : R) :
    push (algebraMap S R a * r) = a * push r := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Pushforward of the relative-canonical contribution to `χ(v,v)`. -/
theorem threefold_relative_push (ξ : R) (E c G : S) (n : ℤ)
    (hξ : ξ * (ξ - algebraMap S R E) = -algebraMap S R c)
    (h₀ : push 1 = 0) (h₁ : push ξ = 1) :
    push (-(ξ - algebraMap S R E) * (n • ξ + algebraMap S R G) ^ 2) =
      n ^ 2 • c - G ^ 2 := by
  let e := algebraMap S R E
  let g := algebraMap S R G
  let c' := algebraMap S R c
  have expand : -(ξ - e) * (n • ξ + g) ^ 2 =
      -(ξ * (ξ - e)) * (n ^ 2 • ξ + (2 * n) • g) - g ^ 2 * ξ + e * g ^ 2 := by
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    ring
  change ξ * (ξ - e) = -c' at hξ
  change push (-(ξ - e) * (n • ξ + g) ^ 2) = _
  rw [expand, hξ, neg_neg, mul_add, map_add, map_sub, map_add]
  have hbase (s : S) : push (algebraMap S R s) = 0 := by
    rw [← mul_one (algebraMap S R s), push_base_mul, h₀, mul_zero]
  have hc : push (c' * n ^ 2 • ξ) = n ^ 2 • c := by
    rw [push_base_mul, map_zsmul, h₁]
    simp [zsmul_eq_mul, mul_comm]
  have hcg : push (c' * (2 * n) • g) = 0 := by
    change push (algebraMap S R c * (2 * n) • algebraMap S R G) = 0
    rw [push_base_mul, map_zsmul, hbase, smul_zero, mul_zero]
  have hg : push (g ^ 2 * ξ) = G ^ 2 := by
    rw [show g ^ 2 = algebraMap S R (G ^ 2) from (map_pow _ _ _).symm,
      push_base_mul, h₁, mul_one]
  have heg : push (e * g ^ 2) = 0 := by
    rw [show e * g ^ 2 = algebraMap S R (E * G ^ 2) by simp [e, g], hbase]
  rw [hc, hcg, hg, heg, add_zero, add_zero]

/-- Twice the base-canonical contribution, avoiding division in the coefficient ring. -/
theorem threefold_base_push (ξ : R) (E G K : S) (n : ℤ)
    (h₀ : push 1 = 0) (h₁ : push ξ = 1) (h₂ : push (ξ ^ 2) = E)
    (hKE : K * E = 0) :
    push (algebraMap S R K * (n • ξ + algebraMap S R G) ^ 2) = (2 * n) • (K * G) := by
  let g := algebraMap S R G
  have expand : (n • ξ + g) ^ 2 = n ^ 2 • ξ ^ 2 + (2 * n) • (g * ξ) + g ^ 2 := by
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    ring
  change push (algebraMap S R K * (n • ξ + g) ^ 2) = _
  rw [push_base_mul, expand, map_add, map_add, map_zsmul, map_zsmul, h₂,
    push_base_mul, h₁, mul_one]
  have hg : push (g ^ 2) = 0 := by
    rw [show g ^ 2 = algebraMap S R (G ^ 2) from (map_pow _ _ _).symm]
    rw [← mul_one (algebraMap S R (G ^ 2)), push_base_mul, h₀, mul_zero]
  rw [hg, add_zero, mul_add]
  simp [zsmul_eq_mul, mul_left_comm K, hKE]

/-- Equation (three-chi) with its factor of two cleared. The input `deg c` is the
degree of the second Chern class, denoted `m` in the paper. -/
theorem threefold_intersection_number (deg : S →+ ℤ) (ξ : R) (E c D K : S) (n a : ℤ)
    (hξ : ξ * (ξ - algebraMap S R E) = -algebraMap S R c)
    (h₀ : push 1 = 0) (h₁ : push ξ = 1) (h₂ : push (ξ ^ 2) = E)
    (hKE : K * E = 0) (hED : E * D = 0) (hEE : deg (E ^ 2) = -1) :
    let G := a • E + D
    let v := n • ξ + algebraMap S R G
    deg (2 • push (-(ξ - algebraMap S R E) * v ^ 2) +
      push (algebraMap S R K * v ^ 2)) =
        2 * (deg c * n ^ 2 + a ^ 2 + n * deg (K * D) - deg (D ^ 2)) := by
  let G := a • E + D
  change deg (2 • push (-(ξ - algebraMap S R E) * (n • ξ + algebraMap S R G) ^ 2) +
    push (algebraMap S R K * (n • ξ + algebraMap S R G) ^ 2)) = _
  rw [threefold_relative_push push ξ E c G n hξ h₀ h₁,
    threefold_base_push push ξ E G K n h₀ h₁ h₂ hKE]
  have hG : G ^ 2 = a ^ 2 • E ^ 2 + D ^ 2 := by
    calc
      G ^ 2 = a ^ 2 • E ^ 2 + D ^ 2 + (2 * a) • (E * D) := by
        simp only [G, zsmul_eq_mul, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
        ring
      _ = _ := by rw [hED, smul_zero, add_zero]
  have hKG : K * G = K * D := by
    dsimp [G]
    rw [mul_add, zsmul_eq_mul, mul_left_comm K, hKE, mul_zero, zero_add]
  simp only [hG, hKG, two_nsmul, map_add, map_sub, map_zsmul, hEE]
  ring

end
end DKInequality
