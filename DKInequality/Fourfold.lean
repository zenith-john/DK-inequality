module

public import DKInequality.Category
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-! The fiber Euler obstruction in sections 2 and 3.
The K-groups, pullback, and Euler functional are supplied as rings and homomorphisms.
Support, dévissage, and self-intersection enter through the fiber formula. -/

open CategoryTheory

@[expose] public section

namespace DKInequality

section KTheory
variable {K L : Type*} [CommRing K] [CommRing L]

/-- The alternating exterior-power factor vanishes when a trivial line contributes. -/
theorem trivial_normal_euler (e : K) : (1 - 1) * e = 0 := by simp

/-- The multiplication in (key). The inputs are the two ideal-sheaf computations.
`h` and `t` are the base and tautological negative line bundle classes. -/
theorem vertex_normal_euler {h t fiber point : K}
    (hfiber : 1 - h = fiber) (hsquare : fiber ^ 2 = 0)
    (hpoint : fiber * (1 - t) = point) :
    (1 - h ^ 2) * (1 - t) = 2 • point := by
  have hbase : 1 - h ^ 2 = 2 * fiber := by
    calc
      1 - h ^ 2 = 2 * (1 - h) - (1 - h) ^ 2 := by ring
      _ = 2 * fiber := by rw [hfiber, hsquare, sub_zero]
  rw [hbase, mul_assoc, hpoint, two_nsmul, two_mul]

/-- The algebra of (euler-self) and (lem:euler-divisibility).
`v` stands for the product of the dual of the first class and the second class. -/
theorem euler_divisible (pull : K →+* L) (χ : L →+ ℤ) (v e : K) (w : L)
    (d : ℕ) (he : e = d • v) : (d : ℤ) ∣ χ (w * pull e) := by
  refine ⟨χ (w * pull v), ?_⟩
  rw [he, map_nsmul, nsmul_eq_mul, mul_left_comm w,
    ← nsmul_eq_mul d (w * pull v), map_nsmul, nsmul_eq_mul]

end KTheory

section Category
variable (k : Type*) [Field k]
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasShift C ℤ] [HasShift D ℤ]
variable {Fiber : Type*}
variable {K L : Fiber → Type*} [∀ b, CommRing (K b)] [∀ b, CommRing (L b)]

/-- The categorical conclusion of (prop:criterion), also used in (thm:local).
`locate` represents support on a fiber. `fiberFormula` combines dévissage with the
self-intersection formula, and `normalDivisible` gives the fiber normal Euler classes. -/
theorem no_exceptional_of_fibers {d : ℕ} (hd : 1 < d)
    (normal : ∀ b, K b) (pull : ∀ b, K b →+* L b) (χ : ∀ b, L b →+ ℤ)
    (Supported : D → Fiber → Prop)
    (locate : ∀ Q : D, IsExceptional k Q → ∃ b, Supported Q b)
    (fiberFormula : ∀ (Q : D) (b), Supported Q b →
      ∃ w : L b, homEuler k Q Q = χ b (w * pull b (normal b)))
    (normalDivisible : ∀ b, ∃ v : K b, normal b = d • v) :
    ∀ Q : D, ¬ IsExceptional k Q := by
  intro Q hQ
  obtain ⟨b, hb⟩ := locate Q hQ
  obtain ⟨w, hw⟩ := fiberFormula Q b hb
  obtain ⟨v, hv⟩ := normalDivisible b
  have hdiv : (d : ℤ) ∣ (1 : ℤ) := by
    rw [← hQ.homEuler_self k, hw]
    exact euler_divisible (pull b) (χ b) v (normal b) w d hv
  have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdiv
  exact (not_le_of_gt hd) (by exact_mod_cast hle)

/-- Conditional non-embedding in the local and projective fourfold constructions,
including on products. The source exceptional object is the input from (lem:plane-exceptional). -/
theorem fourfold_no_embedding {d : ℕ} (hd : 1 < d)
    (normal : ∀ b, K b) (pull : ∀ b, K b →+* L b) (χ : ∀ b, L b →+ ℤ)
    (Supported : D → Fiber → Prop)
    (locate : ∀ Q : D, IsExceptional k Q → ∃ b, Supported Q b)
    (fiberFormula : ∀ (Q : D) (b), Supported Q b →
      ∃ w : L b, homEuler k Q Q = χ b (w * pull b (normal b)))
    (normalDivisible : ∀ b, ∃ v : K b, normal b = d • v)
    {Q : C} (hQ : IsExceptional k Q) : ¬ HasEmbedding k C D :=
  no_embedding_of_exceptional k hQ
    (no_exceptional_of_fibers k hd normal pull χ Supported locate fiberFormula normalDivisible)

end Category
end DKInequality
