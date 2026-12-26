module

public import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-! The divisor identities on the common resolutions in sections 2–4.
All canonical divisors in these statements have already been pulled back to the roof.
The blow-up and total-transform formulas are inputs. -/

@[expose] public section

namespace DKInequality

section
variable {D : Type*} [AddCommGroup D]

/-- Equations (local-prime) and (prime). The two roof discrepancies are 2 and 1. -/
theorem fourfold_canonical_difference {kx ky kz ku e f : D}
    (hz : ku = kz + e + e) (hx : ku = kx + e) (hy : ky = kz + (e + f)) :
    ky - kx = f := by
  have hk : kx = kz + e := by
    apply add_right_cancel (b := e)
    rw [← hx, hz]
  rw [hk, hy]
  abel

/-- Proposition (three-k). Here `p₀` is the total transform of the first exceptional divisor. -/
theorem threefold_canonical_difference {kx ky ku kw p₀ p f : D}
    (hβ : ku = kx + p₀) (hu : kw = ku + f) (hq : kw = ky + p)
    (hp₀ : p₀ = p + f) : ky - kx = f + f := by
  rw [hβ, hp₀] at hu
  have hk : ky = kx + f + f := by
    apply add_right_cancel (b := p)
    rw [← hq, hu]
    abel
  rw [hk]
  abel

/-- The contributions of the projective-space factor cancel on the product roof. -/
theorem product_canonical_difference (kx ky km : D) :
    (ky + km) - (kx + km) = ky - kx := by
  abel

end

section
variable {D : Type*} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

theorem fourfold_canonical_lt {kx ky kz ku e f : D}
    (hz : ku = kz + e + e) (hx : ku = kx + e) (hy : ky = kz + (e + f))
    (hf : 0 < f) : kx < ky := by
  rw [← sub_pos, fourfold_canonical_difference hz hx hy]
  exact hf

theorem threefold_canonical_lt {kx ky ku kw p₀ p f : D}
    (hβ : ku = kx + p₀) (hu : kw = ku + f) (hq : kw = ky + p)
    (hp₀ : p₀ = p + f) (hf : 0 < f) : kx < ky := by
  rw [← sub_pos, threefold_canonical_difference hβ hu hq hp₀]
  exact add_pos hf hf

end
end DKInequality
