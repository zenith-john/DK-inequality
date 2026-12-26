module

public import DKInequality.Discrepancy
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import Lean.Elab.Tactic.Omega

/-! The divisor argument and dimension split in (cor:sharp). -/

open TauCeti.AlgebraicGeometry

@[expose] public section

namespace DKInequality

variable {Prime FunctionGroup : Type*} [AddCommGroup FunctionGroup]
  (S : WeilDivisor.OrderSystem Prime FunctionGroup)

/-- The K-inequality on a fixed roof, formulated for the two pulled-back canonical divisors. -/
def CanonicalLE (kx ky : WeilDivisor Prime) : Prop :=
  ∃ e : WeilDivisor Prime, 0 ≤ e ∧ S.LinearlyEquivalent (kx + e) ky

/-- The strict comparison of (def:k-comparison) on a fixed roof. -/
def CanonicalLT (kx ky : WeilDivisor Prime) : Prop :=
  CanonicalLE S kx ky ∧ ¬ S.LinearlyEquivalent kx ky

/-- An effective nonprincipal difference gives a strict K-inequality. -/
theorem canonicalLT_of_difference {kx ky f : WeilDivisor Prime}
    (h : ky - kx = f) (hf : 0 ≤ f) (hn : f ∉ S.principalSubgroup) :
    CanonicalLT S kx ky := by
  have heq : kx + f = ky := by rw [← h, add_comm, sub_add_cancel]
  refine ⟨⟨f, hf, ?_⟩, ?_⟩
  · rw [heq]
    exact WeilDivisor.OrderSystem.LinearlyEquivalent.refl S ky
  · intro he
    apply hn
    rw [← h]
    exact (WeilDivisor.OrderSystem.linearlyEquivalent_iff S).mp he.symm

/-- The strict comparison for the fourfold roof, given the behavior of the exceptional
divisor in the divisor class group. -/
theorem fourfold_strict_K {kx ky kz ku e f : WeilDivisor Prime}
    (hz : ku = kz + e + e) (hx : ku = kx + e) (hy : ky = kz + (e + f))
    (hf : 0 ≤ f) (hn : f ∉ S.principalSubgroup) : CanonicalLT S kx ky :=
  canonicalLT_of_difference S (fourfold_canonical_difference hz hx hy) hf hn

/-- The strict comparison for the threefold roof uses the class of twice the exceptional divisor. -/
theorem threefold_strict_K {kx ky ku kw p₀ p f : WeilDivisor Prime}
    (hβ : ku = kx + p₀) (hu : kw = ku + f) (hq : kw = ky + p)
    (hp₀ : p₀ = p + f) (hf : 0 ≤ f) (hn : f + f ∉ S.principalSubgroup) :
    CanonicalLT S kx ky :=
  canonicalLT_of_difference S (threefold_canonical_difference hβ hu hq hp₀) (add_nonneg hf hf) hn

/-- The support comparison for surfaces. `uniqueEffective` is the geometric input coming
from the one-dimensional space of global sections of the source discrepancy divisor. -/
theorem surface_support_inclusion {A B E : WeilDivisor Prime}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hlin : S.LinearlyEquivalent A (B + E))
    (uniqueEffective : ∀ D, 0 ≤ D → S.LinearlyEquivalent A D → D = A) :
    B.support ⊆ A.support := by
  have hEq : B + E = A := uniqueEffective _ (add_nonneg hB hE) hlin
  have hBA : B ≤ A := hEq ▸ le_add_of_nonneg_right hE
  intro x hx
  have hBpos : 0 < WeilDivisor.coeff B x := by
    refine lt_of_le_of_ne (WeilDivisor.nonneg_iff B |>.mp hB x) ?_
    exact (WeilDivisor.mem_support_iff.mp hx).symm
  exact WeilDivisor.mem_support_iff.mpr ((hBpos.trans_le (WeilDivisor.coeff_le_coeff hBA x)).ne')

/-- Assemble the dimension threshold from the low-dimensional case and the two constructions.
`Counterexample n` stands for existence of a counterexample in dimension `n`. -/
theorem sharp_dimension_threshold (Counterexample : ℕ → Prop)
    (low : ∀ n ≤ 2, ¬ Counterexample n)
    (three : Counterexample 3) (products : ∀ m, Counterexample (4 + m)) (n : ℕ) :
    Counterexample n ↔ 3 ≤ n := by
  constructor
  · intro hn
    by_contra h
    exact low n (by omega) hn
  · intro hn
    by_cases h : n = 3
    · simpa [h] using three
    · have hdim : n = 4 + (n - 4) := by omega
      exact hdim.symm ▸ products (n - 4)

end DKInequality
