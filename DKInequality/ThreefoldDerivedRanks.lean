module

public import DKInequality.ThreefoldDerivedHom

/-! Euler characteristics of coherent sheaves from their positive Ext dimensions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace CoherentDerived

variable {X : Scheme.{0}} [HasExt.{1} X.Modules] (k : Type) [Field k] [Linear k X.Modules]
  (M N : X.Modules)

/-- The positive Ext dimensions in degrees one through three, together
with vanishing in all higher degrees. -/
structure PositiveExtRanks (a b c : ℕ) : Prop where
  finite : ∀ n : ℕ, 0 < n → Module.Finite k (Ext.{1} M N n)
  one : Module.finrank k (Ext.{1} M N 1) = a
  two : Module.finrank k (Ext.{1} M N 2) = b
  three : Module.finrank k (Ext.{1} M N 3) = c
  above : ∀ n : ℕ, 3 < n → Subsingleton (Ext.{1} M N n)

variable [HasDerivedCategory X.Modules] [M.IsFinitePresentation] [N.IsFinitePresentation]

/-- In dimension three the degree-zero Hom dimension and the three
positive Ext dimensions determine the signed sum. -/
theorem homEuler_of_positiveExtRanks {a b c : ℕ} (h : PositiveExtRanks k M N a b c) :
    homEuler k (single M) (single N) = (Module.finrank k (M ⟶ N) : ℤ) - a + b - c := by
  have h₀ := ((singleExtLinearEquiv k M N 0).symm.trans (Ext.linearEquiv₀ (R := k))).finrank_eq
  have h₁ := (singleExtLinearEquiv k M N 1).symm.finrank_eq.trans h.one
  have h₂ := (singleExtLinearEquiv k M N 2).symm.finrank_eq.trans h.two
  have h₃ := (singleExtLinearEquiv k M N 3).symm.finrank_eq.trans h.three
  unfold homEuler
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1, 2, 3} : Finset ℤ)) ?_]
  · change Module.finrank k (single M ⟶ (single N)⟦(0 : ℤ)⟧) = _ at h₀
    change Module.finrank k (single M ⟶ (single N)⟦(1 : ℤ)⟧) = _ at h₁
    change Module.finrank k (single M ⟶ (single N)⟦(2 : ℤ)⟧) = _ at h₂
    change Module.finrank k (single M ⟶ (single N)⟦(3 : ℤ)⟧) = _ at h₃
    norm_num [h₀, h₁, h₂, h₃]
    ring
  · intro i hi
    by_contra hn
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
    have : Subsingleton (single M ⟶ (single N)⟦i⟧) := by
      by_cases hi' : i < 0
      · exact single_negative M N i hi'
      lift i to ℕ using le_of_not_gt hi'
      have := h.above i (by omega)
      exact (singleExtLinearEquiv k M N i).symm.injective.subsingleton
    exact hi (by simp [Module.finrank_zero_of_subsingleton])

end CoherentDerived

end DKInequality