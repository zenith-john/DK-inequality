module

public import DKInequality.Category
public import TauCeti.LinearAlgebra.Exact
public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

/-! Additivity of the signed sum over a long exact sequence indexed by ℤ. -/

open Module

@[expose] public section
noncomputable section
namespace DKInequality

variable (k : Type*) [Field k]

def EulerFinite (A : ℤ → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] : Prop :=
  (∀ i, FiniteDimensional k (A i)) ∧ {i | ¬ Subsingleton (A i)}.Finite

def signedDim (A : ℤ → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] (i : ℤ) : ℤ :=
  (-1 : ℤ) ^ i.natAbs * (Module.finrank k (A i) : ℤ)

variable {k} {A B C : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]

theorem EulerFinite.support (h : EulerFinite k A) : Function.HasFiniteSupport (signedDim k A) := by
  refine h.2.subset fun i hi hs ↦ ?_
  have : Subsingleton (A i) := hs
  exact hi (by simp [signedDim, Module.finrank_zero_of_subsingleton])

theorem sign_succ (i : ℤ) : (-1 : ℤ) ^ (i+1).natAbs = -((-1 : ℤ) ^ i.natAbs) := by
  rcases le_or_gt 0 i with h | h
  · rw [show (i+1).natAbs = i.natAbs + 1 by omega, pow_succ, mul_neg_one]
  · rw [show i.natAbs = (i+1).natAbs + 1 by omega, pow_succ, mul_neg_one, neg_neg]

theorem euler_long_exact
    (f : ∀ i, A i →ₗ[k] B i) (g : ∀ i, B i →ₗ[k] C i)
    (δ : ∀ i, C i →ₗ[k] A (i+1))
    (hf : ∀ i, Function.Exact (f i) (g i))
    (hg : ∀ i, Function.Exact (g i) (δ i))
    (hδ : ∀ i, Function.Exact (δ i) (f (i+1)))
    (ha : EulerFinite k A) (hc : EulerFinite k C) :
    EulerFinite k B ∧ (∑ᶠ i, signedDim k B i) =
      (∑ᶠ i, signedDim k A i) + (∑ᶠ i, signedDim k C i) := by
  have := ha.1
  have := hc.1
  have hb : EulerFinite k B := by
    refine ⟨fun i ↦ TauCeti.finiteDimensional_of_exact (hf i),
      (ha.2.union hc.2).subset ?_⟩
    intro i hi
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    have := h.1
    have := h.2
    exact hi (TauCeti.subsingleton_of_exact (hf i))
  let r (i : ℤ) := (-1 : ℤ) ^ i.natAbs * (finrank k (f i).ker : ℤ)
  have hr : Function.HasFiniteSupport r := by
    refine ha.2.subset fun i hi hs ↦ ?_
    have : Subsingleton (A i) := hs
    exact hi (by simp [r, Module.finrank_zero_of_subsingleton])
  have hr' : Function.HasFiniteSupport (fun i ↦ r (i+1)) :=
    (show (Function.support r).Finite from hr).preimage (Equiv.addRight (1 : ℤ)).injective.injOn
  have he (i : ℤ) : signedDim k B i - signedDim k A i - signedDim k C i =
      r (i+1) - r i := by
    have h := LinearMap.finrank_sub_finrank_sub_finrank_of_exact (f i) (g i) (δ i)
      (f (i+1)) (hf i) (hg i) (hδ i)
    unfold signedDim
    rw [← mul_sub, ← mul_sub, h]
    simp only [r, sign_succ]
    ring
  have h := congrArg (fun v : ℤ → ℤ ↦ ∑ᶠ i, v i) (funext he)
  have hab : Function.HasFiniteSupport (fun i ↦ signedDim k B i - signedDim k A i) := by
    refine (hb.support.union ha.support).subset fun i hi ↦ ?_
    by_contra hh
    rw [Set.mem_union, not_or] at hh
    exact hi (by dsimp only; rw [Function.notMem_support.mp hh.1, Function.notMem_support.mp hh.2, sub_self])
  rw [finsum_sub_distrib hab hc.support,
    finsum_sub_distrib hb.support ha.support, finsum_sub_distrib hr' hr,
    show (∑ᶠ i, r (i+1)) = ∑ᶠ i, r i from finsum_comp_equiv (Equiv.addRight (1 : ℤ)),
    sub_self] at h
  exact ⟨hb, by omega⟩

end DKInequality
