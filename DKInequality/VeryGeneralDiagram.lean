module

public import DKInequality.VeryGeneralChoice
import Mathlib.RingTheory.FiniteType

/-! Coefficient differentiation compatible with a finite diagram of
smooth affine complex charts. We hold algebra generators and their
images fixed, so equality on constants gives equality on the overlaps. -/

public section
noncomputable section
namespace DKInequality.VeryGeneral

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem commute_of_generators {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (d : Derivation ℚ R R) (e : Derivation ℚ S S)
    (δ : Derivation ℚ ℂ ℂ)
    (hd : ∀ z, d (algebraMap ℂ R z) = algebraMap ℂ R (δ z))
    (he : ∀ z, e (algebraMap ℂ S z) = algebraMap ℂ S (δ z))
    (T : Finset R) (ht : Algebra.adjoin ℂ (T : Set R) = ⊤)
    (hx : ∀ x ∈ T, d x = 0 ∧ e (f x) = 0) (x : R) : e (f x) = f (d x) := by
  have h : x ∈ Algebra.adjoin ℂ (T : Set R) := ht.symm ▸ Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem a ha => rw [(hx a ha).2, (hx a ha).1, map_zero]
  | algebraMap z => rw [hd, f.commutes, f.commutes, he]
  | add x y _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | mul x y _ _ h₁ h₂ => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,h₁,h₂]

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (P : ℕ → (ι → ℂ) → Prop) (hp : ∀ n, Avoidable (P n))
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra ℚ (R j)]
    [∀ j, Algebra ℂ (R j)] [∀ j, IsScalarTower ℚ ℂ (R j)]
    [∀ j, Algebra.FormallySmooth ℂ (R j)] [∀ j, Algebra.FiniteType ℂ (R j)]
    (r : ∀ j, Finset (R j)) (edges : ∀ j k, Finset (R j →ₐ[ℂ] R k))

include hp in
theorem compatible_parameters :
    ∃ c : ι → ℂ, (∀ n, P n c) ∧ ∃ δ : ι → Derivation ℚ ℂ ℂ,
      (∀ i m, δ i (c m) = if m = i then 1 else 0) ∧
      ∃ d : ∀ j, ι → Derivation ℚ (R j) (R j),
        (∀ j i, ∀ t ∈ r j, d j i t = 0) ∧
        (∀ j i z, d j i (algebraMap ℂ (R j) z) = algebraMap ℂ (R j) (δ i z)) ∧
        (∀ j k, ∀ f ∈ edges j k, ∀ i x, d k i (f x) = f (d j i x)) := by
  classical
  choose T hT using fun j ↦ (inferInstance : Algebra.FiniteType ℂ (R j)).out
  let U (k : J) := (r k ∪ T k) ∪ Finset.univ.biUnion fun j ↦
    (edges j k).biUnion fun f ↦ (T j).image f
  obtain ⟨c,hc,δ,hδ,hd⟩ := common_parameters P hp R U
  choose d h₁ h₂ using hd
  refine ⟨c,hc,δ,hδ,d,fun j i t ht ↦ h₁ j i t ?_,h₂,?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht)
  · intro j k f hf i
    refine commute_of_generators f _ _ (δ i) (h₂ j i) (h₂ k i) (T j) (hT j) ?_
    intro x hx
    refine ⟨h₁ j i x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)),h₁ k i _ ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image_of_mem _ hx⟩⟩)

end DKInequality.VeryGeneral
