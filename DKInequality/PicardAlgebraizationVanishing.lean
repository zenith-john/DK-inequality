module

public import DKInequality.PicardAlgebraizationVanishingPositive
public import DKInequality.PicardAlgebraizationVanishingNegative

/-! A uniform bound for all obstruction spaces along the formal neighborhood. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ThreefoldNegativePowers

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
local notation "S" => threefoldSurface σ
local notation "H" => surfaceHyperplane σ
local notation "iΣ" => threefoldSurfaceInclusion σ

include hσ in
/-- Only finitely many twists of L can have nonzero first cohomology. -/
theorem finite_exceptional_twists (L : InvertibleSheaf (S)) :
    ∃ F : Finset ℤ, ∀ k ∉ F, ∀ M : InvertibleSheaf (S),
      LineBundleClass.mk M = LineBundleClass.mk L * LineBundleClass.mk (H) ^ (k : ℤ) →
        Subsingleton (Cohomology M.obj 1) := by
  obtain ⟨p,hp⟩ := positive_tail σ hσ L
  obtain ⟨q,hq⟩ := negative_tail σ hσ L
  refine ⟨Finset.Icc (-(q : ℤ)) p, fun k hk M hM ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  by_cases h : 0 ≤ k
  · have he : k = (k.toNat : ℤ) := by omega
    rw [he,zpow_natCast] at hM
    exact hp k.toNat (by omega) M hM
  have he : k = -(((-k).toNat : ℕ) : ℤ) := by omega
  rw [he,zpow_neg,zpow_natCast] at hM
  exact hq (-k).toNat (by omega) M hM 1 (by decide)

local instance : (S).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩

theorem finite_hone (M : InvertibleSheaf (S)) : Module.Finite ℂ (Cohomology M.obj 1) := by
  have : (S).IsProjectiveOver ℂ := threefoldSurface_projective σ
  exact ProjectiveFiniteness.finite_projective_pos ℂ M.obj 1 one_pos

include hσ in
/-- One bound holds for every finite collection of pairwise distinct twist
indices, independently of the chosen representatives. -/
theorem uniform_bound (L : InvertibleSheaf (S)) :
    ∃ b : ℕ, ∀ {T : Type} (D : Finset T) (k : T → ℤ) (_ : Set.InjOn k (D : Set T))
      (M : T → InvertibleSheaf (S)), (∀ t ∈ D, LineBundleClass.mk (M t) =
        LineBundleClass.mk L * LineBundleClass.mk (H) ^ k t) →
        ∑ t ∈ D, Module.finrank ℂ (Cohomology (M t).obj 1) ≤ b := by
  classical
  obtain ⟨F, hF⟩ := finite_exceptional_twists σ hσ L
  choose N hN using fun k : ℤ ↦ LineBundleClass.mk_surjective
    (LineBundleClass.mk L * LineBundleClass.mk (H) ^ k)
  let d := fun k : ℤ ↦ Module.finrank ℂ (Cohomology (N k).obj 1)
  refine ⟨∑ k ∈ F, d k, fun {T} D k hk M hM ↦ ?_⟩
  calc
    _ = ∑ t ∈ D, d (k t) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp ((hM t ht).trans (hN (k t)).symm)
      exact finrank_cohomology_congr ℂ e 1
    _ = ∑ a ∈ D.image k, d a := (Finset.sum_image hk).symm
    _ = ∑ a ∈ (D.image k ∩ F), d a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hnot ↦ ?_
      have h : a ∉ F := fun h ↦ hnot (Finset.mem_inter.mpr ⟨ha,h⟩)
      have := hF a h (N a) (hN a)
      exact Module.finrank_zero_of_subsingleton
    _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_right

include hσ in
/-- The obstruction spaces occur at twists m-3n. Their dimensions sum
to at most the same constant for every m and every lifting order. -/
theorem uniform_layer_bound (L : InvertibleSheaf (S)) :
    ∃ b : ℕ, ∀ (m : ℤ) (D : Finset ℕ) (M : ℕ → InvertibleSheaf (S)),
      (∀ n ∈ D, LineBundleClass.mk (M n) = LineBundleClass.mk L *
        LineBundleClass.mk (H) ^ (m - 3 * (n : ℤ))) →
      ∑ n ∈ D, Module.finrank ℂ (Cohomology (M n).obj 1) ≤ b := by
  obtain ⟨b,hb⟩ := uniform_bound σ hσ L
  exact ⟨b,fun m D M ↦ hb D (fun n ↦ m - 3 * (n : ℤ))
    (by intro i _ j _ hij; dsimp at hij; omega) M⟩

end DKInequality.PicardAlgebraization
