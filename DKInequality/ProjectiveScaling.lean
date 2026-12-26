module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! A graded scaling that defines a map on Proj acts there by the identity. -/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

public section

noncomputable section

namespace DKInequality

universe u

variable {A σ : Type u} [CommRing A] [SetLike σ A]
variable (𝒜 : ℕ → σ) [AddSubgroupClass σ A] [GradedRing 𝒜]

/-- If an endomorphism of a graded ring multiplies degree n by u^n, then its
induced morphism of projective spectra is the identity whenever it exists. -/
theorem proj_map_eq_id_of_degree_scaling
    (f : 𝒜 →+*ᵍ 𝒜)
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (u : A) (hu : u ∈ 𝒜 0) (h : ∀ i a, a ∈ 𝒜 i → f a = a * u ^ i) :
    Proj.map f hf = 𝟙 (Proj 𝒜) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun ⟨d, a, ha⟩ ↦ ?_
  have hd : 0 < (d : ℕ) := d.property
  change Proj.awayι 𝒜 (f a) (f.map_mem ha) hd ≫ Proj.map f hf =
    Proj.awayι 𝒜 (f a) (f.map_mem ha) hd ≫ 𝟙 _
  rw [Category.comp_id, Proj.awayι_comp_map f hf hd a ha]
  have hdeg : u ^ (d : ℕ) ∈ 𝒜 0 := by
    simpa using SetLike.pow_mem_graded (d : ℕ) hu
  have heq : f a = a * u ^ (d : ℕ) := h d a ha
  have hmaps : Away.map f a = awayMap 𝒜 hdeg heq := by
    ext x
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 ha x
    rw [Away.map_mk, awayMap_mk]
    have hnum : f x = x * (u ^ (d : ℕ)) ^ n := by
      rw [h _ _ hx, smul_eq_mul, mul_comm n (d : ℕ), pow_mul]
    simp only [Away.val_mk, hnum]
  rw [hmaps]
  exact Proj.SpecMap_awayMap_awayι 𝒜 ha hd hdeg heq

/-- Two graded coordinate maps that differ by degree-wise scaling induce the same
map on Proj when the unscaled map is an isomorphism. -/
theorem proj_map_eq_of_degree_scaling {B τ : Type u} [CommRing B]
    [SetLike τ B] [AddSubgroupClass τ B] (ℬ : ℕ → τ) [GradedRing ℬ]
    (f g : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (j : ℬ →+*ᵍ 𝒜) (hgj : Function.RightInverse j g) (hjg : Function.LeftInverse j g)
    (u : B) (hu : u ∈ ℬ 0) (h : ∀ i a, a ∈ 𝒜 i → f a = g a * u ^ i) :
    Proj.map f hf = Proj.map g hg := by
  let e := Proj.mapIso g j hgj hjg
  have hj : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map j :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective j hjg.surjective
  have hc : Proj.map f hf ≫ e.inv = 𝟙 _ := by
    rw [show e.inv = Proj.map j hj from Proj.mapIso_inv g j hgj hjg, ← Proj.map_comp]
    exact proj_map_eq_id_of_degree_scaling ℬ (f.comp j) _ u hu fun n a ha =>
      (h n (j a) (j.map_mem ha)).trans (congrArg (· * u ^ n) (hgj a))
  calc
    Proj.map f hf = (Proj.map f hf ≫ e.inv) ≫ e.hom := by simp
    _ = Proj.map g hg := by
      rw [hc, Category.id_comp]
      exact Proj.mapIso_hom g j hgj hjg

end DKInequality
