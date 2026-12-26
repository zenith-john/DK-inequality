module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-! Top forms on a product of two standard smooth affine charts. -/

open KaehlerDifferential TensorProduct
open scoped TensorProduct

public section
namespace DKInequality

universe u

theorem top_wedge_of_spanning {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (x : Fin n → M) (h : Submodule.span R (Set.range x) = ⊤)
    (w : ⋀[R]^n M) : ∃ r : R, r • exteriorPower.ιMulti R n x = w := by
  let b := Pi.basisFun R (Fin n)
  let f := b.constr R x
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp ((b.constr_range R).trans h)
  obtain ⟨v, rfl⟩ := exteriorPower.map_surjective (n := n) hs w
  obtain ⟨r, rfl⟩ := b.exists_smul_ιMulti_eq v
  refine ⟨r, ?_⟩
  rw [map_smul, exteriorPower.map_apply_ιMulti]
  simp [f, Function.comp_def]

variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

theorem standardSmooth_differential_generators (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] (n : ℕ) [h : Algebra.IsStandardSmoothOfRelativeDimension n k R] :
    ∃ x : Fin n → R, Submodule.span R (Set.range (fun i ↦ D k R (x i))) = ⊤ := by
  classical
  obtain ⟨ι, σ, _, _, P, rfl⟩ := h.out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  have hc : Fintype.card ((Set.range P.map)ᶜ : Set ι) = P.dimension := by
    simp only [Fintype.card_compl_set, Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
      Set.card_range_of_injective P.map_inj]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i ↦ P.val (e.symm i), ?_⟩
  simpa only [Module.Basis.coe_reindex, Function.comp_def,
    Algebra.SubmersivePresentation.basisKaehler_apply] using (P.basisKaehler.reindex e).span_eq

private theorem map_differential_mem {n : ℕ} (x : Fin n → R)
    (hx : Submodule.span R (Set.range (fun i ↦ D k R (x i))) = ⊤)
    (φ : R →ₐ[k] T) (L : Submodule T Ω[T⁄k])
    (h : ∀ i, D k T (φ (x i)) ∈ L) (r : R) : D k T (φ r) ∈ L := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  let M := (L.restrictScalars R).comap (KaehlerDifferential.map k k R T)
  have hm : Submodule.span R (Set.range (fun i ↦ D k R (x i))) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change KaehlerDifferential.map k k R T (D k R (x i)) ∈ L
    rw [KaehlerDifferential.map_D]
    exact h i
  rw [hx] at hm
  have ht : KaehlerDifferential.map k k R T (D k R r) ∈ L := hm Submodule.mem_top
  rw [KaehlerDifferential.map_D] at ht
  exact ht

set_option maxHeartbeats 800000 in
/-- One wedge with the coordinates of the first factor followed by those
of the second generates all top forms. No choice of basis on the product
is needed. -/
theorem product_top_forms (k R S : Type u) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (n m : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n k R]
    [Algebra.IsStandardSmoothOfRelativeDimension m k S] :
    ∃ (x : Fin n → R) (y : Fin m → S), ∀ w : ⋀[R ⊗[k] S]^(n+m) Ω[R ⊗[k] S⁄k],
      ∃ r : R ⊗[k] S, r • exteriorPower.ιMulti (R ⊗[k] S) (n+m)
        (Fin.append (fun i ↦ D k (R ⊗[k] S) (x i ⊗ₜ[k] 1))
          (fun j ↦ D k (R ⊗[k] S) (1 ⊗ₜ[k] y j))) = w := by
  obtain ⟨x, hx⟩ := standardSmooth_differential_generators k R n
  obtain ⟨y, hy⟩ := standardSmooth_differential_generators k S m
  let d := D k (R ⊗[k] S)
  let v := Fin.append (fun i ↦ d (x i ⊗ₜ[k] 1)) (fun j ↦ d (1 ⊗ₜ[k] y j))
  let L := Submodule.span (R ⊗[k] S) (Set.range v)
  refine ⟨x, y, top_wedge_of_spanning v ?_⟩
  have hl (r : R) : d (r ⊗ₜ[k] 1) ∈ L := by
    refine map_differential_mem (k := k) (T := R ⊗[k] S) x hx Algebra.TensorProduct.includeLeft L (fun i ↦ ?_) r
    exact Submodule.subset_span ⟨Fin.castAdd m i, by simp [v, d]⟩
  have hr (s : S) : d (1 ⊗ₜ[k] s) ∈ L := by
    refine map_differential_mem (k := k) (T := R ⊗[k] S) y hy Algebra.TensorProduct.includeRight L (fun j ↦ ?_) s
    exact Submodule.subset_span ⟨Fin.natAdd n j, by simp [v, d]⟩
  refine top_unique ?_
  rw [← KaehlerDifferential.span_range_derivation k (R ⊗[k] S), Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  change d z ∈ L
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
  | tmul a b =>
    rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : S)) * ((1 : R) ⊗ₜ[k] b) by simp,
      Derivation.leibniz]
    exact L.add_mem (L.smul_mem _ (hr b)) (L.smul_mem _ (hl a))

end DKInequality
