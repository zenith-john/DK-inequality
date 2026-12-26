module

public import DKInequality.FourfoldJetTransversality
public import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-! Simultaneous choice of general coefficients by absolute differentials. -/

open KaehlerDifferential TauCeti Module
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false in
/-- A transcendence basis of a characteristic-zero field gives a basis
of absolute differentials, also for infinite transcendence degree. -/
theorem exists_differential_basis_of_transcendence_basis
    {K ι : Type} [Field K] [CharZero K] {x : ι → K} (h : IsTranscendenceBasis ℚ x) :
    ∃ b : Basis ι K Ω[K⁄ℚ], ∀ i, b i = D ℚ K (x i) := by
  let P := MvPolynomial ι ℚ
  let S := Algebra.adjoin ℚ (Set.range x)
  let F := IntermediateField.adjoin ℚ (Set.range x)
  let e := h.1.aevalEquiv
  let : Algebra P S := e.toAlgHom.toAlgebra
  have : IsScalarTower ℚ P S := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Algebra.FormallyEtale P S :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId P S) e.bijective)
  have : Algebra.FormallyEtale S F :=
    .of_isLocalization (nonZeroDivisors S)
  have : Algebra.IsAlgebraic F K := h.isAlgebraic_field
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.comp S F K
  let b := kaehlerBasisOfFormallyEtale ℚ P S (mvPolynomialBasis ℚ ι)
  refine ⟨kaehlerBasisOfFormallyEtale ℚ S K b, fun i ↦ ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, show b i = _ from
    kaehlerBasisOfFormallyEtale_apply ℚ P S (mvPolynomialBasis ℚ ι) i,
    mvPolynomialBasis_apply, map_D, map_D]
  change D ℚ K (algebraMap S K (e (MvPolynomial.X i))) = _
  rw [show algebraMap S K (e (MvPolynomial.X i)) = x i from
    (h.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)]

open Cardinal in
/-- There are infinitely many independent absolute differential directions
in the complex ground field. -/
theorem exists_complex_differential_basis :
    ∃ (s : Set ℂ) (b : Basis s ℂ Ω[ℂ⁄ℚ]), Infinite s ∧ ∀ i, b i = D ℚ ℂ i.val := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨b, hb⟩ := exists_differential_basis_of_transcendence_basis hs
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hs mk_le_aleph0 hC
  exact ⟨s, b, aleph0_le_mk_iff.mp (he ▸ hC.le), hb⟩

/-- The sequence of absolute and relative differentials of a smooth chart
splits on the left. This lets scalar derivations act on chart functions. -/
theorem exists_absolute_differential_retraction
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [IsScalarTower ℚ ℂ R]
    [Algebra.FormallySmooth ℂ R] :
    ∃ l : Ω[R⁄ℚ] →ₗ[R] R ⊗[ℂ] Ω[ℂ⁄ℚ],
      l ∘ₗ mapBaseChange ℚ ℂ R = LinearMap.id := by
  have hi : Function.Injective (mapBaseChange ℚ ℂ R) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℚ ℂ R z).mp hz
    rw [Subsingleton.elim y 0, map_zero]
  exact (((exact_mapBaseChange_map ℚ ℂ R).split_tfae'.out 1 2 rfl rfl).mp
    ⟨hi, Module.projective_lifting_property _ _ (map_surjective ℚ ℂ R)⟩).2

set_option backward.isDefEq.respectTransparency false in
/-- Choose coefficients simultaneously for finitely many smooth affine
charts. Each parameter has a derivation on each chart differentiating
that parameter alone and killing all the prescribed chart functions. -/
theorem exists_independent_chart_parameters
    {J T ι : Type} [Fintype J] [Fintype T] [Fintype ι] [DecidableEq ι]
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra ℚ (R j)]
    [∀ j, Algebra ℂ (R j)] [∀ j, IsScalarTower ℚ ℂ (R j)]
    [∀ j, Algebra.FormallySmooth ℂ (R j)] (r : ∀ j, T → R j) :
    ∃ c : ι → ℂ, ∀ j, ∃ d : ι → Derivation ℚ (R j) (R j),
      (∀ i t, d i (r j t) = 0) ∧
      (∀ i m, d i (algebraMap ℂ (R j) (c m)) = if m = i then 1 else 0) := by
  classical
  obtain ⟨s, b, hs, hb⟩ := exists_complex_differential_basis
  choose l hl using fun j ↦ exists_absolute_differential_retraction (R j)
  let u (j : J) (t : T) := (b.baseChange (R j)).repr (l j (D ℚ (R j) (r j t)))
  let F : Finset s := Finset.univ.biUnion fun j ↦ Finset.univ.biUnion fun t ↦ (u j t).support
  let e : ι ↪ ↥((↑F : Set s)ᶜ) := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans ((F.finite_toSet.infinite_compl).natEmbedding _))
  let a (i : ι) := (e i).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  refine ⟨fun i ↦ (a i).val, fun j ↦ ?_⟩
  let B := b.baseChange (R j)
  let d (i : ι) := ((B.coord (a i)).comp (l j)).compDer (D ℚ (R j))
  refine ⟨d, fun i t ↦ ?_, fun i m ↦ ?_⟩
  · change u j t (a i) = 0
    by_contra h
    have hmem : a i ∈ F := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩⟩
    exact (e i).property hmem
  · have hD : D ℚ (R j) (algebraMap ℂ (R j) (a m).val) =
        mapBaseChange ℚ ℂ (R j) (B (a m)) := by
      rw [show B = b.baseChange (R j) from rfl, Basis.baseChange_apply,
        mapBaseChange_tmul, one_smul, hb, map_D]
    change B.coord (a i) (l j (D ℚ (R j) (algebraMap ℂ (R j) (a m).val))) = _
    have hb' : l j (mapBaseChange ℚ ℂ (R j) (B (a m))) = B (a m) :=
      LinearMap.congr_fun (hl j) _
    rw [hD, hb', Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
    simp only [ha.eq_iff]


/-- Absolute derivations need not preserve a point ideal, but they always
carry its square into the ideal. Dual derivations therefore certify linear
independence in the cotangent space over the residue field. -/
theorem linearIndependent_cotangent_of_dual_derivations
    {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι] [DecidableEq ι]
    (P : Ideal R) [P.IsMaximal] (f : ι → R) (hf : ∀ i, f i ∈ P)
    (d : ι → Derivation ℚ R R) (g : R) (hg : g ∉ P)
    (hd : ∀ i j, d i (f j) = if j = i then g else 0) :
    LinearIndependent (R ⧸ P) (fun i ↦ P.toCotangent ⟨f i, hf i⟩) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := P)).comp_left c
  let w (j : ι) : P := ⟨f j, hf j⟩
  have hsq : ∑ j, a j * f j ∈ P ^ 2 := by
    have h : P.toCotangent (∑ j, a j • w j) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact hc
    have h' := (P.toCotangent_eq_zero _).mp h
    simpa only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul, w] using h'
  have hmem := (d i).apply_mem_of_mem_sq hsq
  rw [map_sum] at hmem
  simp only [Derivation.leibniz, smul_eq_mul, hd, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hmem
  have hi : a i * g ∈ P := by
    have hh : ∑ j, f j * d i (a j) ∈ P :=
      P.sum_mem fun j _ ↦ P.mul_mem_right _ (hf j)
    simpa using P.sub_mem hmem hh
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.IsPrime.mem_or_mem inferInstance hi).resolve_right hg)

set_option backward.isDefEq.respectTransparency false in
/-- In the expected dimension, the dual derivations give the affine
first-order spanning condition for the vertex. -/
theorem le_span_sup_square_of_dual_derivations
    {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (P : Ideal R) [P.IsMaximal] (f : ι → R) (hf : ∀ i, f i ∈ P)
    (hcard : Fintype.card ι = finrank (R ⧸ P) P.Cotangent)
    (d : ι → Derivation ℚ R R) (g : R) (hg : g ∉ P)
    (hd : ∀ i j, d i (f j) = if j = i then g else 0) :
    P ≤ Ideal.span (Set.range f) ⊔ P ^ 2 := by
  let : Field (R ⧸ P) := Ideal.Quotient.field _
  have hli := linearIndependent_cotangent_of_dual_derivations P f hf d g hg hd
  have hs := hli.span_eq_top_of_card_eq_finrank hcard
  intro x hx
  have hx' : P.toCotangent ⟨x, hx⟩ ∈ Submodule.span (R ⧸ P)
      (Set.range fun i ↦ P.toCotangent ⟨f i, hf i⟩) := hs.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx'
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := P)).comp_left c
  let w (j : ι) : P := ⟨f j, hf j⟩
  have h : P.toCotangent ⟨x, hx⟩ = P.toCotangent (∑ j, a j • w j) := by
    simp only [map_sum, map_smul]
    exact hc.symm
  have hm : x - ∑ j, a j * f j ∈ P ^ 2 := by
    simpa only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul, w] using P.toCotangent_eq.mp h
  exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_range_iff_exists_fun.mpr ⟨a, rfl⟩,
    _, hm, add_sub_cancel _ _⟩

/-- One coefficient matrix works on all smooth charts. For each generating
section there are derivations dual to the six entries up to that section. -/
theorem exists_general_affine_matrix
    {J T : Type} [Fintype J] [Fintype T]
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra ℚ (R j)]
    [∀ j, Algebra ℂ (R j)] [∀ j, IsScalarTower ℚ ℂ (R j)]
    [∀ j, Algebra.FormallySmooth ℂ (R j)] (r : ∀ j, T → R j) :
    ∃ c : MatrixEntry → T → ℂ, ∀ j,
      let f (p : MatrixEntry) := ∑ t, algebraMap ℂ (R j) (c p t) * r j t
      ∀ t, ∃ d : MatrixEntry → Derivation ℚ (R j) (R j),
        ∀ p q, d p (f q) = if q = p then r j t else 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_independent_chart_parameters (ι := MatrixEntry × T) R r
  refine ⟨fun p t ↦ c (p, t), fun j ↦ ?_⟩
  intro f t
  obtain ⟨d, hd, hd'⟩ := hc j
  refine ⟨fun p ↦ d (p, t), ?_⟩
  intro p q
  simp only [f, map_sum, Derivation.leibniz, hd, hd', smul_eq_mul, mul_zero, zero_add,
    Prod.mk.injEq]
  by_cases h : q = p <;> simp [h, mul_ite]

end DKInequality.ProjectiveFourfold
