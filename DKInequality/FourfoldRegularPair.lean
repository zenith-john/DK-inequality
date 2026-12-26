module

public import DKInequality.FourfoldFlagIdentity
public import DKInequality.ThreefoldFirstResolutionSmooth
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Regular.Pair
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A two-equation Jacobian criterion for the fourfold blowup centers. -/

open AlgebraicGeometry CategoryTheory IsLocalRing RingTheory.Sequence
open TauCeti.AlgebraicGeometry
open scoped Pointwise

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {R : Type} [CommRing R] [Algebra ℚ R] {a b : R}

/-- The first equation admits a dual derivative. On its zero locus the
second equation has a nonvanishing tangential derivative at their common zeros. -/
@[expose] def IndependentPair (a b : R) : Prop :=
  ∃ d e : Derivation ℚ R R, d a = 1 ∧ e a = 0 ∧
    ∀ P : Ideal R, P.IsPrime → a ∈ P → b ∈ P → e b ∉ P

private theorem IndependentPair.parameters (h : IndependentPair a b)
    (P : Ideal R) [P.IsPrime] (ha : a ∈ P) :
    let S := Localization.AtPrime P
    let φ := algebraMap R S
    φ a ∈ maximalIdeal S ∧ φ a ∉ maximalIdeal S ^ 2 ∧
      (b ∈ P → φ b ∉ Ideal.span {φ a} ⊔ maximalIdeal S ^ 2) := by
  obtain ⟨d, e, hd, he, hn⟩ := h
  intro S φ
  refine ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff S P _).mpr ha, ?_, fun hb ↦
    notMem_span_sup_sq_of_derivation P S e ha hb he (hn P inferInstance ha hb)⟩
  have hd' : d a ∉ P := by rw [hd]; exact P.one_notMem
  simpa only [map_zero, Ideal.span_singleton_zero, bot_sup_eq] using
    notMem_span_sup_sq_of_derivation P S d P.zero_mem ha (map_zero _) hd'

theorem IndependentPair.weaklyRegular [IsRegularRing R] (h : IndependentPair a b) :
    IsWeaklyRegular R [a, b] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  constructor
  · intro u v huv
    change a * u = a * v at huv
    apply sub_eq_zero.mp
    apply Ideal.mem_bot.mp
    refine Ideal.mem_of_localization_maximal fun P _ ↦ ?_
    let S := Localization.AtPrime P
    let φ := algebraMap R S
    have ha' : φ a ≠ 0 := by
      by_cases ha : a ∈ P
      · exact fun he ↦ (h.parameters P ha).2.1 (he.symm ▸ zero_mem _)
      · exact (IsLocalization.map_units S (⟨a, ha⟩ : P.primeCompl)).ne_zero
    rw [Ideal.map_bot, Ideal.mem_bot, map_sub, sub_eq_zero]
    exact mul_left_cancel₀ ha' (by rw [← map_mul, ← map_mul, huv])
  · refine TauCeti.isSMulRegular_quotSMulTop_iff.mpr fun u v huv ↦ ?_
    change a * v = b * u at huv
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    refine Ideal.mem_of_localization_maximal fun P _ ↦ ?_
    let S := Localization.AtPrime P
    let φ := algebraMap R S
    rw [Ideal.map_span, Set.image_singleton]
    by_cases ha : a ∈ P
    · obtain ⟨hma, hma', hmb⟩ := h.parameters P ha
      let I := Ideal.span {φ a}
      have : IsRegularLocalRing (S ⧸ I) :=
        TauCeti.IsRegularLocalRing.quotient_span_singleton hma hma'
      let q := Ideal.Quotient.mk I
      have hb' : q (φ b) ≠ 0 := by
        intro he
        have hi : φ b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
        have hb : b ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff S P _).mp
          ((show I ≤ maximalIdeal S by simpa [I] using hma) hi)
        exact hmb hb ((show I ≤ I ⊔ maximalIdeal S ^ 2 from le_sup_left) hi)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (φ u) = 0
      apply (mul_eq_zero.mp _).resolve_left hb'
      rw [← map_mul, ← map_mul, ← huv, map_mul, map_mul,
        show q (φ a) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self _), zero_mul]
    · rw [Ideal.span_singleton_eq_top.mpr
        (IsLocalization.map_units S (⟨a, ha⟩ : P.primeCompl))]
      exact Submodule.mem_top

theorem IndependentPair.regular_quotient [IsRegularRing R] (h : IndependentPair a b) :
    IsRegularRing (R ⧸ Ideal.span {a, b}) where
  isRegularLocalRing_localization P _ := by
    let I := Ideal.span {a, b}
    let Q := P.comap (Ideal.Quotient.mk I)
    let S := Localization.AtPrime Q
    let φ := algebraMap R S
    have hi : I ≤ Q := fun x hx ↦ show Ideal.Quotient.mk I x ∈ P from
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ P.zero_mem
    have ha : a ∈ Q := hi (Ideal.subset_span (by simp))
    have hb : b ∈ Q := hi (Ideal.subset_span (by simp))
    obtain ⟨hma, hma', hmb⟩ := h.parameters Q ha
    have hreg := (regular_quotient_pair_of_parameters hma
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff S Q _).mpr hb) hma' (hmb hb)).1
    have he : I.map φ = Ideal.span {φ a, φ b} := by
      dsimp only [I]
      rw [Ideal.map_span,
        Set.image_insert_eq, Set.image_singleton]
    have hl : IsLocalization P.primeCompl (S ⧸ I.map φ) := by
      rw [← P.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
      exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) Q.primeCompl)
        (S ⧸ I.map (algebraMap R S)))
    exact .of_ringEquiv ((Ideal.quotEquivOfEq he.symm).trans
      (IsLocalization.algEquiv P.primeCompl _ (Localization.AtPrime P)).toRingEquiv)

theorem IndependentPair.formallySmooth_quotient [Algebra ℂ R] [Algebra.Smooth ℂ R]
    (h : IndependentPair a b) : Algebra.FormallySmooth ℂ (R ⧸ Ideal.span {a, b}) := by
  have : IsRegularRing R := TauCeti.IsRegularRing.of_smooth (R := ℂ)
  have := h.regular_quotient
  have : Algebra.FinitePresentation ℂ (R ⧸ Ideal.span {a, b}) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply Algebra.smoothLocus_eq_univ_iff.mp
  refine Set.eq_univ_iff_forall.mpr fun P ↦ ?_
  exact TauCeti.formallySmooth_of_isRegularLocalRing

end DKInequality.ProjectiveFourfold
