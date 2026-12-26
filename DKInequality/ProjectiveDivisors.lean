module

public import DKInequality.Threshold
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Scheme.Regular
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-! Global sections on a proper roof and the strict canonical comparisons. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

public section

namespace DKInequality

universe u

variable {k : Type u} [Field k] {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]

private theorem principalDivisor_eq_zero_of_global_regular
    (s : W ⟶ Spec (.of k)) [UniversallyClosed s]
    {g : Additive W.functionFieldˣ} {a : Γ(W, ⊤)}
    (ha : W.germToFunctionField ⊤ a = (Additive.toMul g : W.functionFieldˣ).val) :
    (WeilDivisor.OrderSystem.ofScheme W).principalDivisor g = 0 := by
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact (Units.ne_zero (Additive.toMul g)) ha.symm
  obtain ⟨b, hb⟩ := (isField_of_universallyClosed k s).mul_inv_cancel ha₀
  have hu : IsUnit a := ⟨⟨a, b, hb, (mul_comm b a).trans hb⟩, rfl⟩
  apply WeilDivisor.ext
  intro x
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, WeilDivisor.coeff_zero, ← ha]
  exact (TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_eq_zero_iff
    ha₀ trivial x.property).mpr (by rw [W.basicOpen_of_isUnit hu]; trivial)

/-- Every effective principal divisor on a universally closed integral normal Noetherian
scheme over a field is zero. TauCeti's algebraic Hartogs theorem makes the rational function
regular, and mathlib's field theorem makes the nonzero global function a unit. -/
theorem eq_zero_of_nonneg_principal [IsNormalScheme W]
    (s : W ⟶ Spec (.of k)) [UniversallyClosed s] {D : SchemeWeilDivisor W} (hD : 0 ≤ D)
    (hprincipal : D ∈ (WeilDivisor.OrderSystem.ofScheme W).principalSubgroup) : D = 0 := by
  obtain ⟨g, rfl⟩ := (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp hprincipal
  have horders (x : CodimensionOnePoint W) :
      0 ≤ W.ord (Additive.toMul g : W.functionFieldˣ).val x := by
    simpa only [WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply] using
      WeilDivisor.nonneg_iff _ |>.mp hD x
  obtain ⟨a, ha⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme
      (U := (⊤ : W.Opens)) (fun x _ ↦ horders x)
  exact principalDivisor_eq_zero_of_global_regular s ha

/-- A positive difference on a proper normal roof gives a strict comparison on that roof. -/
theorem canonicalLT_of_positive_difference_on_roof [IsNormalScheme W]
    (s : W ⟶ Spec (.of k)) [IsProper s] {kx ky f : SchemeWeilDivisor W}
    (h : ky - kx = f) (hf : 0 < f) :
    CanonicalLT (WeilDivisor.OrderSystem.ofScheme W) kx ky :=
  canonicalLT_of_difference _ h hf.le fun hprincipal ↦
    hf.ne' (eq_zero_of_nonneg_principal s hf.le hprincipal)

/-- The fourfold discrepancy calculation gives strict comparison on a proper normal roof. -/
theorem fourfold_strict_K_on_proper_roof [IsNormalScheme W]
    (s : W ⟶ Spec (.of k)) [IsProper s] {kx ky kz ku e f : SchemeWeilDivisor W}
    (hz : ku = kz + e + e) (hx : ku = kx + e) (hy : ky = kz + (e + f)) (hf : 0 < f) :
    CanonicalLT (WeilDivisor.OrderSystem.ofScheme W) kx ky :=
  canonicalLT_of_positive_difference_on_roof s (fourfold_canonical_difference hz hx hy) hf

/-- The threefold discrepancy calculation gives strict comparison on a proper normal roof. -/
theorem threefold_strict_K_on_proper_roof [IsNormalScheme W]
    (s : W ⟶ Spec (.of k)) [IsProper s] {kx ky ku kw p₀ p f : SchemeWeilDivisor W}
    (hβ : ku = kx + p₀) (hu : kw = ku + f) (hq : kw = ky + p)
    (hp₀ : p₀ = p + f) (hf : 0 < f) :
    CanonicalLT (WeilDivisor.OrderSystem.ofScheme W) kx ky :=
  canonicalLT_of_positive_difference_on_roof s (threefold_canonical_difference hβ hu hq hp₀)
    (add_pos hf hf)

variable [∀ x : CodimensionOnePoint W, IsDiscreteValuationRing (W.presheaf.stalk (x : W))]

/-- An effective divisor with a one-dimensional space of rational sections over the
global field is the unique effective divisor in its linear equivalence class. -/
theorem eq_of_effective_of_finrank_sections_eq_one
    (s : W ⟶ Spec (.of k)) [UniversallyClosed s] {A D : SchemeWeilDivisor W}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hlin : (WeilDivisor.OrderSystem.ofScheme W).LinearlyEquivalent A D)
    (hfin : Module.finrank Γ(W, ⊤) (SchemeWeilDivisor.sections A ⊤) = 1) : D = A := by
  let S := WeilDivisor.OrderSystem.ofScheme W
  obtain ⟨g, hg⟩ := (WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor
    S).mp hlin.symm
  have hD' : D = A + S.principalDivisor g := by rw [hg, add_comm, sub_add_cancel]
  have horders := (SchemeWeilDivisor.add_principalDivisor_nonneg_iff A g).mp (hD' ▸ hD)
  let ρ := Scheme.rationalFunctionsEquiv (⊤ : W.Opens)
  let q := Scheme.Modules.Hom.app (Scheme.toRationalFunctions W) ⊤ (1 : Γ(W, ⊤))
  have hρq : ρ q = 1 := by
    dsimp [ρ, q]
    rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app, map_one]
  let one : SchemeWeilDivisor.sections A ⊤ :=
    ⟨q, (SchemeWeilDivisor.nonneg_iff_one_mem_sections A).mp hA⟩
  have hone : one ≠ 0 := by
    intro h
    have hq : q = 0 := congrArg Subtype.val h
    rw [hq, map_zero] at hρq
    exact zero_ne_one hρq
  let rationalSection : SchemeWeilDivisor.sections A ⊤ :=
    ⟨ρ.symm (Additive.toMul g : W.functionFieldˣ).val,
      SchemeWeilDivisor.rationalFunctionsEquiv_symm_mem_sections (fun x _ ↦ horders x)⟩
  let _ : Field Γ(W, ⊤) := (isField_of_universallyClosed k s).toField
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin hone rationalSection
  have hc' := congrArg (fun t : SchemeWeilDivisor.sections A ⊤ ↦ ρ t.val) hc
  change ρ (c • q) = ρ (ρ.symm (Additive.toMul g : W.functionFieldˣ).val) at hc'
  rw [map_smul, hρq, LinearEquiv.apply_symm_apply, Algebra.smul_def, mul_one,
    RingHom.algebraMap_toAlgebra] at hc'
  rw [hD', principalDivisor_eq_zero_of_global_regular s hc', add_zero]

/-- On the surface resolution, the one-dimensional space of sections gives the
inclusion of supports used before applying rigidity. -/
theorem surface_support_inclusion_of_finrank_sections_eq_one
    (s : W ⟶ Spec (.of k)) [UniversallyClosed s] {A B E : SchemeWeilDivisor W}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hlin : (WeilDivisor.OrderSystem.ofScheme W).LinearlyEquivalent A (B + E))
    (hfin : Module.finrank Γ(W, ⊤) (SchemeWeilDivisor.sections A ⊤) = 1) :
    B.support ⊆ A.support :=
  surface_support_inclusion _ hB hE hlin fun _ hD he ↦
    eq_of_effective_of_finrank_sections_eq_one s hA hD he hfin

/-- The K-inequality on the roof implies the inclusion of relative canonical supports,
given effectivity and the one-dimensional space of sections on the source side. -/
theorem surface_support_inclusion_of_canonicalLE
    (s : W ⟶ Spec (.of k)) [UniversallyClosed s] {kx ky kw : SchemeWeilDivisor W}
    (hK : CanonicalLE (WeilDivisor.OrderSystem.ofScheme W) kx ky)
    (hA : 0 ≤ kw - kx) (hB : 0 ≤ kw - ky)
    (hfin : Module.finrank Γ(W, ⊤) (SchemeWeilDivisor.sections (kw - kx) ⊤) = 1) :
    (kw - ky).support ⊆ (kw - kx).support := by
  let S := WeilDivisor.OrderSystem.ofScheme W
  obtain ⟨E, hE, hlin⟩ := hK
  have hdiff : S.LinearlyEquivalent (kw - kx) (kw - ky + E) := by
    rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff]
    rw [show (kw - kx) - (kw - ky + E) = ky - (kx + E) by abel]
    exact (WeilDivisor.OrderSystem.linearlyEquivalent_iff S).mp hlin.symm
  exact surface_support_inclusion_of_finrank_sections_eq_one s hA hB hE hdiff hfin

end DKInequality
