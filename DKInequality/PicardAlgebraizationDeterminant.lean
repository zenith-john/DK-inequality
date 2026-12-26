module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Ideal.UFD
public import TauCeti.RingTheory.Localization.Ideal
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.SerreCondition.Normal

/-! A local determinant calculation for the extension of rank-one images.
For a free presentation of an ideal with free kernel, wedging a vector with
a basis of the kernel gives a primitive linear functional. For a height-one
prime its ratio with the original presentation generates the prime. -/

open Module
open scoped Pointwise

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {R B : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [IsIntegrallyClosed R] [AddCommGroup B] [Module R B]

/-- Divisibility can be tested after clearing a denominator at each
height-one prime of a normal domain. -/
theorem dvd_of_height_one {a b : R} (hb : b ≠ 0)
    (h : ∀ q : Ideal R, ∀ [q.IsPrime], q.height = 1 → ∃ s ∉ q, b ∣ s * a) : b ∣ a := by
  rw [← Ideal.mem_span_singleton]
  by_contra hab
  have hS : Module.SatisfiesSerreS 2 R R :=
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed fun p _ ↦
      ⟨inferInstance, isIntegrallyClosed_of_isLocalization _ p.primeCompl
        p.primeCompl_le_nonZeroDivisors⟩
  obtain ⟨P, hPass, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
    (Ideal.Quotient.mk (Ideal.span {b}) a) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have := hPass.isPrime
  have hp := hS.height_eq_one_of_isAssociatedPrime_quotient_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hb) hPass
  obtain ⟨s, hs, hd⟩ := h P hp
  exact hs (hle (TauCeti.Ideal.Quotient.mem_colon_singleton_mk.mpr
    (Ideal.mem_span_singleton.mpr hd)))

section Cofactors
variable {n : ℕ} (f : B →ₗ[R] R) (b : Basis (Fin (n+1)) R B)
  (k : Basis (Fin n) R (LinearMap.ker f))

private def cofactor : B →ₗ[R] R :=
  b.det.toMultilinearMap.toLinearMap
    (Fin.cons 0 ((LinearMap.ker f).subtype ∘ k)) 0

omit [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
private theorem cofactor_apply (x : B) :
    cofactor f b k x = b.det (Fin.cons x ((LinearMap.ker f).subtype ∘ k)) := by
  unfold cofactor
  rw [MultilinearMap.toLinearMap_apply]
  have he : Function.update (Fin.cons (0 : B) ((LinearMap.ker f).subtype ∘ k) :
      Fin (n+1) → B) 0 x = Fin.cons x ((LinearMap.ker f).subtype ∘ k) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he]
  rfl

omit [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
private theorem cofactor_ker : (cofactor f b k).comp (LinearMap.ker f).subtype = 0 := by
  apply k.ext
  intro j
  rw [LinearMap.comp_apply, cofactor_apply, LinearMap.zero_apply]
  apply b.det.map_eq_zero_of_eq _ (i := 0) (j := j.succ)
  · simp
  · exact (Fin.succ_ne_zero _).symm

omit [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
private theorem proportional (x y : B) :
    cofactor f b k x * f y = cofactor f b k y * f x := by
  let z : LinearMap.ker f := ⟨f y • x - f x • y, by
    simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_comm, sub_self]⟩
  have h : cofactor f b k (f y • x - f x • y) = 0 :=
    LinearMap.congr_fun (cofactor_ker f b k) z
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h
  rw [mul_comm, h, mul_comm]

omit [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
private theorem cofactor_avoids (q : Ideal R) [hq : q.IsPrime]
    (x : B) (s : R) (hs : s ∉ q) (hx : ∀ y, f x ∣ s * f y) :
    cofactor f b k x ∉ q := by
  let v : Fin (n+1) → B := Fin.cons x ((LinearMap.ker f).subtype ∘ k)
  let g := b.constr R v
  have hg : cofactor f b k x = LinearMap.det g := by
    have h : g ∘ b = v := funext fun j ↦ b.constr_basis R v j
    rw [cofactor_apply]
    change b.det v = _
    rw [← h, b.det_comp, b.det_self, mul_one]
  have hsub : g.comp (k.constr R (fun j ↦ b j.succ)) = (LinearMap.ker f).subtype := by
    apply k.ext
    intro j
    simp [g,v]
  have hr (y : B) : ∃ z, g z = s • y := by
    obtain ⟨a,ha⟩ := hx y
    let w : LinearMap.ker f := ⟨s • y - a • x, by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ha, mul_comm, sub_self]⟩
    refine ⟨(k.constr R (fun j ↦ b j.succ)) w + a • b 0, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, hsub, map_smul]
    have h : g (b 0) = x := by simp [g,v]
    rw [h]
    exact sub_add_cancel _ _
  choose z hz using fun j ↦ hr (b j)
  have hgz : g.comp (b.constr R z) = s • (1 : B →ₗ[R] B) := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, b.constr_basis, hz]
    rfl
  let : Module.Free R B := Module.Free.of_basis b
  let : Module.Finite R B := Module.Finite.of_basis b
  intro hd
  have hmem : LinearMap.det (g.comp (b.constr R z)) ∈ q := by
    rw [LinearMap.det_comp, ← hg]
    exact q.mul_mem_right _ hd
  rw [hgz, LinearMap.det_smul, map_one, mul_one] at hmem
  exact hs (hq.mem_of_pow_mem _ hmem)

private theorem primitive (q : Ideal R) [q.IsPrime] (hq : q.height = 1) :
    ∃ x, cofactor f b k x ∉ q := by
  let J : Ideal R := LinearMap.range f
  let S := Localization.AtPrime q
  let : IsPrincipalIdealRing S :=
    IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one hq.le S
  obtain ⟨a,ha : J.map (algebraMap R S) = Ideal.span {a}⟩ :=
    IsPrincipalIdealRing.principal (J.map (algebraMap R S))
  obtain ⟨u,hu,he⟩ := J.exists_mem_map_eq_span_singleton q.primeCompl ha
  obtain ⟨x,rfl⟩ := (show u ∈ LinearMap.range f from hu)
  obtain ⟨s,hs,hd⟩ := Ideal.exists_notMem_smul_le_span_singleton_of_map_le
    (P := q) S (IsNoetherian.noetherian J) he.le
  refine ⟨x, cofactor_avoids f b k q x s hs fun y ↦ Ideal.mem_span_singleton.mp ?_⟩
  exact hd (Submodule.smul_mem_pointwise_smul (f y) s J (LinearMap.mem_range_self f y))

/-- A height-one prime with a free resolution of length one is principal.
The equation is the ratio of the presentation with its cofactor vector. -/
theorem principal_of_presentation
    (p : Ideal R) [hp : p.IsPrime] (hd : p.height = 1) (hf : LinearMap.range f = p)
    (b : Basis (Fin (n+1)) R B) (k : Basis (Fin n) R (LinearMap.ker f)) :
    p.IsPrincipal := by
  obtain ⟨x,hx⟩ := primitive f b k p hd
  let d := cofactor f b k
  have hx0 : d x ≠ 0 := fun e ↦ hx (show d x ∈ p by rw [e]; exact p.zero_mem)
  have hs : d x ∣ f x := by
    refine dvd_of_height_one hx0 fun q hq he ↦ ?_
    obtain ⟨y,hy⟩ := primitive f b k q he
    exact ⟨d y,hy,f y, proportional f b k y x⟩
  obtain ⟨a,ha⟩ := hs
  have ha' : a ∈ p :=
    (hp.mem_or_mem (show d x * a ∈ p by rw [← ha, ← hf]; exact LinearMap.mem_range_self f x)).resolve_left hx
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem p).mpr ha')⟩
  rw [← hf]
  rintro _ ⟨y,rfl⟩
  refine Ideal.mem_span_singleton'.mpr ⟨d y, mul_left_cancel₀ hx0 ?_⟩
  rw [← mul_assoc, mul_comm (d x), mul_assoc, ← ha]
  exact proportional f b k y x

end Cofactors


section Regular

open CategoryTheory IsLocalRing
variable {S : Type} [CommRing S] [IsRegularLocalRing S]

/-- For a nonmaximal prime on a regular local threefold, the quotient
has positive depth, so the ideal has projective dimension at most one. -/
private theorem prime_bound (hdim : ringKrullDim S ≤ 3)
    (p : Ideal S) [hp : p.IsPrime] (hn : p ≠ maximalIdeal S) :
    HasProjectiveDimensionLE (ModuleCat.of S p) 1 := by
  let M := ModuleCat.of S (S ⧸ p)
  obtain ⟨x,hxm,hxp⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) hn)
  have hx : IsSMulRegular (S ⧸ p) x := by
    intro a b h
    apply mul_left_cancel₀ (show (Ideal.Quotient.mk p x) ≠ 0 by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    exact h
  have hdepth : (1 : WithBot ℕ∞) ≤ depth M := by
    apply WithBot.coe_le_coe.mpr
    rw [← depth_quotSMulTop_succ_eq_depth hx hxm]
    exact le_add_self
  have hfinite : projectiveDimension M ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt ((projectiveDimension_le_iff M 3).mpr
      (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE (n := 3) (by simpa using hdim) M))
      (by exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 3)))
  have he : projectiveDimension M + 1 ≤ (2 : WithBot ℕ∞) + 1 := by
    apply le_trans (add_le_add_right hdepth (projectiveDimension M))
    rw [ModuleCat.projectiveDimension_add_depth_eq_depth M hfinite]
    apply le_trans depth_le_supportDim
    rw [Module.supportDim_self_eq_ringKrullDim]
    norm_num
    exact hdim
  have h₂ : HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ p)) (1+1) :=
    (projectiveDimension_le_iff M _).mp (by simpa using ENat.WithBot.add_le_add_one_right_iff.mp he)
  have h₁ := (LinearMap.hasProjectiveDimensionLE_succ_iff_ker
    (f := p.mkQ) (Submodule.mkQ_surjective p) 1).mp h₂
  rwa [Submodule.ker_mkQ] at h₁

/-- Local factoriality in dimension at most three, by the determinant of
the length-one free presentation of a height-one prime. -/
theorem factorial_of_dim_le_three (hdim : ringKrullDim S ≤ 3) :
    UniqueFactorizationMonoid S := by
  by_cases hsmall : ringKrullDim S ≤ 2
  · exact TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hsmall
  apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
  intro p hp hd
  have hn : p ≠ maximalIdeal S := by
    rintro rfl
    apply hsmall
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hd]
    norm_num
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' S p
  have hK := (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hg 0).mp
    (prime_bound hdim p hn)
  have hproj : Module.Projective S (LinearMap.ker g) := (IsProjective.iff_projective _).mpr
    ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hK)
  let f := p.subtype.comp g
  have hk : LinearMap.ker f = LinearMap.ker g := by ext x; simp [f]
  have hf : LinearMap.range f = p := by
    unfold f
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hg,
      Submodule.map_top, Submodule.range_subtype]
  have hfree : Module.Free S (LinearMap.ker f) := by
    rw [hk]
    exact Module.free_of_flat_of_isLocalRing
  have hprank : finrank S p = 1 := by
    have hu := LinearMap.finrank_le_finrank_of_injective p.subtype_injective
    rw [Module.finrank_self] at hu
    have hne : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr
      (p.ne_bot_of_height_eq_one hd)
    exact le_antisymm hu (Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hne))
  have hr : finrank S (LinearMap.ker f) + 1 = finrank S (Fin n → S) := by
    have e := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [LinearEquiv.finrank_eq f.quotKerEquivRange, hf, hprank, add_comm] at e
    exact e
  let b := (Module.finBasis S (Fin n → S)).reindex (Fin.castOrderIso hr.symm).toEquiv
  exact principal_of_presentation f p hd hf b (Module.finBasis S (LinearMap.ker f))

end Regular
end DKInequality.PicardAlgebraization
