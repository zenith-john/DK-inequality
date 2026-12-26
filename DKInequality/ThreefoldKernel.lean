module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Tactic.Ring

/-! The affine kernel in (lem:three-V)(i), where the second section generates the
quotient line bundle and the first section is given by the reduction of `a`. -/

open scoped nonZeroDivisors

@[expose] public section

namespace DKInequality

variable {R : Type*} [CommRing R]

/-- In the local trivialization, the surjection is the row `(a, 1)` reduced modulo
the local equation `t` of the exceptional divisor. -/
def elementaryQuotient (t a : R) : R × R →ₗ[R] R ⧸ Ideal.span ({t} : Set R) :=
  (Algebra.linearMap R (R ⧸ Ideal.span ({t} : Set R))).comp
    (a • LinearMap.fst R R R + LinearMap.snd R R R)

theorem elementaryQuotient_surjective (t a : R) :
    Function.Surjective (elementaryQuotient t a) := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨(0, y), by simp [elementaryQuotient]⟩

/-- The two columns `(1, -a)` and `(0, t)` identify the elementary-transform kernel
with a free module of rank two when the local equation is a nonzerodivisor. -/
noncomputable def elementaryKernelEquiv (t a : R) (ht : t ∈ R⁰) :
    (R × R) ≃ₗ[R] LinearMap.ker (elementaryQuotient t a) := by
  let F : R × R →ₗ[R] R × R :=
    (LinearMap.fst R R R).prod (-a • LinearMap.fst R R R + t • LinearMap.snd R R R)
  have hF (v : R × R) : F v = (v.1, -(a * v.1) + t * v.2) := by
    simp [F]
  have hq (v : R × R) : v ∈ LinearMap.ker (elementaryQuotient t a) ↔
      ∃ y, t * y = a * v.1 + v.2 := by
    change Ideal.Quotient.mk _ (a * v.1 + v.2) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  let lift : (R × R) →ₗ[R] LinearMap.ker (elementaryQuotient t a) :=
    F.codRestrict _ (fun v => by
      rw [hq, hF]
      exact ⟨v.2, by ring⟩)
  have hcoords (v : R × R) :
      (lift v : R × R) = (v.1, -(a * v.1) + t * v.2) := hF v
  refine LinearEquiv.ofBijective lift ⟨?_, ?_⟩
  · intro v w h
    have hvw := congrArg Subtype.val h
    rw [hcoords, hcoords] at hvw
    injection hvw with h₁ h₂
    rw [h₁, add_right_inj] at h₂
    apply Prod.ext h₁
    apply eq_of_sub_eq_zero
    apply (mem_nonZeroDivisors_iff_left.mp ht)
    rw [mul_sub, h₂, sub_self]
  · intro v
    obtain ⟨y, hy⟩ := (hq v.val).mp v.property
    refine ⟨(v.val.1, y), Subtype.ext ?_⟩
    rw [hcoords]
    exact Prod.ext rfl (by dsimp; rw [hy]; ring)

/-- The kernel coordinates describe its actual inclusion in `R²`. -/
theorem elementaryKernelEquiv_apply (t a : R) (ht : t ∈ R⁰) (v : R × R) :
    ((elementaryKernelEquiv t a ht v : LinearMap.ker (elementaryQuotient t a)) : R × R) =
      (v.1, -(a * v.1) + t * v.2) := by
  change (v.1, (-a) * v.1 + t * v.2) = _
  rw [neg_mul]

/-- In the local kernel basis, reduction of the inclusion modulo the divisor
sends the second basis vector to zero, as in (lem:three-V)(iii). -/
theorem elementaryKernelEquiv_reduce (t a : R) (ht : t ∈ R⁰) (v : R × R) :
    let q := Ideal.Quotient.mk (Ideal.span ({t} : Set R))
    let w : R × R := (elementaryKernelEquiv t a ht v).val
    (q w.1, q w.2) = (q v.1, -(q a * q v.1)) := by
  have h : Ideal.Quotient.mk (Ideal.span ({t} : Set R)) t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  dsimp only
  rw [elementaryKernelEquiv_apply]
  simp [h]

end DKInequality
