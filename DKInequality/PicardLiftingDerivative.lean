module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The local calculation for lifting a line bundle from one infinitesimal
neighborhood of a divisor to the next. An ordered list of derivations
sends the multiplicative transition error to an additive coboundary
modulo the local equation. The derivations need not commute. -/

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option maxHeartbeats 1000000
variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- Apply derivations in the order in which they occur in the list. -/
def iterate : List (Derivation ℚ R R) → R →+ R
  | [] => AddMonoidHom.id _
  | d :: ds => (iterate ds).comp d.toLinearMap.toAddMonoidHom

theorem iterate_leading (ds : List (Derivation ℚ R R)) (f a : R) :
    f ∣ iterate ds (f ^ ds.length * a) -
      (ds.length.factorial : R) * (ds.map fun d ↦ d f).prod * a := by
  induction ds generalizing a with
  | nil => simp [iterate]
  | cons d ds ih =>
    let b := f * d a + a * ((ds.length + 1 : ℕ) : R) * d f
    have hd : d (f ^ (ds.length + 1) * a) = f ^ ds.length * b := by
      rw [d.leibniz,d.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,nsmul_eq_mul,pow_succ]
      unfold b
      ring
    change f ∣ iterate ds (d (f ^ (ds.length + 1) * a)) - _
    rw [hd,List.length_cons,Nat.factorial_succ,Nat.cast_mul,List.map_cons,List.prod_cons]
    obtain ⟨z,hz⟩ := ih b
    refine ⟨z + (ds.length.factorial : R) * (ds.map fun e ↦ e f).prod * d a, ?_⟩
    rw [mul_add f z,← hz]
    unfold b
    ring

theorem iterate_dvd (ds : List (Derivation ℚ R R)) {f x : R}
    (h : f ^ (ds.length+1) ∣ x) : f ∣ iterate ds x := by
  obtain ⟨z,rfl⟩ := h
  rw [pow_succ, mul_assoc]
  have h := iterate_leading ds f (f*z)
  exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_right f z) _)).mp h

/-- The logarithmic derivative with an inverse specified modulo the
current ideal power. -/
def logDerivative (d : Derivation ℚ R R) (x y : R) : R := y * d x

theorem log_product (d : Derivation ℚ R R) {p x y z x' y' z' a : R}
    (hx : p ∣ x * x' - 1) (hy : p ∣ y * y' - 1) (hz : p ∣ z * z' - 1)
    (h : x*y*z = 1 + p*a) :
    p ∣ logDerivative d x x' + logDerivative d y y' + logDerivative d z z' -
      d (p*a) := by
  have hd : d (p*a) = d (x*y*z) := by rw [h,map_add,d.map_one_eq_zero,zero_add]
  rw [hd,d.leibniz,d.leibniz]
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := hz
  refine ⟨(u*y*z - a*x') * d x + (v*x*z - a*y') * d y + (w*x*y - a*z') * d z,?_⟩
  simp only [logDerivative,smul_eq_mul]
  linear_combination (y*z*d x) * hu + (x*z*d y) * hv + (x*y*d z) * hw -
    (x'*d x + y'*d y + z'*d z) * h

/-- On a triple overlap, multiplying the leading obstruction by a product
of variations of the equation yields an additive coboundary on the divisor. -/
theorem log_coboundary (d : Derivation ℚ R R) (ds : List (Derivation ℚ R R))
    {f x y z x' y' z' a : R}
    (hx : f ^ (ds.length + 1) ∣ x * x' - 1)
    (hy : f ^ (ds.length + 1) ∣ y * y' - 1)
    (hz : f ^ (ds.length + 1) ∣ z * z' - 1)
    (h : x*y*z = 1 + f ^ (ds.length + 1)*a) :
    f ∣ iterate ds (logDerivative d x x') + iterate ds (logDerivative d y y') +
      iterate ds (logDerivative d z z') -
      ((ds.length + 1).factorial : R) * (d f * (ds.map fun e ↦ e f).prod) * a := by
  have h₁ := iterate_dvd ds (log_product d hx hy hz h)
  rw [map_sub,map_add,map_add] at h₁
  have h₂ := iterate_leading (d :: ds) f a
  rw [← sub_add_sub_cancel _ (iterate ds (d (f ^ (ds.length + 1)*a)))]
  exact dvd_add h₁ h₂

end DKInequality.PicardLifting
