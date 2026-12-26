module

public import DKInequality.PicardLiftingDerivative
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Transition functions on consecutive thickenings. We use all ordered
tuples, including repeated indices, as in the Čech complex in TauCeti. -/

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option maxHeartbeats 1200000
variable {R : Type} [CommRing R]

/-- The additive error of three lifted transition functions. The last
argument is a lift of the inverse of the direct transition. -/
def defect (x y w w' : R) : R := w' * (x * y - w)

section Differential

variable [Algebra ℚ R]

theorem log_defect (d : Derivation ℚ R R) {p x y w x' y' w' : R}
    (hx : p ∣ x * x' - 1) (hy : p ∣ y * y' - 1) (hw : p ∣ w * w' - 1)
    (h : p ∣ x*y - w) :
    p ∣ logDerivative d x x' + logDerivative d y y' - logDerivative d w w' -
      d (defect x y w w') := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨z,hz⟩ := hw
  obtain ⟨a,ha⟩ := h
  unfold defect logDerivative
  rw [d.leibniz,map_sub,d.leibniz]
  simp only [smul_eq_mul]
  refine ⟨(u*y*w' - x'*(z+w'*a))*d x + (v*x*w' - y'*(z+w'*a))*d y - a*d w',?_⟩
  linear_combination y*w'*d x * hu + x*w'*d y * hv -
    (x'*d x + y'*d y) * hz - (w'*(x'*d x+y'*d y) + d w') * ha

/-- The oriented Čech differential in degree one gives the image of the
order-n error under multiplication by the n variations, scaled by n!. -/
theorem log_defect_coboundary (d : Derivation ℚ R R) (ds : List (Derivation ℚ R R))
    {f x y w x' y' w' a : R}
    (hx : f ^ (ds.length+1) ∣ x * x' - 1)
    (hy : f ^ (ds.length+1) ∣ y * y' - 1)
    (hw : f ^ (ds.length+1) ∣ w * w' - 1)
    (h : f ^ (ds.length+1) ∣ x*y - w)
    (ha : defect x y w w' = f ^ (ds.length+1) * a) :
    f ∣ iterate ds (logDerivative d y y') - iterate ds (logDerivative d w w') +
      iterate ds (logDerivative d x x') -
      ((ds.length+1).factorial : R) * (d f * (ds.map fun e ↦ e f).prod) * a := by
  have h₁ := iterate_dvd ds (log_defect d hx hy hw h)
  rw [ha,map_sub,map_sub,map_add,add_comm,add_sub_right_comm] at h₁
  rw [← sub_add_sub_cancel _ (iterate ds (d (f ^ (ds.length+1) * a)))]
  exact dvd_add h₁ (iterate_leading (d :: ds) f a)

end Differential

section Transition
variable {I : Ideal R} {n : ℕ}

theorem defect_mem {x y w w' : R} (h : x*y - w ∈ I ^ n) :
    defect x y w w' ∈ I ^ n := Ideal.mul_mem_left _ _ h

private theorem square_zero (hn : 0 < n) {x y : R} (hx : x ∈ I ^ n) (hy : y ∈ I ^ n) :
    Ideal.Quotient.mk (I^(n+1)) x * Ideal.Quotient.mk (I^(n+1)) y = 0 := by
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.pow_le_pow_right (show n+1 ≤ n+n by omega)
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

/-- A lifted inverse can be corrected without changing its restriction. -/
theorem improve_inverse (hn : 0 < n) {x x' : R} (hx : x*x'-1 ∈ I^n) :
    x*(x'*(2-x*x'))-1 ∈ I^(n+1) ∧ x'*(2-x*x')-x' ∈ I^n := by
  constructor
  · rw [show x*(x'*(2-x*x'))-1 = -((x*x'-1)*(x*x'-1)) by ring]
    apply (I^(n+1)).neg_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul]
    exact square_zero hn hx hx
  · rw [show x'*(2-x*x')-x' = (-x')*(x*x'-1) by ring]
    exact Ideal.mul_mem_left _ _ hx

private theorem mul_defect (hn : 0 < n) {x y w w' : R}
    (hw : w*w'-1 ∈ I^n) (h : x*y-w ∈ I^n) :
    let q := Ideal.Quotient.mk (I^(n+1))
    q w * (1 + q (defect x y w w')) = q x * q y := by
  have he := square_zero hn hw h
  dsimp only [defect]
  simp only [map_sub,map_one,map_mul] at he ⊢
  linear_combination he

/-- Associativity on four charts makes the error a two-cocycle
with coefficients in I^n / I^(n+1). -/
theorem defect_cocycle (hn : 0 < n) {x y z w v t w' v' t' : R}
    (hw : w*w'-1 ∈ I^n) (hv : v*v'-1 ∈ I^n) (ht : t*t'-1 ∈ I^n)
    (ha : x*y-w ∈ I^n) (hb : y*z-v ∈ I^n) (hc : w*z-t ∈ I^n) (hd : x*v-t ∈ I^n) :
    defect y z v v' - defect w z t t' + defect x v t t' - defect x y w w' ∈ I^(n+1) := by
  let q := Ideal.Quotient.mk (I^(n+1))
  have e₁ := mul_defect hn hw ha
  have e₂ := mul_defect hn hv hb
  have e₃ := mul_defect hn ht hc
  have e₄ := mul_defect hn ht hd
  have e₅ := square_zero hn (defect_mem (w' := w') ha) (defect_mem (w' := t') hc)
  have e₆ := square_zero hn (defect_mem (w' := v') hb) (defect_mem (w' := t') hd)
  have e₇ : q t * q (t'*(2-t*t')) = 1 := by
    rw [← map_mul,← sub_eq_zero,← map_one q,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (improve_inverse hn ht).1
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_add,map_sub]
  apply_fun (q t * ·) using (show Function.Injective (q t * ·) from
    fun a b h ↦ by
      change q t * a = q t * b at h
      calc
        a = q (t'*(2-t*t')) * (q t * a) := by rw [← mul_assoc,mul_comm _ (q t),e₇,one_mul]
        _ = b := by rw [h,← mul_assoc,mul_comm _ (q t),e₇,one_mul])
  dsimp only
  rw [mul_zero]
  linear_combination
    q x * e₂ - q z * e₁ - (1+q (defect x y w w')) * e₃ +
    (1+q (defect y z v v')) * e₄ + q t * e₅ - q t * e₆

/-- Subtracting an additive primitive removes the multiplicative error
on the next thickening. -/
theorem correct_transition (hn : 0 < n) {x y w w' a b c : R}
    (hw : w*w'-1 ∈ I^n) (h : x*y-w ∈ I^n)
    (ha : a ∈ I^n) (hb : b ∈ I^n)
    (he : b - c + a - defect x y w w' ∈ I^(n+1)) :
    x*(1-a) * (y*(1-b)) - w*(1-c) ∈ I^(n+1) := by
  let q := Ideal.Quotient.mk (I^(n+1))
  have ha' := square_zero hn (defect_mem (w' := w') h) ha
  have hb' := square_zero hn (defect_mem (w' := w') h) hb
  have hab := square_zero hn ha hb
  rw [← Ideal.Quotient.eq_zero_iff_mem] at he ⊢
  simp only [map_mul,map_one,map_sub,map_add] at he ⊢
  linear_combination
    -(1-q a-q b) * mul_defect hn hw h - q w * he -
    q w * ha' - q w * hb' + q x * q y * hab

end Transition
end DKInequality.PicardLifting
