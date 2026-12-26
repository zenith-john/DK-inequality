module

public import DKInequality.ThreefoldNegativePowersJoint

/-! Joint injectivity by one step of the product polarization on E³. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFourfold

public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "E" => baseEllipticCurve
local notation "A" => threefoldAbelianBase.toScheme
local notation "H" => baseEllipticHyperplane

private theorem factor_step (p : A ⟶ (E).toScheme) (a b : LineBundleClass (A))
    (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : a * factor p = b) (h' : b * factor p = negative u v w) :
    Joint a b := by
  obtain ⟨s,t,hst⟩ := elliptic_pencil
  have h₀ : lineSectionOpen (pullbackLineSection p s) ⊔
      lineSectionOpen (pullbackLineSection p t) = ⊤ := by
    rw [lineSectionOpen_pullback, lineSectionOpen_pullback, ← Scheme.Hom.preimage_sup, hst]
    rfl
  refine joint_pencil a b ((InvertibleSheaf.pullback p).obj (H))
    (pullbackLineSection p s) (pullbackLineSection p t) h₀ ?_ ?_
  · rw [← LineBundleClass.pullback_mk]; exact h.symm
  · intro L hL
    rw [← LineBundleClass.pullback_mk] at hL
    exact negative_two L hu hv hw (hL.trans h')

private theorem neg_fst (a b c : ℕ) :
    negative (a+1) b c * factor first = negative a b c := by
  unfold negative
  have h : factor first ^ (a+1) * factor second ^ b * factor third ^ c =
      (factor first ^ a * factor second ^ b * factor third ^ c) * factor first := by
    rw [pow_succ]; ac_rfl
  rw [h, mul_inv, mul_assoc, inv_mul_cancel, mul_one]

private theorem neg_snd (a b c : ℕ) :
    negative a (b+1) c * factor second = negative a b c := by
  unfold negative
  have h : factor first ^ a * factor second ^ (b+1) * factor third ^ c =
      (factor first ^ a * factor second ^ b * factor third ^ c) * factor second := by
    rw [pow_succ]; ac_rfl
  rw [h, mul_inv, mul_assoc, inv_mul_cancel, mul_one]

private theorem neg_third (a b c : ℕ) :
    negative a b (c+1) * factor third = negative a b c := by
  unfold negative
  rw [pow_succ, ← mul_assoc, mul_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Multiplication by the product polarization detects H³ while the target
remains at least twice negatively twisted. -/
theorem step (m : ℕ) (hm : 0 < m) :
    Joint (negative (m+2) (m+2) (m+2)) (negative (m+1) (m+1) (m+1)) := by
  have h₁ := factor_step first _ _ m (m+2) (m+2) hm (by omega) (by omega)
    (neg_fst (m+1) _ _) (neg_fst m _ _)
  have h₂ := factor_step second _ _ (m+1) m (m+2) (by omega) hm (by omega)
    (neg_snd _ (m+1) _) (neg_snd _ m _)
  have h₃ := factor_step third _ _ (m+1) (m+1) m (by omega) (by omega) hm
    (neg_third _ _ (m+1)) (neg_third _ _ m)
  exact (h₁.trans h₂).trans h₃

/-- Multiplication by sections of 3H detects degree-three classes for
successive negative multiples of the surface class. -/
theorem cube_step (m : ℕ) (hm : 0 < m) :
    Joint ((LineBundleClass.mk threefoldHyperplane ^ (3*(m+1)))⁻¹)
      ((LineBundleClass.mk threefoldHyperplane ^ (3*m))⁻¹) := by
  let n := 3*m-1
  rw [← uniform, ← uniform, show 3*(m+1) = n+4 by unfold n; omega,
    show 3*m = n+1 by unfold n; omega]
  have hn : 0 < n := by unfold n; omega
  exact ((step (n+2) (by omega)).trans (step (n+1) (by omega))).trans (step n hn)

end DKInequality.ThreefoldNegativePowers
