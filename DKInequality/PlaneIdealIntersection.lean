module

public import DKInequality.FourfoldPlaneRows
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! The intersection of a Cartier ideal with a transverse ideal is their product. -/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

public section
namespace DKInequality.IdealPair

variable {X : Scheme.{0}} {I J : X.IdealSheafData}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem cancel_on_subscheme (hr : (I.comap J.subschemeι).IsEffectiveCartier)
    (U : X.affineOpens) (a : Γ(X, U)) (ha : I.ideal U = Ideal.span {a})
    (b : Γ(X, U)) (h : a * b ∈ J.ideal U) : b ∈ J.ideal U := by
  rw [← J.sections_eq_ideal, mem_sections_iff] at h ⊢
  refine J.subscheme.IsSheaf.section_ext fun z hz ↦ ?_
  obtain ⟨V, hV, hzV, t, ht, he⟩ := hr.exists_eq_span_singleton_le
    (J.subschemeι ⁻¹ᵁ U.val) hz
  let g := J.subschemeι.appLE U.val V.val hV
  have hc : IsSMulRegular Γ(J.subscheme, V) (g a) := by
    rw [ideal_comap_of_le I J.subschemeι U V hV, ha, Ideal.map_span, Set.image_singleton] at he
    exact IsSMulRegular.of_span_singleton_le ht he.ge
  refine ⟨V.val, hV, hzV, ?_⟩
  rw [map_zero]
  change g b = 0
  apply hc
  simp only [smul_eq_mul, mul_zero, ← map_mul]
  dsimp only [g, Scheme.Hom.appLE]
  rw [ConcreteCategory.comp_apply, h, map_zero]

theorem inf_eq_mul (hI : I.IsEffectiveCartier)
    (hr : (I.comap J.subschemeι).IsEffectiveCartier) : I ⊓ J = I * J := by
  apply le_antisymm
  · intro U s hs
    rw [← (I * J).sections_eq_ideal]
    refine (I * J).mem_sections_of_forall_exists fun x hx ↦ ?_
    obtain ⟨V, hV, hxV, a, _, ha⟩ := hI.exists_eq_span_singleton_le U.val hx
    refine ⟨V.val, homOfLE hV, hxV, ?_⟩
    rw [(I * J).sections_eq_ideal V, ideal_mul, Pi.mul_apply]
    have h : X.presheaf.map (homOfLE hV).op s ∈ (I ⊓ J).ideal V := by
      rw [← (I ⊓ J).map_ideal (U := V) (V := U) hV]
      exact Ideal.mem_map_of_mem _ hs
    change _ ∈ I.ideal V ⊓ J.ideal V at h
    obtain ⟨hi, hj⟩ := h
    rw [ha] at hi
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hi
    rw [hb] at hj ⊢
    exact Ideal.mul_mem_mul (by rw [ha]; exact Ideal.mem_span_singleton_self a)
      (cancel_on_subscheme hr V a ha b hj)
  · intro U
    exact Ideal.mul_le_inf

end DKInequality.IdealPair
