module

public import DKInequality.ThreefoldCanonicalLocalImage

/-! Jacobians of the two projections from a simultaneous incidence chart. -/

@[expose] public section

open KaehlerDifferential
open scoped Pointwise

namespace DKInequality.ProjectiveFourfold

universe u

variable {k R A : Type u} [CommRing k] [CommRing R] [CommRing A]
  [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]

theorem affineTopDifferentialMap_range_of_frames {n : ℕ}
    (x : Fin n → R) (y : Fin n → A) (c : A)
    (b : Module.Basis (Fin n) R Ω[R⁄k]) (hb : ⇑b = D k R ∘ x)
    (d : Module.Basis (Fin n) A Ω[A⁄k]) (hd : ⇑d = D k A ∘ y)
    (h : exteriorPower.ιMulti A n (D k A ∘ algebraMap R A ∘ x) =
      c • exteriorPower.ιMulti A n (D k A ∘ y)) :
    LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := A) n) =
      (Ideal.span {c} : Ideal A) • (⊤ : Submodule A (⋀[A]^n Ω[A⁄k])) := by
  rw [LinearMap.range_eq_map, ← span_topWedge_tmul_eq_top (A := A) b,
    Submodule.map_span, Set.image_singleton, hb, affineTopDifferentialMap_tmul_D, h]
  have ht := span_topWedge_eq_top d
  rw [hd] at ht
  rw [← ht, Submodule.span_smul_span, Set.singleton_smul_singleton]

theorem wedge_update_mul {n : ℕ} (m : Fin n → Ω[A⁄k]) {i j : Fin n} (hij : i ≠ j)
    (a v : A) (ha : m j = D k A a) :
    exteriorPower.ιMulti A n (Function.update m i (D k A (a * v))) =
      a • exteriorPower.ιMulti A n (Function.update m i (D k A v)) := by
  let F := exteriorPower.ιMulti A n (M := Ω[A⁄k])
  rw [(D k A).leibniz, F.map_update_add, F.map_update_smul, F.map_update_smul,
    ← ha, F.map_update_self m hij, smul_zero, add_zero]

private theorem first_factor (a v z w : A) :
    exteriorPower.ιMulti A 4 (D k A ∘ ![a, a*v, z, w]) =
      a • exteriorPower.ιMulti A 4 (D k A ∘ ![a, v, z, w]) := by
  let m := D k A ∘ ![a, v, z, w]
  have hu (s : A) : Function.update m 1 (D k A s) = D k A ∘ ![a, s, z, w] := by
    funext i
    fin_cases i <;> rfl
  rw [← hu, wedge_update_mul m (j := 0) (by decide) a v rfl, hu]

/-- The row projection and the blowup of a codimension-two center have one factor. -/
theorem row_chart_range (x : Fin 4 → R) (a v z w : A)
    (hx : algebraMap R A ∘ x = ![a, a*v, z, w])
    (b : Module.Basis (Fin 4) R Ω[R⁄k]) (hb : ⇑b = D k R ∘ x)
    (d : Module.Basis (Fin 4) A Ω[A⁄k]) (hd : ⇑d = D k A ∘ ![a, v, z, w]) :
    LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := A) 4) =
      (Ideal.span {a} : Ideal A) • (⊤ : Submodule A (⋀[A]^4 Ω[A⁄k])) := by
  apply affineTopDifferentialMap_range_of_frames x _ a b hb d hd
  rw [hx, first_factor]

/-- In coordinates ordered by column first, the image projection has two factors. -/
theorem image_chart_range (x : Fin 4 → R) (a z w v : A)
    (hx : algebraMap R A ∘ x = ![a, a*z, a*w, v])
    (b : Module.Basis (Fin 4) R Ω[R⁄k]) (hb : ⇑b = D k R ∘ x)
    (d : Module.Basis (Fin 4) A Ω[A⁄k]) (hd : ⇑d = D k A ∘ ![a, z, w, v]) :
    LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := A) 4) =
      (Ideal.span {a} : Ideal A) ^ 2 • (⊤ : Submodule A (⋀[A]^4 Ω[A⁄k])) := by
  rw [Ideal.span_singleton_pow]
  apply affineTopDifferentialMap_range_of_frames x _ _ b hb d hd
  let m := D k A ∘ ![a, z, w, v]
  have hu (s : A) : Function.update m 2 (D k A s) = D k A ∘ ![a, z, s, v] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, first_factor, ← hu, wedge_update_mul m (j := 0) (by decide) a w rfl,
    hu, smul_smul, pow_two]

end DKInequality.ProjectiveFourfold
