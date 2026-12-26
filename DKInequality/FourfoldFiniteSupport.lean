module

public import DKInequality.FourfoldFiberEuler
public import DKInequality.FiniteFiberDevissage

/-! An exceptional complex on the target cannot be supported over any
finite set of closed points. This avoids having to split a complex into its
pieces over the different points. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

local instance finiteFibersDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance finiteFibersLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n : ℕ} (Y : SmoothProjectiveComplex n) {A : Scheme.{0}} (g : Y.scheme ⟶ A)

def FiniteFiberSupport (Q : CoherentDerived Y.scheme) : Prop :=
  ∃ s : Set A, s.Finite ∧ (∀ x ∈ s, IsClosed {x}) ∧
    ∀ l y, Nontrivial (((homologyFunctor _ l).obj Q.obj).presheaf.stalk y) → g y ∈ s

theorem even_of_finite_fibers (hn : 0 < n)
    (hf : ∀ x ∈ Set.range g, IsClosed {x} →
      ∃ (T : Scheme.{0}) (j : T ⟶ Y.scheme), IsClosedImmersion j ∧
        Set.range j = g ⁻¹' {x} ∧ PushforwardEulerIn Y j {v | (2 : ℤ) ∣ v})
    (Q R : CoherentDerived Y.scheme)
    (hQ : FiniteFiberSupport Y g Q) (hR : FiniteFiberSupport Y g R) :
    DivisiblePair ℂ 2 Q R := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : CompactSpace Y.scheme := QuasiCompact.compactSpace_of_compactSpace Y.toBase
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  obtain ⟨s, hs, hc, h⟩ := hQ
  obtain ⟨s', hs', hc', h'⟩ := hR
  let J := (s ∪ s') ∩ Set.range g
  have : Finite J := ((hs.union hs').inter_of_left (Set.range g)).to_subtype
  have hj (x : J) := hf x x.property.2 (x.property.1.elim (hc _) (hc' _))
  choose T i hi hr hp using hj
  apply divisiblePair_of_finite_support i ℂ 2 _ Q R
  · intro l y hy
    refine ⟨⟨g y, Or.inl (h l y hy), y, rfl⟩, ?_⟩
    rw [hr]
    exact rfl
  · intro l y hy
    refine ⟨⟨g y, Or.inr (h' l y hy), y, rfl⟩, ?_⟩
    rw [hr]
    exact rfl
  · intro j k E F hE hF
    by_cases he : j = k
    · subst k
      exact hp j E F hE hF
    have hdis : Disjoint (Set.range (i j)) (Set.range (i k)) := by
      rw [hr, hr]
      exact Set.disjoint_left.mpr fun y hy hz ↦ he (Subtype.ext
        ((show g y = j from hy).symm.trans (show g y = k from hz)))
    refine ⟨single_homFinite ℂ n hn ((pushforward (i j)).obj E) ((pushforward (i k)).obj F), ?_⟩
    change (2 : ℤ) ∣ sheafEuler Y _ _
    rw [sheafEuler_disjoint Y _ _ hdis]
    exact dvd_zero _

namespace ProjectiveFourfold.AbelianFourfoldModel

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "Xm" => projectiveProductVariety B.X m (projectiveProductGeometry B.X m)

theorem product_finite_fiber_euler (Q R : CoherentDerived (Ym).scheme)
    (hQ : FiniteFiberSupport (Ym) (B.productTargetToBase m) Q)
    (hR : FiniteFiberSupport (Ym) (B.productTargetToBase m) R) :
    DivisiblePair ℂ 2 Q R :=
  even_of_finite_fibers (Ym) _ (by omega)
    (B.even_fiber_of_self_intersection m (B.productSelfIntersection m)) Q R hQ hR

theorem product_not_exceptional_of_finite_support (Q : CoherentDerived (Ym).scheme)
    (hQ : FiniteFiberSupport (Ym) (B.productTargetToBase m) Q) :
    ¬ IsExceptional ℂ Q := by
  intro h
  have he := (B.product_finite_fiber_euler m Q Q hQ hQ).2
  rw [h.homEuler_self ℂ] at he
  exact (by decide : ¬ (2 : ℤ) ∣ 1) he

end ProjectiveFourfold.AbelianFourfoldModel
end DKInequality
