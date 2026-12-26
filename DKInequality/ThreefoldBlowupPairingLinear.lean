module

public import DKInequality.ThreefoldBlowupPairingTwists
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Additive Euler relations for a surface with a distinguished exceptional line. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DerivedCategory
open scoped ZeroObject

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler.Blowup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "𝔽" => ZMod 3

section LinearTest

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (A B R U : C) (a b c d t : 𝔽)

/-- Linear relations involving the two Euler functionals attached to a fixed
object, the Euler characteristic and the numerical rank. -/
def test : ObjectProperty C := fun X ↦
  HomFinite k A X ∧ HomFinite k X A ∧ HomFinite k B X ∧ HomFinite k X R ∧ HomFinite k U X ∧
  a * (homEuler k A X : 𝔽) + b * (homEuler k X A : 𝔽) +
    c * (homEuler k B X : 𝔽) + d * (homEuler k X R : 𝔽) + t * (homEuler k U X : 𝔽) = 0

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
private theorem test_reindex {X Y : C} (h : test k A B R U a b c d t X) (n : ℤ)
    (e : ∀ (T : C) (i : ℤ), (T ⟶ X⟦i+n⟧) ≃ₗ[k] (T ⟶ Y⟦i⟧))
    (f : ∀ (T : C) (i : ℤ), (X ⟶ T⟦i + -n⟧) ≃ₗ[k] (Y ⟶ T⟦i⟧)) :
    test k A B R U a b c d t Y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,he⟩ := h
  obtain ⟨h₁',e₁⟩ := h₁.reindex n (e A)
  obtain ⟨h₂',e₂⟩ := h₂.reindex (-n) (f A)
  obtain ⟨h₃',e₃⟩ := h₃.reindex n (e B)
  obtain ⟨h₄',e₄⟩ := h₄.reindex (-n) (f R)
  obtain ⟨h₅',e₅⟩ := h₅.reindex n (e U)
  refine ⟨h₁', h₂', h₃', h₄', h₅', ?_⟩
  rw [e₁,e₂,e₃,e₄,e₅,Int.negOnePow_neg]
  simp only [Int.cast_mul]
  linear_combination ((n.negOnePow : ℤ) : 𝔽) * he

instance : (test k A B R U a b c d t).IsClosedUnderIsomorphisms where
  of_iso e h := test_reindex k A B R U a b c d t h 0
    (fun _ i ↦ Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd C i 0).app _ ≪≫
      (shiftFunctorZero C ℤ).app _ ≪≫ (shiftFunctor C i).mapIso e))
    (fun T i ↦ by
      rw [neg_zero]
      exact Linear.homCongr k e ((shiftFunctorAdd' C 0 i (i+0) (add_comm _ _)).app T ≪≫
        (shiftFunctor C i).mapIso ((shiftFunctorZero C ℤ).app T)))

variable [HasZeroObject C] [Pretriangulated C]

instance : (test k A B R U a b c d t).IsTriangulated where
  exists_zero := by
    have hz (T : C) : DivisiblePair k 1 T 0 := DivisiblePair.of_vanish fun i ↦
      ⟨fun x y ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt x y⟩
    have hz' (T : C) : DivisiblePair k 1 0 T := DivisiblePair.of_vanish fun _ ↦
      ⟨fun x y ↦ (isZero_zero C).eq_of_src x y⟩
    refine ⟨0, isZero_zero _, (hz A).1, (hz' A).1, (hz B).1, (hz' R).1, (hz U).1, ?_⟩
    have ht (T : C) (i : ℤ) : Subsingleton (T ⟶ (0 : C)⟦i⟧) :=
      ⟨fun x y ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt x y⟩
    simp [homEuler, Module.finrank_zero_of_subsingleton]
  isStableUnderShiftBy n := ⟨fun X h ↦ test_reindex k A B R U a b c d t h n
    (fun _ i ↦ Linear.homCongr k (Iso.refl _)
      ((shiftFunctorAdd' C n i (i+n) (add_comm _ _)).app X))
    (fun T i ↦ (shiftBoth k X _ n).trans (Linear.homCongr k (Iso.refl _)
      ((shiftFunctorAdd' C (i + -n) n i (by omega)).symm.app T)))⟩
  toIsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    obtain ⟨f₁,f₂,f₃,f₄,f₅,e⟩ := h₁
    obtain ⟨g₁,g₂,g₃,g₄,g₅,e'⟩ := h₃
    obtain ⟨h₁,e₁⟩ := homEuler_triangle_right k T hT A f₁ g₁
    obtain ⟨h₂,e₂⟩ := homEuler_triangle_left k T hT A f₂ g₂
    obtain ⟨h₃,e₃⟩ := homEuler_triangle_right k T hT B f₃ g₃
    obtain ⟨h₄,e₄⟩ := homEuler_triangle_left k T hT R f₄ g₄
    obtain ⟨h₅,e₅⟩ := homEuler_triangle_right k T hT U f₅ g₅
    refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
    rw [e₁,e₂,e₃,e₄,e₅]
    simp only [Int.cast_add]
    linear_combination e + e')

end LinearTest

variable (Y : SmoothProjectiveComplex 2)

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

local notation "S" => singleFunctor Y.scheme.Modules 0
local notation "O" => 𝟙_ Y.scheme.Modules


/-- The exceptional coefficient extended additively to arbitrary sheaves. -/
def coeff (J M : Y.scheme.Modules) : 𝔽 :=
  (rank M : 𝔽) - (sheafEuler Y (O) M : 𝔽) + (sheafEuler Y J M : 𝔽)

/-- The Euler formula as a relation on a pair of coherent sheaves. -/
def Pair (J M N : Y.scheme.Modules) : Prop :=
  (sheafEuler Y M N : 𝔽) =
    (rank M : 𝔽) * (sheafEuler Y (O) N : 𝔽) +
    (sheafEuler Y (O) M : 𝔽) * (rank N : 𝔽) -
    (sheafEuler Y (O) (O) : 𝔽) * (rank M : 𝔽) * (rank N : 𝔽) -
    coeff Y J M * (rank N : 𝔽) + coeff Y J M * coeff Y J N

def Generates (G : Y.scheme.Modules → Prop) : Prop :=
  ∀ (P : ObjectProperty (DerivedCategory Y.scheme.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated],
    (∀ F, G F → P ((S).obj F)) →
    ∀ (F : Y.scheme.Modules) [F.IsFinitePresentation], P ((S).obj F)

variable (G : Y.scheme.Modules → Prop)
    (hfp : ∀ F, G F → F.IsFinitePresentation)
    (hg : Generates Y G)
    (J : Y.scheme.Modules) [J.IsFinitePresentation]

include hfp hg in
theorem linear (M : Y.scheme.Modules) [M.IsFinitePresentation] (a b c d t : 𝔽)
    (h : ∀ F, G F →
      a * (sheafEuler Y M F : 𝔽) + b * (sheafEuler Y F M : 𝔽) +
      c * (sheafEuler Y (O) F : 𝔽) + d * (rank F : 𝔽) + t * coeff Y J F = 0)
    (N : Y.scheme.Modules) [N.IsFinitePresentation] :
    a * (sheafEuler Y M N : 𝔽) + b * (sheafEuler Y N M : 𝔽) +
    c * (sheafEuler Y (O) N : 𝔽) + d * (rank N : 𝔽) + t * coeff Y J N = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 2 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : JacobsonSpace Y.scheme := LocallyOfFiniteType.jacobsonSpace Y.toBase
  obtain ⟨x,_,hc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Y.scheme))
    isOpen_univ.isLocallyClosed
  let i := pointOfClosedPoint Y.toBase x hc
  have hi : i ≫ Y.toBase = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let P := test ℂ ((S).obj M) ((S).obj (O)) ((S).obj (sky Y i)) ((S).obj J)
    a b (c-t) (d+t) t
  have hiff (F : Y.scheme.Modules) [F.IsFinitePresentation] :
      P ((S).obj F) ↔
      a * (sheafEuler Y M F : 𝔽) + b * (sheafEuler Y F M : 𝔽) +
      c * (sheafEuler Y (O) F : 𝔽) + d * (rank F : 𝔽) + t * coeff Y J F = 0 := by
    have he : a * (sheafEuler Y M F : 𝔽) + b * (sheafEuler Y F M : 𝔽) +
      c * (sheafEuler Y (O) F : 𝔽) + d * (rank F : 𝔽) + t * coeff Y J F =
      a * (sheafEuler Y M F : 𝔽) + b * (sheafEuler Y F M : 𝔽) +
      (c-t) * (sheafEuler Y (O) F : 𝔽) + (d+t) * (sheafEuler Y F (sky Y i) : 𝔽) +
      t * (sheafEuler Y J F : 𝔽) := by
        rw [rank_at_point Y i hi F, Int.cast_natCast, coeff]
        ring
    rw [he]
    exact ⟨fun q ↦ q.2.2.2.2.2, fun q ↦ ⟨single_homFinite ℂ 2 (by decide) M F,
      single_homFinite ℂ 2 (by decide) F M, single_homFinite ℂ 2 (by decide) (O) F,
      single_homFinite ℂ 2 (by decide) F (sky Y i), single_homFinite ℂ 2 (by decide) J F, q⟩⟩
  exact (hiff N).mp (hg P (fun F hF ↦ by
    have := hfp F hF
    exact (hiff F).mpr (h F hF)) N)

include hfp hg in
/-- It suffices to check the two-variable relation on generator pairs. -/
theorem pair_of_generators
    (h : ∀ A B, G A → G B → Pair Y J A B)
    (M N : Y.scheme.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    Pair Y J M N := by
  have hleft (B : Y.scheme.Modules) (hB : G B) : Pair Y J M B := by
    have := hfp B hB
    have he := linear Y G hfp hg J B 0 1 (-(rank B : 𝔽))
      ((sheafEuler Y (O) (O) : 𝔽) * (rank B : 𝔽) - (sheafEuler Y (O) B : 𝔽))
      ((rank B : 𝔽) - coeff Y J B) (by
        intro A hA
        have ht := h A B hA hB
        unfold Pair at ht
        linear_combination ht) M
    unfold Pair
    linear_combination he
  have he := linear Y G hfp hg J M 1 0 (-(rank M : 𝔽))
    ((sheafEuler Y (O) (O) : 𝔽) * (rank M : 𝔽) + coeff Y J M - (sheafEuler Y (O) M : 𝔽))
    (-coeff Y J M) (by
      intro B hB
      have ht := hleft B hB
      unfold Pair at ht
      linear_combination ht) N
  unfold Pair
  linear_combination he

end DKInequality.SurfaceEuler.Blowup
