module

public import DKInequality.SheafEuler

/-! Simultaneous finite bundle expressions for both Euler pairings of a
bounded coherent complex, via truncation and finite resolutions. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

inductive BundleExpression (ι : Type 1) where
  | zero
  | ofBundle (E : ι)
  | add (u v : BundleExpression ι)
  | scale (a : ℤ) (u : BundleExpression ι)

namespace BundleExpression

def eval {ι : Type 1} (f : ι → ℤ) :
    BundleExpression ι → ℤ
  | zero => 0
  | ofBundle E => f E
  | add u v => eval f u + eval f v
  | scale a u => a * eval f u

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {d : ℕ} (Y : SmoothProjectiveComplex d)
local notation "S" => singleFunctor Y.scheme.Modules 0
local notation "C" => DerivedCategory Y.scheme.Modules

variable {ι : Type 1} (b : ι → FiniteLocallyFreeSheaf Y.scheme)

def represents : ObjectProperty (C) := fun Q ↦
  ∃ u : BundleExpression ι, ∀ R : CoherentDerived Y.scheme,
    HomFinite ℂ Q R.obj ∧ HomFinite ℂ R.obj Q ∧
    homEuler ℂ Q R.obj = eval (fun E ↦ homEuler ℂ ((S).obj (b E).obj) R.obj) u ∧
    homEuler ℂ R.obj Q = eval (fun E ↦ homEuler ℂ R.obj ((S).obj (b E).obj)) u

instance : (represents Y b).IsClosedUnderIsomorphisms where
  of_iso {X X'} e h := by
    obtain ⟨u,hu⟩ := h
    refine ⟨u, fun R ↦ ?_⟩
    obtain ⟨hl,hr,el,er⟩ := hu R
    obtain ⟨hl',el'⟩ := hl.reindex (X' := X') (Y' := R.obj) 0 fun i ↦
      Linear.homCongr ℂ e ((shiftFunctorAdd' (C) 0 i (i+0) (add_comm _ _)).app R.obj ≪≫
        (shiftFunctor (C) i).mapIso ((shiftFunctorZero (C) ℤ).app R.obj))
    obtain ⟨hr',er'⟩ := hr.reindex (X' := R.obj) (Y' := X') 0 fun i ↦
      Linear.homCongr ℂ (Iso.refl _) ((shiftFunctorAdd (C) i 0).app _ ≪≫
        (shiftFunctorZero (C) ℤ).app _ ≪≫ (shiftFunctor (C) i).mapIso e)
    exact ⟨hl',hr',by simpa [el] using el',by simpa [er] using er'⟩

instance : (represents Y b).IsTriangulated where
  exists_zero := by
    refine ⟨0, isZero_zero _, zero, fun R ↦ ?_⟩
    have hl : DivisiblePair ℂ 0 (0 : C) R.obj := DivisiblePair.of_vanish fun _ ↦
      ⟨fun a b ↦ (isZero_zero (C)).eq_of_src a b⟩
    have hr : DivisiblePair ℂ 0 R.obj (0 : C) := DivisiblePair.of_vanish fun i ↦
      ⟨fun a b ↦ ((shiftFunctor (C) i).map_isZero (isZero_zero (C))).eq_of_tgt a b⟩
    exact ⟨hl.1, hr.1, zero_dvd_iff.mp hl.2, zero_dvd_iff.mp hr.2⟩
  isStableUnderShiftBy a := ⟨by
    intro X h
    obtain ⟨u,hu⟩ := h
    refine ⟨scale (a.negOnePow : ℤ) u, fun R ↦ ?_⟩
    obtain ⟨hl,hr,el,er⟩ := hu R
    obtain ⟨hl',el'⟩ := hl.reindex (X' := X⟦a⟧) (Y' := R.obj) (-a) fun i ↦
      (shiftBoth ℂ X _ a).trans (Linear.homCongr ℂ (Iso.refl _)
        ((shiftFunctorAdd' (C) (i + -a) a i (by omega)).symm.app R.obj))
    obtain ⟨hr',er'⟩ := hr.reindex (X' := R.obj) (Y' := X⟦a⟧) a fun i ↦
      Linear.homCongr ℂ (Iso.refl _) ((shiftFunctorAdd' (C) a i (i+a) (add_comm _ _)).app X)
    exact ⟨hl',hr',by rw [el', Int.negOnePow_neg, el, eval],by rw [er', er, eval]⟩⟩
  toIsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₃
    refine ⟨add u v, fun R ↦ ?_⟩
    obtain ⟨l₁,r₁,a,b⟩ := hu R
    obtain ⟨l₃,r₃,c,d⟩ := hv R
    obtain ⟨hl,el⟩ := homEuler_triangle_left ℂ T hT R.obj l₁ l₃
    obtain ⟨hr,er⟩ := homEuler_triangle_right ℂ T hT R.obj r₁ r₃
    exact ⟨hl,hr,by rw [el,a,c,eval],by rw [er,b,d,eval]⟩)

theorem represents_generator (hd : 0 < d) (E : ι) :
    represents Y b ((S).obj (b E).obj) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension d (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : (b E).obj.IsFinitePresentation := (b E).property.2
  refine ⟨ofBundle E, fun R ↦ ?_⟩
  obtain ⟨l,u,h⟩ := R.property.1
  have hl := (isGE_iff R.obj l).mpr fun i hi ↦ h i (Or.inl hi)
  have hu := (isLE_iff R.obj u).mpr fun i hi ↦ h i (Or.inr hi)
  refine ⟨?_,?_,rfl,rfl⟩
  · suffices DivisiblePair ℂ 1 ((S).obj (b E).obj) R.obj from this.1
    apply of_single_homology (rightPair ℂ 1 _) R.obj l u hl hu
    intro i
    have := R.property.2 i
    exact ⟨single_homFinite ℂ d hd _ _, one_dvd _⟩
  · suffices DivisiblePair ℂ 1 R.obj ((S).obj (b E).obj) from this.1
    apply of_single_homology (leftPair ℂ 1 _) R.obj l u hl hu
    intro i
    have := R.property.2 i
    exact ⟨single_homFinite ℂ d hd _ _, one_dvd _⟩

theorem represents_of_generators
    (h : ∀ P : ObjectProperty (C), ∀ [P.IsClosedUnderIsomorphisms] [P.IsTriangulated],
      (∀ E : ι, P ((S).obj (b E).obj)) →
      ∀ M : Y.scheme.Modules, M.IsFinitePresentation → P ((S).obj M))
    (hd : 0 < d) (Q : CoherentDerived Y.scheme) : represents Y b Q.obj := by
  obtain ⟨l,u,hQ⟩ := Q.property.1
  apply of_single_homology (represents Y b) Q.obj l u
    ((isGE_iff ..).mpr fun i hi ↦ hQ i (Or.inl hi))
    ((isLE_iff ..).mpr fun i hi ↦ hQ i (Or.inr hi))
  exact fun i ↦ h _ (represents_generator Y b hd) _ (Q.property.2 i)

theorem represents_coherent (hd : 0 < d) (Q : CoherentDerived Y.scheme) :
    represents Y id Q.obj := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension d (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  obtain ⟨l,u,h⟩ := Q.property.1
  apply of_single_homology (represents Y id) Q.obj l u
    ((isGE_iff ..).mpr fun i hi ↦ h i (Or.inl hi))
    ((isLE_iff ..).mpr fun i hi ↦ h i (Or.inr hi))
  intro i
  have := Q.property.2 i
  refine bundle_resolution_induction ℂ (fun M ↦ represents Y id ((S).obj M))
    (represents_generator Y id hd) ?_ d _ (smooth_localProjectiveBound ℂ d _)
  intro M hM E p hp ih
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  exact (represents Y id).ext_of_isTriangulatedClosed₃ _ hs.singleTriangle_distinguished
    ih (represents_generator Y id hd E)

end BundleExpression
end DKInequality
