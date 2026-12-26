module

public import DKInequality.BundleHomEuler
public import DKInequality.FourfoldTargetObstruction

/-! Testing the supported Euler obstruction on vector bundles. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {n : ℕ} (Y : SmoothProjectiveComplex n) {T : Scheme.{0}} (i : T ⟶ Y.scheme)

def ambientEuler (E F : T.Modules) : ℤ :=
  let push := pushforward i ⋙ singleFunctor Y.scheme.Modules 0
  homEuler ℂ (push.obj E) (push.obj F)

/-- On a smooth closed subscheme of a positive-dimensional smooth projective
variety it suffices to test the ambient Euler values on vector bundles.
The target set only needs to be closed under subtraction. -/
theorem pushforwardEulerIn_of_bundles [IsClosedImmersion i] [Nonempty T]
    (hn : 0 < n) (d : ℕ) (hd : SmoothOfRelativeDimension d (i ≫ Y.toBase))
    (s : Set ℤ) (hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ s)
    (he : ∀ E F : FiniteLocallyFreeSheaf T, ambientEuler Y i E.obj F.obj ∈ s) :
    PushforwardEulerIn Y i s := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension n (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  let _ : T.Over (Spec (.of ℂ)) := ⟨i ≫ Y.toBase⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : T.IsProjectiveOver ℂ := Scheme.IsProjectiveOver.of_isClosedImmersion ℂ i
  have : SmoothOfRelativeDimension d (T ↘ Spec (.of ℂ)) := hd
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (i ≫ Y.toBase)
  have : PreservesFiniteColimits (pushforward i) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  let G := pushforward i ⋙ singleFunctor Y.scheme.Modules 0
  have hf (A B : T.Modules) [A.IsFinitePresentation] [B.IsFinitePresentation] :
      HomFinite ℂ (G.obj A) (G.obj B) :=
    single_homFinite ℂ n hn ((pushforward i).obj A) ((pushforward i).obj B)
  intro A B hA hB
  refine ⟨hf A B, ?_⟩
  change ambientEuler Y i A B ∈ s
  have hb (E : FiniteLocallyFreeSheaf T) : ambientEuler Y i E.obj B ∈ s := by
    have : E.obj.IsFinitePresentation := E.property.2
    refine bundle_resolution_induction ℂ (fun M ↦ ambientEuler Y i E.obj M ∈ s)
      (he E) ?_ d B (smooth_localProjectiveBound ℂ d B)
    intro M hM F p hp ih
    have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := F.obj) p
    have h : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    have ht := (h.map_of_exact (pushforward i)).singleTriangle_distinguished
    have eq : ambientEuler Y i E.obj F.obj =
        ambientEuler Y i E.obj (kernel p) + ambientEuler Y i E.obj M :=
      (homEuler_triangle_right ℂ _ ht (G.obj E.obj) (hf E.obj (kernel p)) (hf E.obj M)).2
    rw [← (sub_eq_iff_eq_add'.mpr eq)]
    exact hs _ (he E F) _ ih
  refine bundle_resolution_induction ℂ (fun M ↦ ambientEuler Y i M B ∈ s) hb ?_
    d A (smooth_localProjectiveBound ℂ d A)
  intro M hM E p hp ih
  have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := E.obj) p
  have h : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have ht := (h.map_of_exact (pushforward i)).singleTriangle_distinguished
  have eq : ambientEuler Y i E.obj B =
      ambientEuler Y i (kernel p) B + ambientEuler Y i M B :=
    (homEuler_triangle_left ℂ _ ht (G.obj B) (hf (kernel p) B) (hf M B)).2
  rw [← (sub_eq_iff_eq_add'.mpr eq)]
  exact hs _ (hb E) _ ih

end DKInequality
