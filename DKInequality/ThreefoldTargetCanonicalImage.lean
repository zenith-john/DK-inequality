module

public import DKInequality.ThreefoldCanonicalImageGluing
public import DKInequality.ThreefoldTargetCenter
public import DKInequality.ThreefoldBundleSmooth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

public section
namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)
variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
variable (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
  (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

include hab in
theorem threefoldTargetCenter_smoothCurveCenter [SmoothOfRelativeDimension 2 p] :
    SmoothCurveCenter (threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o ≫ p)
      (threefoldTargetCenterι o m a b hV) := by
  have := threefoldBaseBlowup_smooth o
  have hc := threefoldTargetCenter_smooth o m a b hV hab
  refine ⟨threefoldTarget_smoothOfRelativeDimension o m a b hV
    (threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab),
    SmoothOfRelativeDimension.smooth 1 _, fun y ↦ ?_⟩
  obtain ⟨V, hy, t, z, _, hz, hr⟩ :=
    threefoldTargetCenterIdeal_affine_regularPair o m a b hV hab y
  exact ⟨V, hy, t, z, hz, hr⟩

include hab in
theorem threefoldTargetBlowupCanonicalMap_image_eq_exceptional
    [SmoothOfRelativeDimension 2 p] :
    let U := threefoldTarget o m a b hV
    let J := threefoldTargetCenterIdeal o m a b hV
    let W := J.blowup
    let q := J.blowupToBase
    letI : U.Over (Spec (.of k)) := ⟨threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o ≫ p⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o ≫ p⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let f : _ ⟶ N := canonicalPullbackMap k q 3
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g) := by
  exact (threefoldTargetCenter_smoothCurveCenter o m a b hV hab).image_eq_exceptional

end DKInequality
