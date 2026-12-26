module

public import DKInequality.TwistTraceBundle
public import DKInequality.BundleResolution
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
public import TauCeti.CategoryTheory.Monoidal.Closed.Kernels

/-! On a smooth projective curve the dual sheaf of any finitely presented
module is a vector bundle. A presentation exhibits it as a kernel from a
vector bundle. The image has local projective dimension at most one. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.TwistTrace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (E : SmoothProjectiveComplex 1)

private theorem kernel_from_bundle (B : FiniteLocallyFreeSheaf E.scheme)
    {N : E.scheme.Modules} [N.IsFinitePresentation] (f : B.obj ⟶ N) :
    isFiniteLocallyFree E.scheme (kernel f) := by
  have : SmoothOfRelativeDimension 1 (E.scheme ↘ Spec (.of ℂ)) := E.smoothDimension
  have : Smooth E.toBase := SmoothOfRelativeDimension.smooth 1 (E.scheme ↘ Spec (.of ℂ))
  have : IsLocallyNoetherian E.scheme := LocallyOfFiniteType.isLocallyNoetherian E.toBase
  let I := Abelian.image f
  let g := Abelian.factorThruImage f
  have : I.IsFinitePresentation := isFinitePresentation_kernel (cokernel.π f)
  have : (kernel g).IsFinitePresentation := isFinitePresentation_kernel g
  have hb : LocalProjectiveBound I 1 := smooth_localProjectiveBound ℂ 1 I
  have hk : isFiniteLocallyFree E.scheme (kernel g) := (hb.kernel B g).bundle
  let e : kernel g ≅ kernel f :=
    (kernelCompMono g (Abelian.image.ι f)).symm ≪≫ kernelIsoOfEq (Abelian.image.fac f)
  exact (isFiniteLocallyFree E.scheme).prop_of_iso e hk

/-- Taking one dual on a smooth projective curve produces a vector bundle,
even when the original sheaf has torsion. -/
theorem dual_isFiniteLocallyFree (M : E.scheme.Modules) [M.IsFinitePresentation] :
    isFiniteLocallyFree E.scheme ((ihom M).obj (𝟙_ E.scheme.Modules)) := by
  have : E.scheme.IsProjectiveOver ℂ := E.projective
  have : IsProper (E.scheme ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian E.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian (E.scheme ↘ Spec (.of ℂ))
  obtain ⟨B, p, hp⟩ := exists_bundle_cover ℂ M
  have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel p
  let K : FiniteLocallyFreeSheaf E.scheme := ⟨kernel p, kernel_from_bundle E B p⟩
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have : K.dual.obj.IsFinitePresentation := K.dual.property.2
  let e := TauCeti.ihomIsoKernelOfIsColimit (kernel.ι p) p (kernel.condition p)
    hs.gIsCokernel (𝟙_ E.scheme.Modules)
  exact (isFiniteLocallyFree E.scheme).prop_of_iso e.symm
    (kernel_from_bundle E B.dual (N := K.dual.obj)
      ((pre (kernel.ι p)).app (𝟙_ E.scheme.Modules)))

end DKInequality.TwistTrace
