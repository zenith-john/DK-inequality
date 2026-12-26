module

public import DKInequality.CartierKernelBundle
public import DKInequality.CartierRestriction
public import DKInequality.FlagSelfIntersection

/-! Numerical self-intersection for effective Cartier immersions of smooth
positive-dimensional projective varieties, with coherent coefficients. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {n d : ℕ} (Y : SmoothProjectiveComplex n) (D : SmoothProjectiveComplex d)
    (i : D.scheme ⟶ Y.scheme) [IsClosedImmersion i]

theorem cartier_self_intersection (hn : 0 < n) (hd : 0 < d)
    (hi : i ≫ Y.toBase = D.toBase) (hc : i.ker.IsEffectiveCartier)
    (L : FiniteLocallyFreeSheaf D.scheme) (e : i.conormal.obj ≅ L.obj) :
    EulerRestriction Y D i L := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  apply eulerRestriction_of_bundles Y D i hn hd L
  intro E F hF
  have hE : E.obj.IsFinitePresentation := E.property.2
  obtain ⟨V, p, hp⟩ := exists_bundle_cover ℂ ((pushforward i).obj E.obj)
  have : V.obj.IsLocallyFree := V.property.1
  have : V.obj.IsFinitePresentation := V.property.2
  let K := cartierKernelBundle i V E hc p
  have : (kernel p).IsFinitePresentation := K.property.2
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  obtain ⟨W, _, ⟨α, β, u, hK⟩, ⟨γ, δ, v, hV⟩⟩ :=
    CartierRestriction.restrict_shortExact i hs
  let a := (tensorRight E.obj).mapIso (i.conormalObjIsoPullbackKer.symm ≪≫ e)
  have hA : ((Scheme.Modules.pullback i).obj i.ker.sheaf ⊗ E.obj).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation D.scheme.ringCatSheaf).prop_of_iso a.symm
      (L ⊗ E).property.2
  refine (ambientEuler_of_shortExact Y D i hn hd hi E.obj F K V hs hK hV).trans ?_
  exact congrArg (sheafEuler D E.obj F - ·) (sheafEuler_iso_left D a F)

end DKInequality
