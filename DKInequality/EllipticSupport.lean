module

public import DKInequality.TwistTransport
public import DKInequality.SupportMultisection
public import DKInequality.SupportStalk
public import DKInequality.EllipticSelfExtension
public import DKInequality.FourfoldSupportAssembly

/-! Detecting a nonconstant elliptic projection on the support by restricting
the infinitesimal twist to a finite multisection. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance supportDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance supportLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

def ellipticFactor : SmoothProjectiveComplex 1 where
  scheme := baseEllipticCurve.toScheme
  toBase := baseEllipticCurve.toOver.hom
  integral := inferInstance
  smoothDimension :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq _ baseEllipticCurve_dim
  projective := baseEllipticCurve_projective

theorem infinite_image_retraction {d : ℕ} (X : SmoothProjectiveComplex d)
    (E : SmoothProjectiveComplex 1) (g : X.scheme ⟶ E.scheme) (hg : g ≫ E.toBase = X.toBase)
    (Q : CoherentDerived X.scheme) (hQ : IsExceptional ℂ Q) (n : ℤ)
    (hinf : (g '' {x | Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x)}).Infinite)
    {V : E.scheme.Modules} {a : 𝟙_ E.scheme.Modules ⟶ V} {b : V ⟶ 𝟙_ E.scheme.Modules}
    {w : a ≫ b = 0} (hs : (ShortComplex.mk a b w).ShortExact) :
    ∃ N : E.scheme.Modules, N.IsFinitePresentation ∧
      Nontrivial (N.presheaf.stalk (genericPoint E.scheme)) ∧ IsSplitMono (a ▷ N) := by
  have : X.scheme.IsProjectiveOver ℂ := X.projective
  have : IsProper X.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : E.scheme.IsProjectiveOver ℂ := E.projective
  have : IsProper E.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : SmoothOfRelativeDimension 1 E.toBase := E.smoothDimension
  have : IsLocallyNoetherian E.scheme := LocallyOfFiniteType.isLocallyNoetherian E.toBase
  let M := (homologyFunctor _ n).obj Q.obj
  have : M.IsFinitePresentation := Q.property.2 n
  have hc : IsClosed {x | Nontrivial (M.presheaf.stalk x)} := by
    apply M.isClosed_setOf_nontrivial_stalk
    intro U
    have := M.finitePresentation_sections_of_isAffineOpen U U.property
    infer_instance
  obtain ⟨C, i, hi, _, hsub, hsur, hfin⟩ := exists_support_multisection g hg _ hc hinf
  let N := (Scheme.Modules.pullback i).obj M
  refine ⟨(pushforward (i ≫ g)).obj N, inferInstance, ?_,
    exceptionalTwist_directImage Q hQ g i hs n⟩
  obtain ⟨y,hy⟩ := (i ≫ g).surjective (genericPoint E.scheme)
  rw [← hy]
  exact nontrivial_stalk_pushforward (i ≫ g) N y
    ((nontrivial_stalk_pullback i M y).mpr (hsub (Set.mem_range_self y)))

end DKInequality
