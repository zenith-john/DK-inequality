module

public import DKInequality.ThreefoldIndependent
public import DKInequality.HartogsTrace
public import DKInequality.NegativeProductDegree

/-! The fiber image has zero generic stalk in every degree on the
elementary-transform threefold. Only the two-dimensional first self-Ext
calculation on the source is needed. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

local instance deformationDerived (Y : Scheme.{0}) : HasDerivedCategory Y.Modules :=
  HasDerivedCategory.standard Y.Modules

local instance deformationExt (Y : Scheme.{0}) : HasExt.{1} Y.Modules :=
  HasExt.standard Y.Modules

local instance deformationLinear (Y : Scheme.{0}) [Y.Over (Spec (.of ℂ))] : Linear ℂ Y.Modules :=
  schemeGroundFieldLinear (Y ↘ Spec (.of ℂ))

local instance deformationPreadditive (X : Scheme.{0}) : MonoidalPreadditive X.Modules :=
  TauCeti.SheafOfModules.monoidalPreadditive X.sheaf

theorem IndependentFamily.le_self_ext {Y : SmoothProjectiveComplex 3} {d : ℕ}
    (D : IndependentFamily Y d) (P : CoherentDerived Y.scheme) (n : ℤ)
    (hm : Nontrivial (((homologyFunctor _ n).obj P.obj).presheaf.stalk (genericPoint Y.scheme))) :
    d ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧) := by
  let M := (homologyFunctor _ n).obj P.obj
  have : M.IsFinitePresentation := P.property.2 n
  refine bundle_le_self_ext Y D.V D.W D.a D.b D.w D.exact D.u P n ?_
  intro N x h
  let S := ShortComplex.mk D.a D.b D.w
  let R : UnitExtension Y.scheme :=
    ⟨_, (S.pull (D.u x)).f, (S.pull (D.u x)).g, (S.pull (D.u x)).zero, D.exact.pull _⟩
  have hr : IsSplitMono R.a := TwistTrace.splitMono_of_tensor_smooth Y R.a M hm
    (Lifts.split_pull S (D.u x) (tensorRight M)
      (extension_tensor D.V D.W D.a D.b D.w D.exact M) h)
  have := R.split_of_retraction hr
  apply D.independent x
  refine ⟨section_ R.b ≫ pullback.snd (D.u x) D.b, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  exact ((congrArg (· ≫ D.u x) (IsSplitEpi.id R.b)).trans (Category.id_comp _)).symm

theorem negativeProduct_vanishing : Subsingleton (Cohomology negativeProduct.obj 1) := by
  let _ := abelianVarietyOver baseEllipticCurve
  have : SmoothOfRelativeDimension 1 (baseEllipticCurve.toScheme ↘ Spec (.of ℂ)) :=
    ellipticFactor.smoothDimension
  have : IsProper (baseEllipticCurve.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper baseEllipticCurve.toOver.hom)
  exact NegativeProduct.vanishing negative_square negativeTwo negativeOne
    negativeTwo_no_sections negativeOne_no_sections

theorem surface_ideal_vanishing (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) :
    Subsingleton (Cohomology (threefoldSurfaceInclusion σ).ker.sheaf 1) := by
  obtain ⟨e⟩ := surface_ideal_iso σ hσ
  let l := (cohomologyFunctor _ 1).mapIso e
  have : Subsingleton ↑((cohomologyFunctor threefoldAbelianBase.toScheme 1).obj negativeProduct.obj) := negativeProduct_vanishing
  exact l.addCommGroupIsoToAddEquiv.injective.subsingleton

variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
  (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "Y" => threefoldTargetVariety σ o m a b hV hab
include hσ

theorem target_independent_family : Nonempty (IndependentFamily (Y) 3) :=
  independent_family_of_descent (Y) (targetToAbelian σ o m a b hV)
    (targetToAbelian_over σ o m a b hV)
    (split_of_target σ o m a b hV (surface_ideal_vanishing σ hσ))

theorem target_self_ext (P : CoherentDerived (Y).scheme) (n : ℤ)
    (hm : Nontrivial (((homologyFunctor _ n).obj P.obj).presheaf.stalk (genericPoint (Y).scheme))) :
    3 ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧) := by
  obtain ⟨D⟩ := target_independent_family σ hσ o m a b hV hab
  exact D.le_self_ext P n hm

open ThreefoldDerived

/-- This holds at every source point, with no assumption on the Picard
group, and does not require the image functor to be admissible. -/
theorem fiber_image_generic_zero (z : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (G : CoherentDerived (threefoldSourceVariety σ).scheme ⥤ CoherentDerived (Y).scheme)
    [G.Additive] [G.Linear ℂ] [G.CommShift ℤ] (hG : G.FullyFaithful) (n : ℤ) :
    Subsingleton (((homologyFunctor _ n).obj (G.obj (fiber σ z)).obj).presheaf.stalk
      (genericPoint (Y).scheme)) := by
  apply not_nontrivial_iff_subsingleton.mp
  intro hn
  have ht := target_self_ext σ hσ o m a b hV hab (G.obj (fiber σ z)) n hn
  rw [← (shiftedHomEquiv ℂ G hG (fiber σ z) (fiber σ z) 1).finrank_eq] at ht
  let _ := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
  have h₂ : Module.finrank ℂ (fiber σ z ⟶ (fiber σ z)⟦(1 : ℤ)⟧) = 2 :=
    (CoherentDerived.singleExtLinearEquiv ℂ (fiberModule σ z) (fiberModule σ z) 1).finrank_eq.symm.trans
      (fiber_self_ranks σ z).one
  exact (by decide : ¬ 3 ≤ 2) (ht.trans h₂.le)

theorem no_embedding_of_pairing
    (c : ZMod 3) (cl : CoherentDerived (Y).scheme → ThreefoldModular.Class)
    (he : ∀ U R, ThreefoldModular.euler c 1 (cl U) (cl R) = (homEuler ℂ U R : ZMod 3))
    (hr : ∀ U, ThreefoldModular.rank (cl U) ≠ 0 →
      ∃ n, Nontrivial (((homologyFunctor _ n).obj U.obj).presheaf.stalk (genericPoint (Y).scheme))) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (Y) := by
  refine ThreefoldModular.no_embedding σ o (Y) rfl cl he ?_
  intro U hU
  obtain ⟨n,hn⟩ := hr U hU
  exact target_self_ext σ hσ o m a b hV hab U n hn

end DKInequality.InfinitesimalTwist
