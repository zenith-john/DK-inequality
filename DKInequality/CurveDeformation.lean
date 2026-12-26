module

public import DKInequality.BundleDeformation
public import DKInequality.ThreefoldModular
public import DKInequality.TwistTrace
public import DKInequality.TwistTransport
public import DKInequality.SupportStalk
public import Mathlib.Algebra.Homology.ShortComplex.Pullback

/-! A curve detecting each nonzero extension suffices for the deformation
bound, even if the cohomology sheaf has torsion. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory

public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Subtracting the lift from the second projection lands in the kernel.
Only exactness of the original sequence after applying F is needed. -/
theorem Lifts.split_pull {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (S : ShortComplex C) {A : C} (u : A ⟶ S.X₃) (F : C ⥤ D) [F.Additive]
    (hs : (S.map F).ShortExact) (h : Lifts (F.map u) (F.map S.g)) :
    IsSplitMono (F.map (S.pull u).f) := by
  obtain ⟨l,hl⟩ := h
  let r := F.map (pullback.snd u S.g) - F.map (pullback.fst u S.g) ≫ l
  have hr : r ≫ F.map S.g = 0 := by
    unfold r
    rw [Preadditive.sub_comp, Category.assoc, ← hl, ← F.map_comp, ← F.map_comp,
      pullback.condition, sub_self]
  obtain ⟨p,hp⟩ := KernelFork.IsLimit.lift' hs.fIsKernel r hr
  have : Mono (F.map S.f) := hs.mono_f
  refine IsSplitMono.mk' ⟨p, (cancel_mono (F.map S.f)).mp ?_⟩
  change p ≫ F.map S.f = r at hp
  rw [Category.assoc, hp, Category.id_comp]
  unfold r
  rw [Preadditive.comp_sub, ← Category.assoc, ← F.map_comp, ← F.map_comp]
  simp

local instance curveDerived (Y : Scheme.{0}) : HasDerivedCategory Y.Modules :=
  HasDerivedCategory.standard Y.Modules

local instance curveLinear (Y : Scheme.{0}) [Y.Over (Spec (.of ℂ))] : Linear ℂ Y.Modules :=
  schemeGroundFieldLinear (Y ↘ Spec (.of ℂ))

local instance curvePreadditive (X : Scheme.{0}) : MonoidalPreadditive X.Modules :=
  TauCeti.SheafOfModules.monoidalPreadditive X.sheaf

theorem curve_split (Y : SmoothProjectiveComplex 3) (E : SmoothProjectiveComplex 1)
    (i : E.scheme ⟶ Y.scheme) {V : Y.scheme.Modules} (f : 𝟙_ Y.scheme.Modules ⟶ V)
    (M : Y.scheme.Modules) [M.IsFinitePresentation]
    (hm : Nontrivial (M.presheaf.stalk (genericPoint Y.scheme)))
    (h : IsSplitMono (f ▷ M)) :
    IsSplitMono ((Scheme.Modules.pullback i).map f) := by
  let F := Scheme.Modules.pullback i
  let e := pullbackObjUnitIso i
  have hn : Nontrivial ((F.obj M).presheaf.stalk (genericPoint E.scheme)) := by
    apply (nontrivial_stalk_pullback_of_finiteType i M _).mpr
    have hc : IsClosed {x | Nontrivial (M.presheaf.stalk x)} := by
      apply M.isClosed_setOf_nontrivial_stalk
      intro U
      have := M.finitePresentation_sections_of_isAffineOpen U U.property
      infer_instance
    exact (genericPoint_specializes (i (genericPoint E.scheme))).mem_closed hc hm
  have he : IsSplitMono ((e.inv ≫ F.map f) ▷ F.obj M) := by
    have : IsSplitMono (F.map f ▷ F.obj M) := splitTensor_pullback i f M h
    rw [comp_whiskerRight]
    infer_instance
  have := TwistTrace.splitMono_of_tensor E (e.inv ≫ F.map f) (F.obj M) hn he
  have hw : F.map f = e.hom ≫ (e.inv ≫ F.map f) := by simp
  change IsSplitMono (F.map f)
  rw [hw]
  infer_instance

/-- A bundle extension whose pullbacks along the indicated sections
are detected by smooth projective curves in the variety. -/
structure DetectedFamily (Y : SmoothProjectiveComplex 3) (d : ℕ) where
  V : FiniteLocallyFreeSheaf Y.scheme
  W : FiniteLocallyFreeSheaf Y.scheme
  a : 𝟙_ Y.scheme.Modules ⟶ V.obj
  b : V.obj ⟶ W.obj
  w : a ≫ b = 0
  exact : (ShortComplex.mk a b w).ShortExact
  u : (Fin d → ℂ) →ₗ[ℂ] (𝟙_ Y.scheme.Modules ⟶ W.obj)
  detects : ∀ x, x ≠ 0 → ∃ (E : SmoothProjectiveComplex 1) (i : E.scheme ⟶ Y.scheme),
    ¬ IsSplitMono ((Scheme.Modules.pullback i).map ((ShortComplex.mk a b w).pull (u x)).f)

theorem DetectedFamily.le_self_ext {Y : SmoothProjectiveComplex 3} {d : ℕ}
    (D : DetectedFamily Y d) (P : CoherentDerived Y.scheme) (n : ℤ)
    (hm : Nontrivial (((homologyFunctor _ n).obj P.obj).presheaf.stalk (genericPoint Y.scheme))) :
    d ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧) := by
  let M := (homologyFunctor _ n).obj P.obj
  have : M.IsFinitePresentation := P.property.2 n
  refine bundle_le_self_ext Y D.V D.W D.a D.b D.w D.exact D.u P n ?_
  intro N x h
  by_contra hx
  obtain ⟨E,i,hn⟩ := D.detects x hx
  exact hn (curve_split Y E i _ M hm (Lifts.split_pull (ShortComplex.mk D.a D.b D.w)
    (D.u x) (tensorRight M) (extension_tensor D.V D.W D.a D.b D.w D.exact M) h))

/-- A target-side reduction with a geometric test for the rank coordinate.
It suffices to give the pairing, show that nonzero rank requires some
generically nonzero cohomology, and detect the three twists on curves. -/
theorem no_embedding_of_curves
    (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (Y : SmoothProjectiveComplex 3) (D : DetectedFamily Y 3)
    (c : ZMod 3) (cl : CoherentDerived Y.scheme → ThreefoldModular.Class)
    (he : ∀ U R, ThreefoldModular.euler c 1 (cl U) (cl R) = (homEuler ℂ U R : ZMod 3))
    (hr : ∀ U, ThreefoldModular.rank (cl U) ≠ 0 →
      ∃ n, Nontrivial (((homologyFunctor _ n).obj U.obj).presheaf.stalk (genericPoint Y.scheme))) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) Y := by
  refine ThreefoldModular.no_embedding σ b Y rfl cl he ?_
  intro U hU
  obtain ⟨n,hn⟩ := hr U hU
  exact D.le_self_ext U n hn

end DKInequality.InfinitesimalTwist
