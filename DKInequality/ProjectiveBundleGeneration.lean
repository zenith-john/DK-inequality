module

public import DKInequality.ProjectiveLineGeneration
public import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import DKInequality.ThreefoldSurfaceEulerGeneration
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! Generation by the two projective bundle summands. Noetherian induction
reduces to a single trivializing open over each reduced closed subscheme.
There are no smoothness or regularity assumptions on these subschemes. -/

open CategoryTheory CategoryTheory.Limits DerivedCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry MonoidalCategory TopologicalSpace

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveGeneration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {Y B D X : Scheme.{0}}

/-- A trivialization over an affine open meeting the given base.
The exact sequence includes all coherent coefficients on this open. -/
structure Chart (p : X ⟶ D) (L : X.Modules) where
  R : CommRingCat.{0}
  [noeth : IsNoetherianRing R]
  k : Spec R ⟶ D
  [openBase : IsOpenImmersion k]
  [qcBase : QuasiCompact k]
  [nonempty : Nonempty (Spec R)]
  U : Scheme.{0}
  j : U ⟶ X
  [openTotal : IsOpenImmersion j]
  [qcTotal : QuasiCompact j]
  q : U ⟶ Spec R
  square : IsPullback j q p k
  a : Spec (.of R[X]) ⟶ U
  [openLine : IsOpenImmersion a]
  [qcLine : QuasiCompact a]
  over : a ≫ q = AffineLine.projection R
  s : Spec R ⟶ U
  [closed : IsClosedImmersion s]
  cover : ∀ x : U, x ∈ Set.range a ∨ x ∈ Set.range s
  sequence : ∀ A : (Spec R).Modules, A.IsFinitePresentation →
    CartierRestriction.Extension ((Scheme.Modules.pullback q).obj A)
      ((Scheme.Modules.pullback q).obj A ⊗ (Scheme.Modules.pullback j).obj L)
      ((pushforward s).obj A)

attribute [instance] Chart.noeth Chart.openBase Chart.qcBase Chart.nonempty
  Chart.openTotal Chart.qcTotal Chart.openLine Chart.qcLine Chart.closed

variable [HasDerivedCategory Y.Modules] (π : Y ⟶ B) [Flat π]
    (L : FiniteLocallyFreeSheaf Y)
    (P : ObjectProperty (DerivedCategory Y.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "S" => singleFunctor Y.Modules 0

def blocks (A : B.Modules) : Prop :=
  P ((S).obj ((Scheme.Modules.pullback π).obj A)) ∧
  P ((S).obj ((Scheme.Modules.pullback π).obj A ⊗ L.obj))

omit [P.IsTriangulated] in
theorem blocks_base_change [IsLocallyNoetherian B]
    (hp : ∀ A : B.Modules, A.IsFinitePresentation → blocks π L P A)
    (r : D ⟶ B) [IsClosedImmersion r] (i : X ⟶ Y) (p : X ⟶ D)
    (H : IsPullback p i r π) (A : D.Modules) (hA : A.IsFinitePresentation) :
    P ((S).obj ((pushforward i).obj ((Scheme.Modules.pullback p).obj A))) ∧
    P ((S).obj ((pushforward i).obj
      ((Scheme.Modules.pullback p).obj A ⊗ (Scheme.Modules.pullback i).obj L.obj))) := by
  have := isIso_pushforwardBaseChange_app H A
  let M := (Scheme.Modules.pullback p).obj A
  let W := (Scheme.Modules.pullback π).obj ((pushforward r).obj A)
  let d : W ≅ (pushforward i).obj M := asIso ((pushforwardBaseChange H.toCommSq).app A)
  let e : W ⊗ L.obj ≅ (pushforward i).obj (M ⊗ (Scheme.Modules.pullback i).obj L.obj) :=
    β_ _ _ ≪≫ (tensorLeft _).mapIso d ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i L).app M ≪≫
      (pushforward i).mapIso ((tensorRight _).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i L)) ≪≫ β_ _ _)
  obtain ⟨h₀,h₁⟩ := hp ((pushforward r).obj A) inferInstance
  exact ⟨P.prop_of_iso ((S).mapIso d) h₀,P.prop_of_iso ((S).mapIso e) h₁⟩

/-- Test the two blocks over the original base. -/
theorem of_blocks [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian B]
    (charts : ∀ {D : Scheme.{0}} (r : D ⟶ B) [IsClosedImmersion r] [Nonempty D],
      Nonempty (Chart (pullback.fst r π) ((Scheme.Modules.pullback (pullback.snd r π)).obj L.obj)))
    (hp : ∀ A : B.Modules, A.IsFinitePresentation → blocks π L P A)
    (M : Y.Modules) [M.IsFinitePresentation] : P ((S).obj M) := by
  suffices aux : ∀ Z : Closeds B, ∀ (N : Y.Modules) [N.IsFinitePresentation],
      (∀ y, Nontrivial (N.presheaf.stalk y) → π y ∈ Z) → P ((S).obj N) from
    aux ⊤ M (fun _ _ ↦ trivial)
  intro Z
  apply wellFounded_lt.induction Z
  intro Z ih N hN hn
  let I := vanishingIdeal (X := B) Z
  let r := I.subschemeι
  let i := pullback.snd r π
  let p := pullback.fst r π
  have hr : Set.range r = (Z : Set B) := I.range_subschemeι.trans (coe_support_vanishingIdeal _)
  by_cases hZ : Nonempty I.subscheme
  · obtain ⟨c⟩ := charts r
    apply of_supported_sheaf i P _ N
    · intro y hy
      rw [show Set.range i = _ from Scheme.Pullback.range_snd r π,hr]
      exact hn y hy
    intro F hF
    have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian r
    have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace r
    have : IsLocallyNoetherian (pullback r π) := LocallyOfFiniteType.isLocallyNoetherian i
    have : CompactSpace ↥(pullback r π) := QuasiCompact.compactSpace_of_compactSpace i
    have : L.obj.IsFinitePresentation := L.property.2
    refine CoherentLocalization.of_projective_chart c.j i P c.R p c.k c.q c.square.w
      c.a c.over c.s c.cover _ c.sequence ?_
      (blocks_base_change π L P hp r i p (IsPullback.of_hasPullback r π)) F
    intro G hG hz
    let W := (Set.range c.k)ᶜ
    let Z' : Closeds B := ⟨r '' W, r.isClosedMap _ c.k.isOpenEmbedding.isOpen_range.isClosed_compl⟩
    have hlt : Z' < Z := by
      refine lt_of_le_not_ge (fun _ h ↦ hr.le (Set.image_subset_range _ _ h)) ?_
      intro h
      obtain ⟨z⟩ := c.nonempty
      obtain ⟨x,hx,he⟩ := h (hr.le ⟨c.k z,rfl⟩)
      exact hx ⟨z,(r.isClosedEmbedding.injective he).symm⟩
    apply ih Z' hlt ((pushforward i).obj G)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := SurfaceEuler.support_pushforward i G hy
    refine ⟨p x,?_,congrArg (fun f : pullback r π ⟶ B ↦ f x) (pullback.condition (f := r) (g := π))⟩
    intro he
    have hx' : x ∈ Set.range c.j := by
      rw [Scheme.Pullback.range_fst_of_isPullback c.square]
      exact he
    obtain ⟨u,rfl⟩ := hx'
    exact not_nontrivial_iff_subsingleton.mpr (CoherentLocalization.off_support c.j G hz u) hx
  · apply of_finite_supported_sheaf (T := fun _ : Empty ↦ Y) (fun _ ↦ 𝟙 Y) P
      (fun a ↦ a.elim) N
    intro y hy
    obtain ⟨x,_⟩ := hr.ge (hn y hy)
    exact (hZ ⟨x⟩).elim

end DKInequality.ProjectiveGeneration
