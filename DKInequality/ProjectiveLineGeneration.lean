module

public import DKInequality.CoherentLocalization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal
import Mathlib.Algebra.Category.Grp.Zero

/-! A local criterion for generation by twists zero and one on a bundle
of projective lines. The complement of the affine line is handled by
the exact sequence of the section at infinity. -/

open CategoryTheory CategoryTheory.Limits DerivedCategory AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules MonoidalCategory

public section
noncomputable section
namespace DKInequality.CoherentLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

theorem off_support (M : X.Modules) (h : IsZero (M.restrict j)) (x : U) :
    Subsingleton (M.presheaf.stalk (j x)) := by
  let e := (restrictStalkNatIso j x).app M
  apply AddCommGrpCat.subsingleton_of_isZero
  apply IsZero.of_iso _ e.symm
  exact (toPresheaf U ⋙ TopCat.Presheaf.stalkFunctor _ x).map_isZero h

variable {Y B : Scheme.{0}} [IsLocallyNoetherian B] [CompactSpace B]
    [IsLocallyNoetherian X] [CompactSpace X] [QuasiCompact j]
    [HasDerivedCategory Y.Modules] (i : X ⟶ Y) [IsClosedImmersion i]
    (P : ObjectProperty (DerivedCategory Y.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "Φ" => pushforward i ⋙ singleFunctor Y.Modules 0


/-- On a trivializing open, the restriction of the line bundle L gives
the class of the section at infinity by subtracting the untwisted class. -/
theorem of_projective_chart (R : CommRingCat.{0}) [IsNoetherianRing R]
    (p : X ⟶ B) (k : Spec R ⟶ B) [IsOpenImmersion k] [QuasiCompact k]
    (q : U ⟶ Spec R) (h : j ≫ p = q ≫ k)
    (a : Spec (.of R[X]) ⟶ U) [IsOpenImmersion a] [QuasiCompact a]
    (ha : a ≫ q = AffineLine.projection R)
    (s : Spec R ⟶ U) [IsClosedImmersion s]
    (hc : ∀ x : U, x ∈ Set.range a ∨ x ∈ Set.range s)
    (L : X.Modules) [L.IsFinitePresentation]
    (hs : ∀ A : (Spec R).Modules, A.IsFinitePresentation →
      CartierRestriction.Extension ((Scheme.Modules.pullback q).obj A)
        ((Scheme.Modules.pullback q).obj A ⊗ (Scheme.Modules.pullback j).obj L)
        ((pushforward s).obj A))
    (boundary : ∀ N : X.Modules, N.IsFinitePresentation →
      IsZero (N.restrict j) → P ((Φ).obj N))
    (hp : ∀ A : B.Modules, A.IsFinitePresentation →
      P ((Φ).obj ((Scheme.Modules.pullback p).obj A)) ∧
      P ((Φ).obj ((Scheme.Modules.pullback p).obj A ⊗ L)))
    (M : X.Modules) [M.IsFinitePresentation] : P ((Φ).obj M) := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  refine of_affine_line i P R p k (a ≫ j) (by rw [Category.assoc,h,← Category.assoc,ha])
    ?_ (fun A hA ↦ (hp A hA).1) M
  intro N hN hn
  refine boundary_devissage i j P s boundary ?_ N ?_
  swap
  · intro x hx
    rcases hc x with ⟨u,rfl⟩ | hxs
    · have hz : IsZero ((N.restrict j).restrict a) :=
        hn.of_iso ((restrictFunctorComp a j).app N).symm
      exact (not_nontrivial_iff_subsingleton.mpr (off_support a _ hz u) hx).elim
    · exact hxs
  · intro A hA
    obtain ⟨H,hH,⟨e⟩⟩ := lift_pullback j p q k h A
    let D := (Scheme.Modules.pullback p).obj H
    obtain ⟨C,hC,⟨ec⟩⟩ := exists_isFinitePresentation_restrict_iso j ((pushforward s).obj A)
    let d : (D ⊗ L).restrict j ≅
        (Scheme.Modules.pullback q).obj A ⊗ (Scheme.Modules.pullback j).obj L :=
      (restrictFunctorIsoPullback j).app _ ≪≫ (pullbackTensorLeftIso j D).app L ≪≫
        (tensorRight _).mapIso (((restrictFunctorIsoPullback j).app D).symm ≪≫ e)
    have : D.IsFinitePresentation := isFinitePresentation_pullback _ _
    have : (D ⊗ L).IsFinitePresentation :=
      TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf) (M := D) (N := L)
    exact ⟨C,hC,⟨ec⟩,(of_open_presentation i j P boundary
      ((hs A hA).transport e.symm d.symm ec.symm) (hp H hH).1).mp (hp H hH).2⟩

end DKInequality.CoherentLocalization
