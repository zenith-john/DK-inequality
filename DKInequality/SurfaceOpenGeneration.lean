module

public import DKInequality.ProjectiveGenerators
public import DKInequality.ThreefoldTwistDescent

/-! Localization of generation along an open where a morphism is an open immersion.
We resolve coherent extensions on the smooth surface before lifting to the blowup. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.CoherentLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X U B : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X]
    [B.Over (Spec (.of ℂ))] [B.IsProjectiveOver ℂ] [Nonempty B]
    [SmoothOfRelativeDimension 2 (B ↘ Spec (.of ℂ))]
    [HasDerivedCategory X.Modules] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (p : X ⟶ B) [IsOpenImmersion (j ≫ p)] [QuasiCompact (j ≫ p)]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "S" => singleFunctor X.Modules 0

theorem of_surface_open
    (boundary : ∀ N : X.Modules, N.IsFinitePresentation →
      IsZero (N.restrict j) → P ((S).obj N))
    (hp : ∀ E : FiniteLocallyFreeSheaf B, P ((S).obj ((Scheme.Modules.pullback p).obj E.obj)))
    (M : X.Modules) [M.IsFinitePresentation] : P ((S).obj M) := by
  have : IsProper (B ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian (B ↘ Spec (.of ℂ))
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace (B ↘ Spec (.of ℂ))
  let k := j ≫ p
  let i := 𝟙 X
  let T : B.Modules → Prop := fun A ↦ extendsTo i j P (A.restrict k)
  have hd (N : X.Modules) (hN : N.IsFinitePresentation) (hz : IsZero (N.restrict j)) :
      P ((S).obj ((pushforward i).obj N)) :=
    P.prop_of_iso ((S).mapIso ((pushforwardId X).app N).symm) (boundary N hN hz)
  have he (E : FiniteLocallyFreeSheaf B) : T E.obj := by
    have : E.obj.IsFinitePresentation := E.property.2
    refine ⟨(Scheme.Modules.pullback p).obj E.obj, isFinitePresentation_pullback _ _,
      ⟨(restrictFunctorIsoPullback j).app _ ≪≫ (pullbackComp j p).app E.obj ≪≫
        ((restrictFunctorIsoPullback k).app E.obj).symm⟩, ?_⟩
    exact P.prop_of_iso ((S).mapIso ((pushforwardId X).app _).symm) (hp E)
  obtain ⟨A,hA,⟨e⟩⟩ := exists_isFinitePresentation_restrict_iso k (M.restrict j)
  suffices T A by
    obtain ⟨N,hN,⟨d⟩,hn⟩ := this
    exact P.prop_of_iso ((S).mapIso ((pushforwardId X).app M))
      ((of_open_iso i j P hd (d ≪≫ e)).mp hn)
  refine bundle_resolution_induction ℂ T he ?_ 2 A (smooth_localProjectiveBound ℂ 2 A)
  intro F hF E q hq ih
  have h : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  have hs : CartierRestriction.Extension ((kernel q).restrict k) (E.obj.restrict k)
      (F.restrict k) := ⟨_,_,_,h.map_of_exact (restrictFunctor k)⟩
  obtain ⟨L,hL,⟨dL⟩,hl⟩ := ih
  obtain ⟨H,hH,⟨dH⟩,hh⟩ := he E
  obtain ⟨N,hN,⟨dN⟩⟩ := exists_isFinitePresentation_restrict_iso j (F.restrict k)
  exact ⟨N,hN,⟨dN⟩,(of_open_presentation i j P hd
    (hs.transport dL.symm dH.symm dN.symm) hl).mp hh⟩

end DKInequality.CoherentLocalization
