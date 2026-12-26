module

public import DKInequality.FourfoldVertexExceptional
public import DKInequality.PlaneKoszulBaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-! The local Koszul computation on products with projective space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CoherentDerived
local instance productPlaneDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local notation "P₂" => Proj (projectiveGrading ℂ 2)
local notation "π₂" => projectiveSpaceMap ℂ 2

/-- Cohomology on the actual support, including both negative twists. -/
@[expose] def PlaneProductAcyclic (z : P₂ ⟶ Spec (.of ℂ)) (m : ℕ) : Prop :=
  (∀ n : ℕ, Subsingleton (Cohomology
    (SheafOfModules.unit (projectiveSpaceProduct z m).ringCatSheaf) (n+1))) ∧
  ∀ d : ℤ, (d = -1 ∨ d = -2) → ∀ n : ℕ, Subsingleton (Cohomology
    ((Scheme.Modules.pullback (pullback.fst z (projectiveSpaceMap ℂ m))).obj
      (Proj.twistingSheaf (projectiveGrading ℂ 2) d)) n)

variable {T : Scheme.{0}} (B : AbelianFourfoldModel) (m : ℕ)

local notation "Xm" => projectiveProductVariety B.X m (projectiveProductGeometry B.X m)
local notation "πm" => projectiveSpaceMap ℂ m

theorem AbelianFourfoldModel.product_exceptional_of_acyclic
    (ha : PlaneProductAcyclic π₂ m) : HasComplexExceptional (Xm) := by
  obtain ⟨T, j, u, P, hj, hc, hs, hi, hu, ⟨e₁⟩, ⟨e₂⟩⟩ := B.localPlaneKoszul
  let x := B.X.toBase
  let t := j ≫ x
  let z := u ≫ t
  have hz : z = π₂ := by
    dsimp only [z, t, x]
    rw [← Category.assoc, hu, B.vertexPlane_over]
  have haz : PlaneProductAcyclic z m := hz.symm ▸ ha
  let jm := projectiveSpaceProductMap x j m
  let um := projectiveSpaceProductMap t u m
  have sj := projectiveSpaceProductMap_cartesian x j m
  have su := projectiveSpaceProductMap_cartesian t u m
  have si : IsPullback (um ≫ jm) (pullback.fst z πm) (pullback.fst x πm) B.vertexPlane := by
    rw [← hu]
    exact su.paste_horiz sj
  have : IsOpenImmersion jm := MorphismProperty.of_isPullback sj.flip hj
  have : IsClosedImmersion um := MorphismProperty.of_isPullback su.flip hi
  have : IsClosedImmersion (um ≫ jm) := MorphismProperty.of_isPullback si.flip inferInstance
  have : SmoothOfRelativeDimension m πm := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have : Smooth πm := SmoothOfRelativeDimension.smooth m _
  have : Flat (pullback.fst t πm) := inferInstance
  have : CompactSpace (projectiveSpaceProduct t m) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst t πm)
  have : (projectiveSpaceProduct t m).IsSeparated := ⟨by
    rw [← terminal.comp_from (pullback.fst t πm)]
    infer_instance⟩
  have : SmoothOfRelativeDimension 4 x := B.X.smoothDimension
  have : Smooth x := SmoothOfRelativeDimension.smooth 4 x
  have hln : IsLocallyNoetherian (projectiveSpaceProduct x m) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst x πm ≫ x)
  have : IsLocallyNoetherian (Xm).scheme := hln
  have : IsLocallyNoetherian (P₂) := LocallyOfFiniteType.isLocallyNoetherian π₂
  have : IsIntegral (projectiveSpaceProduct z m) := projectiveSpaceProduct_integral z m
  have : IsIso z.appTop := by
    rw [hz]
    have := projectiveSpaceMap_geometricallyIntegral ℂ 2
    exact Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral _ ⊤
  have : IsIso ((um ≫ jm) ≫ (pullback.fst x πm ≫ x)).appTop := by
    have he : (um ≫ jm) ≫ (pullback.fst x πm ≫ x) = pullback.fst z πm ≫ z :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) si.w).trans
        ((Category.assoc _ _ _).trans (congrArg (pullback.fst z πm ≫ ·)
          (B.vertexPlane_over.trans hz.symm))))
    rw [he, Scheme.Hom.comp_appTop]
    have := projectiveSpaceMap_geometricallyIntegral ℂ m
    have : IsIso (πm).appTop :=
      Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral _ ⊤
    have : IsIso (pullback.fst z πm).appTop := isIso_app_pullback_fst_of_isIso_appTop πm z ⊤
    infer_instance
  refine ⟨closedObj (um ≫ jm), ?_⟩
  apply closed_exceptional_of_local (pullback.fst x πm ≫ x) (um ≫ jm) jm um rfl
    (P.baseChange su) haz.1
  · intro n
    have : Subsingleton ↑((cohomologyFunctor (projectiveSpaceProduct (u ≫ t) m) n).obj
        ((Scheme.Modules.pullback (pullback.fst (u ≫ t) πm)).obj
          (Proj.twistingSheaf (projectiveGrading ℂ 2) (-1)))) := haz.2 (-1) (Or.inl rfl) n
    exact ((cohomologyFunctor _ n).mapIso
      (KoszulPair.restrictIso su P.first e₁)).addCommGroupIsoToAddEquiv.injective.subsingleton
  · intro n
    have : Subsingleton ↑((cohomologyFunctor (projectiveSpaceProduct (u ≫ t) m) n).obj
        ((Scheme.Modules.pullback (pullback.fst (u ≫ t) πm)).obj
          (Proj.twistingSheaf (projectiveGrading ℂ 2) (-2)))) := haz.2 (-2) (Or.inr rfl) n
    exact ((cohomologyFunctor _ n).mapIso
      (KoszulPair.restrictIso su P.second e₂)).addCommGroupIsoToAddEquiv.injective.subsingleton

end DKInequality.ProjectiveFourfold
