module

public import DKInequality.PlaneKoszul
public import DKInequality.FourfoldProjective

/-! Exceptional objects from local Koszul presentations on a neighborhood of a plane. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

local instance planeDerivedCategory (X : Scheme.{0}) : HasDerivedCategory X.Modules := HasDerivedCategory.standard X.Modules
local instance planeHasExt (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

namespace CoherentDerived
variable {X Y Z : Scheme.{0}} [IsLocallyNoetherian X] (x : X ⟶ Spec (.of ℂ))
  (i : Z ⟶ X) [IsClosedImmersion i]

theorem closed_exceptional_of_local [IsIntegral Z] [IsIso (i ≫ x).appTop]
    (j : Y ⟶ X) [IsOpenImmersion j] [CompactSpace Y] [Y.IsSeparated]
    (u : Z ⟶ Y) [IsClosedImmersion u] (hu : u ≫ j = i) (P : KoszulPair u)
    (h₀ : ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1)))
    (h₁ : ∀ n, Subsingleton (Cohomology ((Scheme.Modules.pullback u).obj P.first.obj) n))
    (h₂ : ∀ n, Subsingleton (Cohomology ((Scheme.Modules.pullback u).obj P.second.obj) n)) :
    letI := schemeGroundFieldLinear x
    IsExceptional ℂ (closedObj i) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (j ≫ x)
  apply exceptional_single ℂ ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))
  · exact finrank_end_of_epi ℂ (restrictClosed i) (finrank_unit_pushforward x i _ rfl)
  intro n
  obtain ⟨e⟩ := ext_closed_self_excision j x i u hu (n+1)
  have : Subsingleton (Ext.{1} (Scheme.Modules.pushforward u |>.obj (SheafOfModules.unit Z.ringCatSheaf))
      (Scheme.Modules.pushforward u |>.obj (SheafOfModules.unit Z.ringCatSheaf)) (n+1)) :=
    P.self_vanish u ℂ h₀ h₁ h₂ n
  exact e.injective.subsingleton

end CoherentDerived

namespace ProjectiveFourfold
open CoherentDerived

local notation "P₂" => Proj (projectiveGrading ℂ 2)

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] (x : X ⟶ Spec (.of ℂ))
  (i : P₂ ⟶ X) [IsClosedImmersion i]

/-- Only the two bundle restrictions and exactness of the ideal resolution
are needed. The cohomology and the derived comparison follow in Lean. -/
theorem exceptional_plane_of_koszul
    (hi : i ≫ x = projectiveSpaceMap ℂ 2)
    (j : Y ⟶ X) [IsOpenImmersion j] [CompactSpace Y] [Y.IsSeparated]
    (u : P₂ ⟶ Y) [IsClosedImmersion u] (hu : u ≫ j = i) (P : KoszulPair u)
    (e₁ : (Scheme.Modules.pullback u).obj P.first.obj ≅
      Proj.twistingSheaf (projectiveGrading ℂ 2) (-1))
    (e₂ : (Scheme.Modules.pullback u).obj P.second.obj ≅
      Proj.twistingSheaf (projectiveGrading ℂ 2) (-2)) :
    letI := schemeGroundFieldLinear x
    IsExceptional ℂ (closedObj i) := by
  have : GeometricallyIntegral (projectiveSpaceMap ℂ 2) := projectiveSpaceMap_geometricallyIntegral ℂ 2
  have : IsIso (i ≫ x).appTop := by
    rw [hi]
    exact Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral _ ⊤
  apply closed_exceptional_of_local x i j u hu P
  · intro n
    have : Subsingleton ↑((cohomologyFunctor (P₂) (n+1)).obj
        (Proj.twistingSheaf (projectiveGrading ℂ 2) 0)) :=
      plane_structure_higher_vanish (Pi.basisFun ℂ (Fin 3)) (Nat.succ_pos n)
    exact ((cohomologyFunctor (P₂) (n+1)).mapIso
      (Proj.unitIsoTwistingSheafZero (projectiveGrading ℂ 2))).addCommGroupIsoToAddEquiv.injective.subsingleton
  · intro n
    have : Subsingleton ↑((cohomologyFunctor (P₂) n).obj
        (Proj.twistingSheaf (projectiveGrading ℂ 2) (-1))) :=
      plane_negative_twist_acyclic (Pi.basisFun ℂ (Fin 3)) (j := -1) (Or.inl rfl) n
    exact ((cohomologyFunctor (P₂) n).mapIso e₁).addCommGroupIsoToAddEquiv.injective.subsingleton
  · intro n
    have : Subsingleton ↑((cohomologyFunctor (P₂) n).obj
        (Proj.twistingSheaf (projectiveGrading ℂ 2) (-2))) :=
      plane_negative_twist_acyclic (Pi.basisFun ℂ (Fin 3)) (j := -2) (Or.inr rfl) n
    exact ((cohomologyFunctor (P₂) n).mapIso e₂).addCommGroupIsoToAddEquiv.injective.subsingleton

end ProjectiveFourfold
end DKInequality
