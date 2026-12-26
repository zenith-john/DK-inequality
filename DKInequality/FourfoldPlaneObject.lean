module

public import DKInequality.PlaneExceptional
public import DKInequality.FourfoldVertexPlane
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! The vertex-plane object and its two twists on the abelian fourfold. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "P₂" => Proj (projectiveGrading ℂ 2)

private theorem plane_twist_class (d : ℤ) :
    LineBundleClass.mk (X := P₂) ⟨Proj.twistingSheaf (projectiveGrading ℂ 2) d, inferInstance⟩ =
      LineBundleClass.mk (projectiveOOne ℂ 2) ^ d := by
  let V := Fin 3 → ℂ
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow
    (SymmetricAlgebra.ι ℂ V) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ V)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ V id (by simp)) d

variable {T : Scheme.{0}}

private abbrev negBundle (L : InvertibleSheaf T) :=
  (InvertibleSheaf.toFiniteLocallyFree T).obj L.dual

private theorem double_dual_iso (L : InvertibleSheaf T) :
    Nonempty (L.obj ≅ (FiniteLocallyFreeSheaf.dual (negBundle L)).obj) := by
  have h : LineBundleClass.mk L = LineBundleClass.mk L.dual.dual := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
  rw [LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.dual_obj] at h
  exact h

private theorem neg_restrict (u : P₂ ⟶ T) (L : InvertibleSheaf T) (d : ℤ)
    (h : LineBundleClass.pullback u (LineBundleClass.mk L) =
      LineBundleClass.mk (projectiveOOne ℂ 2) ^ d) :
    Nonempty ((Scheme.Modules.pullback u).obj (negBundle L).obj ≅
      Proj.twistingSheaf (projectiveGrading ℂ 2) (-d)) := by
  have he := plane_twist_class (-d)
  rw [zpow_neg, ← h, ← LineBundleClass.pullback_inv, LineBundleClass.inv_mk,
    LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj] at he
  exact ⟨he.some.symm⟩

namespace AbelianFourfoldModel

variable (B : AbelianFourfoldModel)

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules := HasDerivedCategory.standard X.Modules
local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules
local instance : IsLocallyNoetherian B.X.scheme := by
  have : SmoothOfRelativeDimension 4 B.X.toBase := B.X.smoothDimension
  have : Smooth B.X.toBase := SmoothOfRelativeDimension.smooth 4 _
  exact LocallyOfFiniteType.isLocallyNoetherian B.X.toBase

def vertexPlaneObject : CoherentDerived B.X.scheme :=
  CoherentDerived.closedObj B.vertexPlane

theorem vertexPlane_end :
    letI := schemeGroundFieldLinear B.X.toBase
    Module.finrank ℂ (B.vertexPlaneObject ⟶ B.vertexPlaneObject) = 1 := by
  let _ := schemeGroundFieldLinear B.X.toBase
  have : GeometricallyIntegral (projectiveSpaceMap ℂ 2) := projectiveSpaceMap_geometricallyIntegral ℂ 2
  have : IsIso (projectiveSpaceMap ℂ 2).appTop :=
    Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral _ ⊤
  let M := (Scheme.Modules.pushforward B.vertexPlane).obj (SheafOfModules.unit (P₂).ringCatSheaf)
  exact (CoherentDerived.singleHomLinearEquiv ℂ M M).finrank_eq.trans
    (CoherentDerived.finrank_end_of_epi ℂ (CoherentDerived.restrictClosed B.vertexPlane)
      (CoherentDerived.finrank_unit_pushforward B.X.toBase B.vertexPlane _ B.vertexPlane_over))

abbrev directionLine (j : T ⟶ B.X.scheme) : InvertibleSheaf T :=
  (InvertibleSheaf.pullback (j ≫ B.rowDirection)).obj (projectiveOOne ℂ 2)

/-- A local resolution with the specified restrictions of the two dual bundles. -/
def HasLocalPlaneKoszul : Prop :=
  ∃ (T : Scheme.{0}) (j : T ⟶ B.X.scheme) (u : P₂ ⟶ T) (P : CoherentDerived.KoszulPair u),
    IsOpenImmersion j ∧ CompactSpace T ∧ T.IsSeparated ∧ IsClosedImmersion u ∧
    u ≫ j = B.vertexPlane ∧
    Nonempty ((Scheme.Modules.pullback u).obj P.first.obj ≅
      Proj.twistingSheaf (projectiveGrading ℂ 2) (-1)) ∧
    Nonempty ((Scheme.Modules.pullback u).obj P.second.obj ≅
      Proj.twistingSheaf (projectiveGrading ℂ 2) (-2))

theorem vertexPlane_exceptional_of_local (h : B.HasLocalPlaneKoszul) :
    letI := schemeGroundFieldLinear B.X.toBase
    IsExceptional ℂ B.vertexPlaneObject := by
  obtain ⟨T, j, u, P, hj, hc, hs, hi, hu, ⟨e₁⟩, ⟨e₂⟩⟩ := h
  exact exceptional_plane_of_koszul B.X.toBase B.vertexPlane B.vertexPlane_over j u hu P e₁ e₂

/-- A Koszul resolution on any open neighborhood suffices. -/
theorem localPlaneKoszul_of_resolution
    (j : T ⟶ B.X.scheme) [IsOpenImmersion j] [CompactSpace T] [T.IsSeparated]
    (u : P₂ ⟶ T) [IsClosedImmersion u] (hu : u ≫ j = B.vertexPlane)
    (S : ShortComplex T.Modules) (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ (B.directionLine j).obj ⊗ (B.directionLine j).obj)
    (e₂ : S.X₂ ≅ (B.directionLine j).obj ⊞ (B.directionLine j).obj)
    (e₃ : S.X₃ ≅ u.ker.sheaf) :
    B.HasLocalPlaneKoszul := by
  let L := B.directionLine j
  let L₂ := L.tensorProduct L
  have h : LineBundleClass.pullback u (LineBundleClass.mk L) =
      LineBundleClass.mk (projectiveOOne ℂ 2) := by
    dsimp only [L, directionLine]
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, ← Category.assoc,
      hu, B.vertexPlane_rowDirection, LineBundleClass.pullback_id]
  obtain ⟨a⟩ := double_dual_iso L
  obtain ⟨b⟩ := double_dual_iso L₂
  let P : CoherentDerived.KoszulPair u :=
    ⟨negBundle L, negBundle L₂, S, hS, e₁ ≪≫ (L.tensorProductObjIso L).symm ≪≫ b,
      e₂ ≪≫ biprod.mapIso a a, e₃⟩
  obtain ⟨d₁⟩ := neg_restrict u L 1 (by rw [h, zpow_one])
  obtain ⟨d₂⟩ := neg_restrict u L₂ 2 (by
    rw [show L₂ = L.tensorProduct L from rfl, LineBundleClass.mk_tensorProduct,
      LineBundleClass.pullback_mul, h, zpow_two])
  exact ⟨T, j, u, P, inferInstance, inferInstance, inferInstance, inferInstance, hu, ⟨d₁⟩, ⟨d₂⟩⟩

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
