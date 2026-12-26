module

public import DKInequality.ProjectiveGenerators

/-! The actual Euler matrix on the two families of generators of the
elementary-transform threefold. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveGeneration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

section Tensor
variable {X : Scheme.{0}} (K : InvertibleSheaf X)
local notation "L" => (InvertibleSheaf.toFiniteLocallyFree X).obj K

def dual_cancel (Z : X.Modules) : (Z ⊗ (L).obj) ⊗ (L).dual.obj ≅ Z :=
  (α_ _ _ _) ≪≫ (tensorLeft Z).mapIso K.evaluationDualIsoSheaf ≪≫ ρ_ _

def cancel_line (Z N : X.Modules) (d : Z ⊗ K.obj ≅ K.obj) (e : N ⊗ K.obj ≅ Z) :
    (L).dual.obj ≅ N :=
  (λ_ _).symm ≪≫ (tensorRight _).mapIso
    (K.evaluationDualIsoSheaf.symm ≪≫ (tensorRight _).mapIso d.symm ≪≫
      dual_cancel K Z ≪≫ e.symm) ≪≫ dual_cancel K N

def move_left (E F : FiniteLocallyFreeSheaf X) :
    ((L) ⊗ E).dual.obj ⊗ F.obj ≅ (E.dual.obj ⊗ F.obj) ⊗ (L).dual.obj :=
  (isFiniteLocallyFree X).ι.mapIso
    ((tensorRight F).mapIso (leftDualTensorIso (L) E) ≪≫
      α_ E.dual (L).dual F ≪≫ (tensorLeft E.dual).mapIso (β_ (L).dual F) ≪≫
      (α_ E.dual F (L).dual).symm)

def move_right (E F : FiniteLocallyFreeSheaf X) :
    E.dual.obj ⊗ ((L) ⊗ F).obj ≅ (E.dual.obj ⊗ F.obj) ⊗ (L).obj :=
  (tensorLeft _).mapIso (β_ _ _) ≪≫ (α_ _ _ _).symm

end Tensor

theorem both_twisted (Y : SmoothProjectiveComplex 3)
    (K : InvertibleSheaf Y.scheme) (E F : FiniteLocallyFreeSheaf Y.scheme) :
    let L := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj K
    sheafEuler Y (L ⊗ E).obj (L ⊗ F).obj = sheafEuler Y E.obj F.obj := by
  intro L
  have : (L ⊗ F).obj.IsFinitePresentation := (L ⊗ F).property.2
  have : F.obj.IsFinitePresentation := F.property.2
  have e := move_left K E (L ⊗ F) ≪≫
    (tensorRight _).mapIso (move_right K E F) ≪≫ dual_cancel K _
  exact (bundle_sheafEuler Y (L ⊗ E) (L ⊗ F).obj).trans
    ((eulerCharBelow_congr ℂ e _).trans (bundle_sheafEuler Y E F.obj).symm)

def pullback_hom {B Y : Scheme.{0}} (p : Y ⟶ B) (E F : FiniteLocallyFreeSheaf B) :
    ((FiniteLocallyFreeSheaf.pullback p).obj E).dual.obj ⊗
      ((FiniteLocallyFreeSheaf.pullback p).obj F).obj ≅
      (Scheme.Modules.pullback p).obj (E.dual ⊗ F).obj := by
  let d := (isFiniteLocallyFree Y).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso p E)
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj p F]
  exact (tensorRight _).mapIso
    (d.symm ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual)) ≪≫
    ((pullbackTensorLeftIso p E.dual.obj).app F.obj).symm


section Blocks

variable {B : Scheme.{0}} (Y : SmoothProjectiveComplex 3) (p : Y.scheme ⟶ B)
  (K : InvertibleSheaf Y.scheme) (E F : FiniteLocallyFreeSheaf B)

local notation "L" => (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj K
local notation "P" => FiniteLocallyFreeSheaf.pullback p

theorem block_zero :
    sheafEuler Y ((P).obj E).obj ((P).obj F).obj =
      sheafEuler Y ((Scheme.Modules.pullback p).obj E.obj)
        ((Scheme.Modules.pullback p).obj F.obj) := by
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]

theorem block_upper :
    sheafEuler Y ((P).obj E).obj ((L) ⊗ (P).obj F).obj =
      eulerCharBelow ℂ Y.scheme
        ((Scheme.Modules.pullback p).obj (E.dual ⊗ F).obj ⊗ K.obj) 4 := by
  have : ((L) ⊗ (P).obj F).obj.IsFinitePresentation := ((L) ⊗ (P).obj F).property.2
  rw [bundle_sheafEuler]
  exact eulerCharBelow_congr ℂ (move_right K ((P).obj E) ((P).obj F) ≪≫
    (tensorRight _).mapIso (pullback_hom p E F)) _

theorem block_lower (N : Y.scheme.Modules) (d : (L).dual.obj ≅ N) :
    sheafEuler Y ((L) ⊗ (P).obj E).obj ((P).obj F).obj =
      eulerCharBelow ℂ Y.scheme
        ((Scheme.Modules.pullback p).obj (E.dual ⊗ F).obj ⊗ N) 4 := by
  have : ((P).obj F).obj.IsFinitePresentation := ((P).obj F).property.2
  rw [bundle_sheafEuler]
  exact eulerCharBelow_congr ℂ (move_left K ((P).obj E) ((P).obj F) ≪≫
    (tensorRight _).mapIso (pullback_hom p E F) ≪≫ (tensorLeft _).mapIso d) _

end Blocks

end DKInequality.ProjectiveGeneration
