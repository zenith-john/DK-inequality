module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import Mathlib.SetTheory.Cardinal.Finite

/-! The symmetric categorical trace of the identity. A dualizable object
with invertible trace detects split monomorphisms and split epimorphisms
after tensoring. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

@[expose] public section
noncomputable section
namespace DKInequality.TwistTrace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section Category

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* D] [MonoidalCategory D] [BraidedCategory D]

/-- The trace of the identity relative to a chosen dual. -/
def dimension (X Y : C) [ExactPairing X Y] : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y

/-- Isomorphic objects have the same trace even with different choices of dual. -/
theorem dimension_congr {X Z : C} (e : X ≅ Z) (Y W : C)
    [p : ExactPairing X Y] [q : ExactPairing Z W] :
    dimension X Y = dimension Z W := by
  unfold dimension
  calc
    _ = η_ X Y ≫ e.hom ▷ Y ≫ (β_ Z Y).hom ≫ Y ◁ e.inv ≫ ε_ X Y := by
      rw [braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc, e.hom_inv_id,
        whiskerLeft_id, Category.id_comp]
    _ = _ := by
      rw [← ExactPairing.coevaluation_comp_rightMate_assoc p q, braiding_naturality_right_assoc,
        ← whisker_exchange_assoc, ExactPairing.rightMate_comp_evaluation,
        ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Compute the trace after applying a braided monoidal functor. -/
theorem dimension_map (F : C ⥤ D) [F.Braided] (X Y : C) [ExactPairing X Y] :
    @dimension D _ _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      ε F ≫ F.map (dimension X Y) ≫ η F := by
  simp only [dimension, Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation,
    Functor.map_comp, Functor.map_braiding, Category.assoc]

theorem dimension_map_eq [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Braided] [F.Additive]
    (X Y : C) [ExactPairing X Y] {n : ℕ}
    (h : @dimension D _ _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      n • 𝟙 (𝟙_ D)) :
    F.map (dimension X Y) = F.map (n • 𝟙 (𝟙_ C)) := by
  rw [dimension_map] at h
  rw [← cancel_epi (ε F), ← cancel_mono (η F), Category.assoc, h,
    F.map_nsmul, F.map_id, Category.assoc, Preadditive.nsmul_comp,
    Category.id_comp, Preadditive.comp_nsmul, Functor.Monoidal.ε_η]

variable {A B : C} (f : A ⟶ B) (X Y : C) [ExactPairing X Y]

/-- The normalized trace makes the identity functor a retract of tensoring
successively with the object and its dual. -/
private theorem tensor_retract (h : IsIso (dimension X Y)) :
    ∃ (i : ∀ A : C, A ⟶ (A ⊗ X) ⊗ Y) (r : ∀ A : C, (A ⊗ X) ⊗ Y ⟶ A),
      (∀ A, i A ≫ r A = 𝟙 A) ∧ f ≫ i B = i A ≫ f ▷ X ▷ Y ∧
      f ▷ X ▷ Y ≫ r B = r A ≫ f := by
  let t := (β_ X Y).hom ≫ ε_ X Y ≫ inv (dimension X Y)
  have ht : η_ X Y ≫ t = 𝟙 _ := by
    change _ ≫ _ ≫ _ ≫ _ = _
    rw [← Category.assoc (β_ X Y).hom, ← Category.assoc]
    exact IsIso.hom_inv_id (dimension X Y)
  refine ⟨fun A ↦ (ρ_ A).inv ≫ A ◁ (η_ X Y) ≫ (α_ A X Y).inv,
    fun A ↦ (α_ A X Y).hom ≫ A ◁ t ≫ (ρ_ A).hom, fun A ↦ ?_, ?_, ?_⟩
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ht,
      whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left, Category.assoc, Category.assoc]
  · rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
      Category.assoc, Category.assoc]

theorem splitMono_of_invertible_dimension (h : IsIso (dimension X Y))
    (hf : IsSplitMono (f ▷ X)) : IsSplitMono f := by
  obtain ⟨i, r, hir, hi, _⟩ := tensor_retract f X Y h
  refine IsSplitMono.mk' ⟨i B ≫ retraction (f ▷ X) ▷ Y ≫ r A, ?_⟩
  rw [← Category.assoc, hi, Category.assoc, ← comp_whiskerRight_assoc, IsSplitMono.id,
    id_whiskerRight, Category.id_comp, hir]

theorem splitEpi_of_invertible_dimension (h : IsIso (dimension X Y))
    (hf : IsSplitEpi (f ▷ X)) : IsSplitEpi f := by
  obtain ⟨i, r, hir, _, hr⟩ := tensor_retract f X Y h
  refine IsSplitEpi.mk' ⟨i B ≫ section_ (f ▷ X) ▷ Y ≫ r A, ?_⟩
  rw [Category.assoc, Category.assoc, ← hr, ← comp_whiskerRight_assoc, IsSplitEpi.id,
    id_whiskerRight, Category.id_comp, hir]

open MonoidalClosed

/-- Transpose the retraction in the module variable. This does not
require the module to be dualizable. -/
theorem splitMono_tensor_dual [Closed X] (a : 𝟙_ C ⟶ A)
    (ha : IsSplitMono (a ▷ X)) : IsSplitMono (a ▷ (ihom X).obj (𝟙_ C)) := by
  let L := (ihom X).obj (𝟙_ C)
  let u : X ⊗ A ⟶ X := (β_ X A).hom ≫ retraction (a ▷ X) ≫ (λ_ X).hom
  have hu : X ◁ a ≫ u = (ρ_ X).hom := by
    unfold u
    rw [braiding_naturality_right_assoc, IsSplitMono.id_assoc, braiding_tensorUnit_right,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let r : A ⊗ L ⟶ L := curry ((α_ X A L).inv ≫ u ▷ L ≫ (ihom.ev X).app (𝟙_ C))
  have hr : a ▷ L ≫ r = (λ_ L).hom := by
    apply uncurry_injective
    unfold r
    rw [uncurry_natural_left, uncurry_curry, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, hu, triangle_assoc_comp_right_assoc, uncurry_eq]
  exact IsSplitMono.mk' ⟨r ≫ (λ_ L).inv, by rw [← Category.assoc, hr, Iso.hom_inv_id]⟩

end Category

section Free

open SheafOfModules TauCeti.SheafOfModules

variable {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- In a finite basis the trace is the sum of the diagonal entries. -/
theorem dimension_free (R : Sheaf J CommRingCat.{0}) (I : Type) [Finite I] :
    dimension (free (R := ringCatSheaf R) I) (free I) =
      Nat.card I • 𝟙 (𝟙_ (SheafOfModules.{0} (ringCatSheaf R))) := by
  let := Fintype.ofFinite I
  rw [dimension, coevaluation_free, Preadditive.sum_comp]
  simp only [Category.assoc, braiding_naturality_assoc, ιFree_tensorHom_ιFree_evaluation,
    braiding_tensorUnit_left]
  rw [unitors_equal]
  simp [Nat.card_eq_fintype_card]


variable (R : Sheaf J CommRingCat.{0}) [∀ U, (J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
    [∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]

local instance (U : C) : MonoidalCategory (SheafOfModules.{0} ((ringCatSheaf R).over U)) :=
  TauCeti.SheafOfModules.monoidalCategory (R.over U)

local instance (U : C) : SymmetricCategory (SheafOfModules.{0} ((ringCatSheaf R).over U)) :=
  TauCeti.SheafOfModules.symmetricCategory (R.over U)

/-- Restricting the trace to a trivializing open gives multiplication by
the cardinality of the chosen basis. -/
theorem dimension_over (U : C) (X Y : SheafOfModules.{0} (ringCatSheaf R)) [ExactPairing X Y]
    {I : Type} [Finite I] (e : X.over U ≅ free I) :
    (dimension X Y).over U = (Nat.card I • 𝟙 (𝟙_ (SheafOfModules.{0} (ringCatSheaf R)))).over U := by
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  apply dimension_map_eq F X Y
  let := F.mapExactPairing X Y
  exact (dimension_congr (X := F.obj X) (q := exactPairingFree (R := R.over U) I) e (F.obj Y) (free I)).trans
    (dimension_free (R.over U) I)

end Free

end DKInequality.TwistTrace
