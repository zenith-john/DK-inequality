module

public import DKInequality.EulerTriangle
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! The class of objects pairing divisibly with a fixed object is triangulated.
No closure under direct summands is used. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

@[expose] public section
noncomputable section
namespace DKInequality

variable (k : Type*) [Field k] (d : ℤ) {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear k]

def DivisiblePair (X Y : C) : Prop :=
  HomFinite k X Y ∧ d ∣ homEuler k X Y

def leftPair (Y : C) : ObjectProperty C := fun X ↦ DivisiblePair k d X Y
def rightPair (X : C) : ObjectProperty C := fun Y ↦ DivisiblePair k d X Y

variable {k d} {X Y X' Y' : C}

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
theorem HomFinite.reindex (h : HomFinite k X Y) (a : ℤ)
    (e : ∀ i : ℤ, (X ⟶ Y⟦i+a⟧) ≃ₗ[k] (X' ⟶ Y'⟦i⟧)) :
    HomFinite k X' Y' ∧ homEuler k X' Y' = (a.negOnePow : ℤ) * homEuler k X Y := by
  have := h.1
  refine ⟨⟨fun i ↦ Module.Finite.equiv (e i), ?_⟩, ?_⟩
  · refine (h.2.preimage (Equiv.addRight a).injective.injOn).subset ?_
    intro i hi hz
    have : Subsingleton (X ⟶ Y⟦i+a⟧) := hz
    exact hi (e i).symm.injective.subsingleton
  · unfold homEuler
    rw [← finsum_comp_equiv (Equiv.addRight a) (f := fun i : ℤ ↦
      (-1 : ℤ) ^ i.natAbs * (Module.finrank k (X ⟶ Y⟦i⟧) : ℤ)), mul_finsum]
    congr 1
    funext i
    change _ = _ * ((-1 : ℤ) ^ (i+a).natAbs * (Module.finrank k (X ⟶ Y⟦i+a⟧) : ℤ))
    rw [(e i).finrank_eq, ← Int.coe_negOnePow, ← Int.coe_negOnePow,
      Int.negOnePow_add, Units.val_mul, Int.cast_id, Int.cast_id, ← mul_assoc, mul_left_comm _ (i.negOnePow : ℤ),
      ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
theorem DivisiblePair.reindex (h : DivisiblePair k d X Y) (a : ℤ)
    (e : ∀ i : ℤ, (X ⟶ Y⟦i+a⟧) ≃ₗ[k] (X' ⟶ Y'⟦i⟧)) :
    DivisiblePair k d X' Y' := by
  obtain ⟨hf, he⟩ := h.1.reindex a e
  exact ⟨hf, he.symm ▸ dvd_mul_of_dvd_right h.2 _⟩

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
theorem DivisiblePair.of_vanish (h : ∀ i : ℤ, Subsingleton (X ⟶ Y⟦i⟧)) :
    DivisiblePair k d X Y := by
  refine ⟨⟨fun i ↦ by infer_instance, Set.finite_empty.subset fun i hi ↦ (hi (h i)).elim⟩, ?_⟩
  simp [homEuler, Module.finrank_zero_of_subsingleton]

instance (Y : C) : (leftPair k d Y).IsClosedUnderIsomorphisms where
  of_iso e h := DivisiblePair.reindex h 0 fun i ↦
    Linear.homCongr k e ((shiftFunctorAdd' C 0 i (i+0) (add_comm _ _)).app Y ≪≫
      (shiftFunctor C i).mapIso ((shiftFunctorZero C ℤ).app Y))

instance (X : C) : (rightPair k d X).IsClosedUnderIsomorphisms where
  of_iso e h := DivisiblePair.reindex h 0 fun i ↦
    Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd C i 0).app _ ≪≫
      (shiftFunctorZero C ℤ).app _ ≪≫ (shiftFunctor C i).mapIso e)

variable [HasZeroObject C] [Pretriangulated C]

instance (Y : C) : (leftPair k d Y).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, DivisiblePair.of_vanish fun _ ↦
    ⟨fun a b ↦ (isZero_zero C).eq_of_src a b⟩⟩
  isStableUnderShiftBy a := ⟨fun X h ↦ DivisiblePair.reindex h (-a) fun i ↦
    (shiftBoth k X _ a).trans (Linear.homCongr k (Iso.refl _)
      ((shiftFunctorAdd' C (i + -a) a i (by omega)).symm.app Y))⟩
  toIsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    obtain ⟨hf, he⟩ := homEuler_triangle_left k T hT Y h₁.1 h₃.1
    exact ⟨hf, he.symm ▸ dvd_add h₁.2 h₃.2⟩)

instance (X : C) : (rightPair k d X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, DivisiblePair.of_vanish fun i ↦
    ⟨fun a b ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt a b⟩⟩
  isStableUnderShiftBy a := ⟨fun Y h ↦ DivisiblePair.reindex h a fun i ↦
    Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd' C a i (i+a) (add_comm _ _)).app Y)⟩
  toIsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    obtain ⟨hf, he⟩ := homEuler_triangle_right k T hT X h₁.1 h₃.1
    exact ⟨hf, he.symm ▸ dvd_add h₁.2 h₃.2⟩)

end DKInequality
