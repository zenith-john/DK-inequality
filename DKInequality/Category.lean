module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! Exceptionality and its functoriality in a linear category with shift. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

@[expose] public section

namespace DKInequality

variable (k : Type*) [Field k]
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasShift C ℤ] [HasShift D ℤ]

/-- In degree zero use the endomorphism space, and in all other degrees require vanishing. -/
def IsExceptional (Q : C) : Prop :=
  Module.finrank k (Q ⟶ Q) = 1 ∧
    ∀ i : ℤ, i ≠ 0 → Subsingleton (Q ⟶ Q⟦i⟧)

/-- A fully faithful linear functor commuting with shift induces linear equivalences
on all the shifted Hom spaces. -/
noncomputable def shiftedHomEquiv (F : C ⥤ D) [F.Additive] [F.Linear k] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (Q R : C) (i : ℤ) :
    (Q ⟶ R⟦i⟧) ≃ₗ[k] (F.obj Q ⟶ (F.obj R)⟦i⟧) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k) hF.homEquiv.bijective).trans
    (Linear.homCongr k (Iso.refl _) ((F.commShiftIso i).app R))

theorem exceptional_obj (F : C ⥤ D) [F.Additive] [F.Linear k] [F.CommShift ℤ]
    (hF : F.FullyFaithful) {Q : C} (hQ : IsExceptional k Q) :
    IsExceptional k (F.obj Q) := by
  have e : (Q ⟶ Q) ≃ₗ[k] (F.obj Q ⟶ F.obj Q) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) hF.homEquiv.bijective
  refine ⟨e.finrank_eq.symm.trans hQ.1, ?_⟩
  intro i hi
  let e := shiftedHomEquiv k F hF Q Q i
  exact ⟨fun a b ↦ e.symm.injective ((hQ.2 i hi).elim _ _)⟩

/-- The signed sum of shifted Hom dimensions. Its interpretation as an Euler pairing
requires finite-dimensional terms and finite support, as for the proper supports in the paper. -/
noncomputable def homEuler (Q R : C) : ℤ :=
  ∑ᶠ i : ℤ, (-1 : ℤ) ^ i.natAbs * (Module.finrank k (Q ⟶ R⟦i⟧) : ℤ)

theorem homEuler_obj (F : C ⥤ D) [F.Additive] [F.Linear k] [F.CommShift ℤ]
    (hF : F.FullyFaithful) (Q R : C) :
    homEuler k (F.obj Q) (F.obj R) = homEuler k Q R := by
  unfold homEuler
  congr 1
  funext i
  rw [(shiftedHomEquiv k F hF Q R i).finrank_eq]

theorem IsExceptional.homEuler_self {Q : C} (hQ : IsExceptional k Q) :
    homEuler k Q Q = 1 := by
  unfold homEuler
  rw [finsum_eq_single _ 0]
  · have h₀ := (Linear.homCongr k (Iso.refl Q) ((shiftFunctorZero C ℤ).app Q)).finrank_eq
    simp [h₀, hQ.1]
  · intro i hi
    have := hQ.2 i hi
    simp [Module.finrank_zero_of_subsingleton]

/-- Existence of an additive, linear, fully faithful functor commuting with shift.
The obstruction applies to exact functors since these carry the shift compatibility. -/
def HasEmbedding (C D : Type*) [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [HasShift C ℤ] [HasShift D ℤ] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.CommShift ℤ), Nonempty F.FullyFaithful

theorem no_embedding_of_exceptional {Q : C} (hQ : IsExceptional k Q)
    (hD : ∀ R : D, ¬ IsExceptional k R) : ¬ HasEmbedding k C D := by
  rintro ⟨F, hA, hL, hS, ⟨hF⟩⟩
  exact hD (F.obj Q) (exceptional_obj k F hF hQ)

/-- The exact embeddings relevant to the DK inequality. -/
def HasExactEmbedding (C D : Type*) [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [HasShift C ℤ] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
    [Pretriangulated C] [Pretriangulated D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.CommShift ℤ)
    (_ : F.IsTriangulated), Nonempty F.FullyFaithful

theorem HasExactEmbedding.hasEmbedding
    [HasZeroObject C] [HasZeroObject D]
    [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (h : HasExactEmbedding k C D) : HasEmbedding k C D := by
  obtain ⟨F, hA, hL, hS, _, hF⟩ := h
  exact ⟨F, hA, hL, hS, hF⟩

end DKInequality
