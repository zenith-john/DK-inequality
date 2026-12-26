module

public import DKInequality.Segre
public import DKInequality.PolynomialProjectiveLine
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Projectivity of products over a field. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem closedImmersion_productMap {S X Y X' Y' : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (f' : X' ⟶ S) (g' : Y' ⟶ S)
    (i : X ⟶ X') (j : Y ⟶ Y') [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ f' = f) (hj : j ≫ g' = g) :
    IsClosedImmersion (pullback.map f g f' g' i j (𝟙 S)
      ((Category.comp_id _).trans hi.symm) ((Category.comp_id _).trans hj.symm)) := by
  rw [pullback_map_eq_pullbackFstFstIso_inv]
  infer_instance

variable (k : Type u) [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "π[" ι "]" => Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι k)

theorem projectiveOver_polynomial_iff_exists {X : Scheme.{u}} [X.Over S] :
    X.IsProjectiveOver k ↔
      ∃ (ι : Type u) (_ : Fintype ι) (f : X ⟶ polynomialProjective k ι),
        IsClosedImmersion f ∧ f ≫ π[ι] = X ↘ S := by
  constructor
  · intro h
    obtain ⟨M, _, _, _, j, hj, hjS⟩ := h.exists_isClosedImmersion
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
    let b := (Module.finBasis k M).reindex (Equiv.ulift.{u}.symm)
    let d := polynomialProjectiveBasisIso k b
    refine ⟨ULift (Fin (Module.finrank k M)), inferInstance, j ≫ d.inv, inferInstance, ?_⟩
    rw [Category.assoc, ← polynomialProjectiveBasisIso_over k b, Iso.inv_hom_id_assoc]
    exact comp_over j S
  · rintro ⟨ι, _, f, hf, hfS⟩
    let d := polynomialProjectiveBasisIso k (Pi.basisFun k ι)
    refine ⟨⟨(ι → k), inferInstance, inferInstance, inferInstance,
      f ≫ d.hom, inferInstance, ⟨?_⟩⟩⟩
    change (f ≫ d.hom) ≫ TauCeti.SymmetricAlgebra.projToSpec k (ι → k) = _
    rw [Category.assoc, polynomialProjectiveBasisIso_over k (Pi.basisFun k ι)]
    exact hfS

/-- The fiber product of two projective schemes over a field is projective. -/
theorem isProjectiveOver_pullback_of_over {X Y : Scheme.{u}} [X.Over S] [Y.Over S]
    [X.IsProjectiveOver k] [Y.IsProjectiveOver k]
    [h : (pullback (X ↘ S) (Y ↘ S)).Over S]
    (hh : pullback.fst (X ↘ S) (Y ↘ S) ≫ X ↘ S = h.hom) :
    (pullback (X ↘ S) (Y ↘ S)).IsProjectiveOver k := by
  obtain ⟨ι, _, i, hi, hiS⟩ := (projectiveOver_polynomial_iff_exists k).mp
    (inferInstance : X.IsProjectiveOver k)
  obtain ⟨κ, _, j, hj, hjS⟩ := (projectiveOver_polynomial_iff_exists k).mp
    (inferInstance : Y.IsProjectiveOver k)
  let g := pullback.map (X ↘ S) (Y ↘ S) π[ι] π[κ] i j (𝟙 S)
    ((Category.comp_id _).trans hiS.symm) ((Category.comp_id _).trans hjS.symm)
  have hg : IsClosedImmersion g := closedImmersion_productMap _ _ _ _ _ _ hiS hjS
  refine (projectiveOver_polynomial_iff_exists k).mpr
    ⟨ι × κ, inferInstance, g ≫ Segre.morphism k, inferInstance, ?_⟩
  rw [Category.assoc, Segre.morphism_over]
  dsimp only [g]
  rw [pullback.lift_fst_assoc, Category.assoc, hiS]
  exact hh

theorem isProjectiveOver_pullback {X Y : Scheme.{u}} [X.Over S] [Y.Over S]
    [X.IsProjectiveOver k] [Y.IsProjectiveOver k] :
    (pullback (X ↘ S) (Y ↘ S)).IsProjectiveOver k :=
  isProjectiveOver_pullback_of_over k pullback.condition

end DKInequality
end
