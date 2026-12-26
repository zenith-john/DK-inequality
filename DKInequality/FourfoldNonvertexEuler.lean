module

public import DKInequality.FourfoldNonvertexConormal
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Exterior-power Euler factors on nonvertex fibers. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{0}}

private theorem freeClass_equiv (X : Scheme.{0}) {I J : Type} [Finite I] [Finite J]
    (e : I ≃ J) : bundleClass (free X I) = bundleClass (free X J) :=
  PresentedK0.of_congr (ObjectProperty.isoMk _
    ((SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso e.toIso))

private theorem freeClass_sum (X : Scheme.{0}) (I J : Type) [Finite I] [Finite J] :
    bundleClass (free X (I ⊕ J)) = bundleClass (free X I) + bundleClass (free X J) := by
  let E := free X I
  let F := free X J
  exact bundleClass_exact E _ F _
    (ShortComplex.Splitting.ofHasBinaryBiproduct E.obj F.obj).shortExact
    (Iso.refl _) (biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso I J) (Iso.refl _)

theorem bundleClass_free_fin (X : Scheme.{0}) (n : ℕ) :
    bundleClass (free X (Fin n)) = (n : ℤ) • bundleClass (free X (Fin 1)) := by
  induction n with
  | zero =>
    have h := (freeClass_equiv X (finSumFinEquiv (m := 0) (n := 1))).symm.trans
      (freeClass_sum X (Fin 0) (Fin 1))
    rw [Nat.cast_zero, zero_smul]
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  | succ n ih =>
    rw [← freeClass_equiv X (finSumFinEquiv (m := n) (n := 1)),
      freeClass_sum, ih, Nat.cast_succ, add_smul, one_smul]

/-- Alternating exterior powers through the given rank in the Grothendieck
group of vector bundles with its short exact sequence relations. -/
def exteriorEuler (r : ℕ) (E : FiniteLocallyFreeSheaf X) : BundleK₀ X :=
  ∑ j ∈ Finset.range (r+1),
    ((-1 : ℤ) ^ j) • bundleClass ((exteriorPower X j).obj E)

theorem exteriorEuler_zero_of_free {r : ℕ} (hr : r ≠ 0) (E : FiniteLocallyFreeSheaf X)
    (e : E ≅ free X (Fin r)) : exteriorEuler r E = 0 := by
  classical
  have h (j : ℕ) : bundleClass ((exteriorPower X j).obj E) =
      (r.choose j : ℤ) • bundleClass (free X (Fin 1)) := by
    let I := Set.powersetCard (Fin r) j
    let := Fintype.ofFinite I
    have hc : Fintype.card I = r.choose j := by
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
    have ha : bundleClass ((exteriorPower X j).obj E) = bundleClass (free X I) :=
      PresentedK0.of_congr ((exteriorPower X j).mapIso e ≪≫ exteriorPowerFreeIso X (Fin r) j)
    rw [ha, freeClass_equiv X (Fintype.equivFinOfCardEq hc), bundleClass_free_fin]
  simp only [exteriorEuler, h, ← mul_smul, ← Finset.sum_smul,
    Int.alternating_sum_range_choose_of_ne hr, zero_smul]

namespace ProjectiveFourfold.AbelianFourfoldModel
variable (B : AbelianFourfoldModel) (m : ℕ) {K : Type} [Field K]

theorem pointProduct_exteriorEuler (y : Spec (.of K) ⟶ B.Y.scheme) [IsClosedImmersion y] :
    exteriorEuler 4 (normalOfFreeConormal (B.pointProductConormalIso m y)) = 0 :=
  exteriorEuler_zero_of_free (by decide) _ (B.pointProductNormalIso m y)

theorem curveProduct_exteriorEuler (c : Spec (.of K) ⟶ B.I.subscheme) [IsClosedImmersion c] :
    exteriorEuler 2 (normalOfFreeConormal (B.curveProductConormalIso m c)) = 0 :=
  exteriorEuler_zero_of_free (by decide) _ (B.curveProductNormalIso m c)

end ProjectiveFourfold.AbelianFourfoldModel
end DKInequality
