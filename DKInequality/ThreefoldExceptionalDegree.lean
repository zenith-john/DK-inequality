module

public import DKInequality.ThreefoldExceptionalTwists
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import all DKInequality.ThreefoldTarget

/-! Restriction degrees along the exceptional curve in the threefold construction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s)

local notation "E" => threefoldExceptional o
local notation "π" => threefoldExceptionalProjection o
/-- The degree of restriction is the intersection with the exceptional curve. -/
def threefoldExceptionalIntersection (L : LineBundleClass (threefoldBlownUpBase o)) : ℤ :=
  letI : (E).Over (Spec (.of k)) := ⟨π⟩
  LineBundleClass.eulerDegree k (LineBundleClass.pullback (threefoldExceptionalι o) L)

/-- Every surface class pulled back to the point blowup pairs trivially with `E`. -/
theorem threefoldExceptional_intersection_pullback (D : LineBundleClass S) :
    threefoldExceptionalIntersection o
      (LineBundleClass.pullback (threefoldBaseBlowupMap o) D) = 0 := by
  unfold threefoldExceptionalIntersection
  rw [threefoldExceptional_pullback_trivial, LineBundleClass.eulerDegree_one]

private theorem exceptional_noetherian (e : projectiveLine k ≅ E) : IsNoetherian (E) :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
    (e.inv ≫ (projectiveLine k ↘ Spec (.of k)))

variable [SmoothOfRelativeDimension 2 s] [IsIntegral S]

/-- The positive twist is the ideal line, so its signed powers have degree `a` on `E`. -/
theorem threefoldExceptional_intersection_zpow (a : ℤ) :
    threefoldExceptionalIntersection o
      (LineBundleClass.mk (threefoldExceptionalIdealLine o) ^ a) = a := by
  let _ : (E).Over (Spec (.of k)) := ⟨π⟩
  obtain ⟨e, he, hc⟩ := threefoldExceptional_projectiveLine_zpow o
  have : IsNoetherian (E) := exceptional_noetherian o e
  unfold threefoldExceptionalIntersection
  rw [← LineBundleClass.eulerDegree_pullback_of_isIso (k := k) e.hom he]
  exact hc a

/-- The exceptional curve has self-intersection `−1`. -/
theorem threefoldExceptional_self_intersection :
    threefoldExceptionalIntersection o (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ =
      -1 := by
  simpa only [zpow_neg_one] using threefoldExceptional_intersection_zpow o (-1)

/-- Computing the intersection of `g^*D + a E` with `E` recovers the signed coefficient. -/
theorem threefoldExceptional_intersection_general (D : LineBundleClass S) (a : ℤ) :
    threefoldExceptionalIntersection o
      (LineBundleClass.pullback (threefoldBaseBlowupMap o) D *
        (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ ^ a) = -a := by
  rw [← threefoldExceptional_intersection_zpow o (-a), zpow_neg, inv_zpow]
  unfold threefoldExceptionalIntersection
  rw [LineBundleClass.pullback_mul, threefoldExceptional_pullback_trivial, one_mul]

/-- The quotient in the elementary transform has degree `m` on the exceptional curve. -/
theorem threefoldExceptionalTwist_degree (m : ℕ) :
    letI : (E).Over (Spec (.of k)) := ⟨π⟩
    InvertibleSheaf.eulerDegree k (threefoldExceptionalTwist o m) = m := by
  let _ : (E).Over (Spec (.of k)) := ⟨π⟩
  have h := threefoldExceptional_intersection_zpow o (m : ℤ)
  unfold threefoldExceptionalIntersection at h
  rw [zpow_natCast, LineBundleClass.pullback_pow, LineBundleClass.pullback_mk,
    ← LineBundleClass.mk_tensorPow, LineBundleClass.eulerDegree_mk] at h
  exact h

/-- The Euler characteristic of the actual elementary-transform quotient
on the exceptional divisor, including the constant term. -/
theorem threefoldExceptionalTwist_euler (m : ℕ) :
    letI : (E).Over (Spec (.of k)) := ⟨π⟩
    Scheme.Modules.eulerCharBelow k (E) (threefoldExceptionalTwist o m).obj 2 = (m : ℤ) + 1 := by
  let _ : (E).Over (Spec (.of k)) := ⟨π⟩
  obtain ⟨e, he, _⟩ := threefoldExceptional_projectiveLine_conormal o
  have : IsNoetherian (E) := exceptional_noetherian o e
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := hid ▸ inferInstance
  have hsq : IsPullback e.hom (projectiveLine k ↘ Spec (.of k)) (π)
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    .of_horiz_isIso ⟨by rw [hid, Category.comp_id]; exact he⟩
  have ht := threefoldExceptionalTwist_degree o m
  have h₀ : Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 0) = 1 :=
    (projectiveLine.cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)
  have h₁ : Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hχ : Scheme.Modules.eulerCharBelow k (E) (InvertibleSheaf.trivial (E)).obj 2 = 1 := by
    rw [Scheme.Modules.eulerCharBelow_two,
      ← finrank_cohomology_trivial_eq_of_isPullback (k := k) (K := k) hsq 0,
      ← finrank_cohomology_trivial_eq_of_isPullback (k := k) (K := k) hsq 1, h₀, h₁]
    norm_num
  rw [InvertibleSheaf.eulerDegree_def, hχ] at ht
  exact sub_eq_iff_eq_add.mp ht

end DKInequality