module

public import DKInequality.ThreefoldProjEulerAffine

/-! Direct images for twists of the projective bundle of a rank-two bundle.
In nonnegative degree the comparison is the canonical map from the corresponding
graded piece of the symmetric algebra. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

public section
noncomputable section
namespace DKInequality.ProjectiveTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X) (hr : ∀ x : X, E.rank x = 2)
local notation "F" => ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)
local notation "A" => ((gradedSymmetricAlgebra X).obj F).obj
local notation "π" => (A).relativeProjToBase

include hr in
theorem higher (m : ℤ) (hm : -1 ≤ m) (q : ℕ) :
    IsZero (((π).higherDirectImage (q + 1)).obj ((A).relativeProjTwistingSheaf m)) := by
  apply (π).isZero_higherDirectImage_succ_of_isBasis _ _ (frames_basis E hr)
  rintro _ ⟨U, rfl⟩
  exact frame_vanishing F U.property m hm _ (Or.inl (Nat.succ_pos _))

include hr in
theorem pushforward_negative (m : ℤ) (hm : m < 0) :
    IsZero ((pushforward (π)).obj ((A).relativeProjTwistingSheaf m)) := by
  let M := (pushforward (π)).obj ((A).relativeProjTwistingSheaf m)
  have hz : IsIso (0 : M ⟶ M) := by
    refine Scheme.Modules.Hom.isIso_of_isBasis _ (frames_basis E hr) fun U ↦ ?_
    have : Subsingleton Γ(M, U.val) := frame_no_sections F U.property m hm
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (Function.bijective_of_subsingleton _)
  exact ((isIsoZero_iff_source_target_isZero M M).mp hz).1

include hr in
theorem comparison_isIso (n : ℕ) :
    IsIso ((A).relativeProjToTwistingSheaf (rfl : (n : ℤ) = n)) := by
  refine Scheme.Modules.Hom.isIso_of_isBasis _ (frames_basis E hr) fun U ↦ ?_
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (frame_bijective F U.property n)

/-- The direct image of the positive tautological twist is the given
bundle in the quotient convention. -/
def pushforward_one :
    E.obj ≅ (pushforward (π)).obj ((A).relativeProjTwistingSheaf 1) := by
  have hi := comparison_isIso E hr 1
  let e := (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapIso
    ((gradedSymmetricAlgebraDegreeOneIso X).app F)
  let a : E.obj ≅ (A).X 1 := e.symm ≪≫
    eqToIso (degree_obj_obj ((gradedSymmetricAlgebra X).obj F) 1)
  exact a ≪≫ asIso ((A).relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1))

end DKInequality.ProjectiveTwist