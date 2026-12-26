module

public import DKInequality.FourfoldPunctureSections
public import DKInequality.AbelianTopSixfold
public import DKInequality.FourfoldAbelianCanonical
public import DKInequality.FourfoldExceptionalNonempty
public import DKInequality.FourfoldTargetObstruction

/-! Connectedness of the full image centre and primeness of the discrepancy.
The connectedness argument takes place before choosing an incidence component. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "a₆" => fourfoldAbelianBase.toOver.hom

/-- The full image centre is connected for every matrix of the fixed
polarization, even before imposing transversality. -/
theorem abelian_center_connected (f : SectionMatrix fourfoldHyperplane) :
    ConnectedSpace (centerIdeal a₆ f).subscheme := by
  obtain ⟨M, hM, _, h⟩ := AbelianTop.exists_sixfold_nonzero
  exact abelian_center_connected_of_top_cohomology f M h

/-- The image is the connected common zero locus of the three linear
equations and the remaining minor. -/
theorem abelian_center_projection_connected (f : SectionMatrix fourfoldHyperplane) :
    _root_.IsConnected ((centerProjectionIdeal f).support : Set fourfoldAbelianBase.toScheme) :=
  (center_connected_iff_projection a₆ f).mp (abelian_center_connected f)

namespace AbelianFourfoldModel

variable (B : AbelianFourfoldModel)

attribute [local instance] abelian_center_connected

theorem I_connected : ConnectedSpace B.I.subscheme :=
  B.component.center_connected B.general B.z B.mem

theorem J_connected : ConnectedSpace B.J.subscheme := by
  have := B.I_connected
  exact B.component.strict_connected B.general B.z B.mem

theorem D_integral : IsIntegral B.D.subscheme :=
  B.D_integral_iff_I_connected.mpr B.I_connected

theorem F_integral : IsIntegral B.F.subscheme :=
  B.F_integral_iff_J_connected.mpr B.J_connected

/-- The discrepancy on this roof is a single prime divisor with coefficient
one. No connectedness or primeness hypothesis is needed. -/
theorem prime_discrepancy :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF :=
  B.prime_difference

/-- The only categorical input here concerns the target products. -/
theorem products_of_target_vanishing
    (hy : ∀ m, ¬ HasComplexExceptional
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) :
    PaperFourfoldProducts :=
  B.products_of_target_no_exceptional hy

/-- The prime discrepancy and source exceptional objects are already supplied. -/
theorem products_of_support_and_intersection
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m))
    (hi : ∀ m, B.ProductSelfIntersection m) :
    PaperFourfoldProducts :=
  B.products_of_self_intersection hl hi

theorem higher_of_support_and_intersection
    (hl : ∀ m, ExceptionalFiberSupport
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) (B.productTargetToBase m))
    (hi : ∀ m, B.ProductSelfIntersection m) :
    PaperHigherDimensional :=
  B.higher_of_self_intersection hl hi

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
