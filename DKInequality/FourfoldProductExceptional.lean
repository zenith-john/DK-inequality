module

public import DKInequality.PlaneProduct
public import DKInequality.ProjectiveSpaceCech
public import DKInequality.FourfoldAbelianCanonical

/-! Exceptional objects on all products of the source with projective space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "P₂" => Proj (projectiveGrading ℂ 2)
local notation "π₂" => projectiveSpaceMap ℂ 2

theorem planeProductAcyclic (m : ℕ) : PlaneProductAcyclic π₂ m := by
  have : CompactSpace (P₂) := QuasiCompact.compactSpace_of_compactSpace π₂
  have : (P₂).IsSeparated := ⟨by rw [← terminal.comp_from π₂]; infer_instance⟩
  constructor
  · intro n
    apply projectiveSpaceProduct_subsingleton_unit_cohomology π₂ m
    have : Subsingleton ↑((cohomologyFunctor (P₂) (n+1)).obj
        (Proj.twistingSheaf (projectiveGrading ℂ 2) 0)) :=
      plane_structure_higher_vanish (Pi.basisFun ℂ (Fin 3)) (Nat.succ_pos n)
    exact ((cohomologyFunctor (P₂) (n+1)).mapIso
      (Proj.unitIsoTwistingSheafZero (projectiveGrading ℂ 2))).addCommGroupIsoToAddEquiv.injective.subsingleton
  · intro d hd n
    let L : InvertibleSheaf (P₂) := ⟨Proj.twistingSheaf (projectiveGrading ℂ 2) d, inferInstance⟩
    exact projectiveSpaceProduct_subsingleton_cohomology π₂ m L n
      (plane_negative_twist_acyclic (Pi.basisFun ℂ (Fin 3)) hd n)

namespace AbelianFourfoldModel
variable (B : AbelianFourfoldModel)

theorem product_exceptional (m : ℕ) :
    HasComplexExceptional (projectiveProductVariety B.X m (projectiveProductGeometry B.X m)) :=
  B.product_exceptional_of_acyclic m (planeProductAcyclic m)

theorem product_no_embedding (m : ℕ)
    (hy : ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) :
    ¬ HasComplexDerivedEmbedding (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) :=
  no_complex_embedding_of_exceptional (B.product_exceptional m) hy

theorem products_of_target_no_exceptional
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme]
    (hy : ∀ m, ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) :
    PaperFourfoldProducts :=
  B.products_of_connected_center B.product_exceptional hy

theorem higher_of_target_no_exceptional
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme]
    (hy : ∀ m, ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) :
    PaperHigherDimensional :=
  paperHigherDimensional_of_product_family (B.products_of_target_no_exceptional hy)

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
