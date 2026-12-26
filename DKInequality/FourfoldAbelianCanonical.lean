module

public import DKInequality.FourfoldStrictDiscrepancy

/-! The canonical formula on the projective roof of the abelian example. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (B : AbelianFourfoldModel)

theorem canonical_images : B.CanonicalImages :=
  ⟨B.incidence_canonical_images.1, B.incidence_canonical_images.2, B.blowup_canonical_image⟩

theorem canonical_comparison :
    ∃ q : B.W.scheme ⟶ B.Y.scheme,
      IsModification B.p ∧ IsModification q ∧ B.p ≫ B.X.toBase = B.W.toBase ∧
      q ≫ B.Y.toBase = B.W.toBase ∧ q ≫ B.π = B.μ ≫ B.bZ ∧
      LineBundleClass.pullback q (LineBundleClass.mk B.Y.canonicalLineBundle) =
        LineBundleClass.pullback B.p (LineBundleClass.mk B.X.canonicalLineBundle) *
          (LineBundleClass.mk B.F_effective.toInvertibleSheaf)⁻¹ := by
  have : IsProper fourfoldAbelianBase.toOver.hom := by
    have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
    exact Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨q, hp, hq, hc, _, he⟩ := B.component.canonical_comparison B.general B.z B.mem
  have h := B.canonical_images
  have hz := h.image.picard (TauCeti.isEffectiveCartier_pow B.E_effective 2)
  rw [LineBundleClass.mk_toInvertibleSheaf_pow B.E_effective] at hz
  refine ⟨q, hp, hq, B.p_over, ?_, hc, he _ _ _ _ (h.row.picard B.E_effective) hz
    (h.blowup.picard B.D_effective)⟩
  change q ≫ B.π ≫ B.Z.toBase = B.μ ≫ B.U.toBase
  change q ≫ B.π = B.μ ≫ B.bZ at hc
  rw [← Category.assoc, hc, Category.assoc, B.bZ_over]

theorem prime_difference [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme] :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF :=
  B.prime_difference_of_image_center_connected B.canonical_images

theorem products_of_connected_center
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme]
    (hx : ∀ m, HasComplexExceptional (projectiveProductVariety B.X m (projectiveProductGeometry B.X m)))
    (hy : ∀ m, ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) :
    PaperFourfoldProducts := by
  obtain ⟨q, F, hF, _, _, hc⟩ := B.prime_difference
  exact paperFourfoldProducts_of_exceptional_products B.X B.Y B.W B.p q ⟨F, hF, hc⟩ hx hy

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
