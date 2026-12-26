module

public import DKInequality.FourfoldModel
public import DKInequality.FourfoldStrictConnected
public import DKInequality.FourfoldUniversalJacobian
public import DKInequality.FourfoldJacobianSheaf
public import DKInequality.ProductCanonicalFormula

/-! The exact local differential calculations needed on the abelian fourfold roof. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The canonical pullback has exactly the given ideal as image, in top forms. -/
def HasCanonicalImage {n : ℕ} (T S : SmoothProjectiveComplex n)
    (p : T.scheme ⟶ S.scheme) (hp : p ≫ S.toBase = T.toBase)
    (I : T.scheme.IdealSheafData) : Prop :=
  letI : p.IsOver (Spec (.of ℂ)) := ⟨hp⟩
  imageSubobject (canonicalPullbackMap ℂ p n) =
    imageSubobject (idealAction I (forms ℂ T.scheme n))

theorem HasCanonicalImage.picard {n : ℕ} {T S : SmoothProjectiveComplex n}
    {p : T.scheme ⟶ S.scheme} {hp : p ≫ S.toBase = T.toBase}
    {I : T.scheme.IdealSheafData} (h : HasCanonicalImage T S p hp I)
    (hi : I.IsEffectiveCartier) :
    LineBundleClass.pullback p (LineBundleClass.mk S.canonicalLineBundle) =
      LineBundleClass.mk hi.toInvertibleSheaf * LineBundleClass.mk T.canonicalLineBundle := by
  have : p.IsOver (Spec (.of ℂ)) := ⟨hp⟩
  rw [LineBundleClass.pullback_mk]
  exact CanonicalPicard.class_eq_of_image _ _
    (by rw [InvertibleSheaf.pullback_obj_obj, S.canonicalLineBundle_obj]; rfl)
    T.canonicalLineBundle_obj hi (canonicalPullbackMap ℂ p n) h

namespace AbelianFourfoldModel

variable (B : AbelianFourfoldModel)

/-- These are the three Jacobian ideals in the paper. In particular the
ideal on the image side of the simultaneous incidence is squared. -/
structure CanonicalImages : Prop where
  row : HasCanonicalImage B.U B.X B.bX B.bX_over B.E
  image : HasCanonicalImage B.U B.Z B.bZ B.bZ_over (B.E ^ 2)
  blowup : HasCanonicalImage B.Y B.Z B.π rfl B.D

theorem prime_difference_of_images (h : B.CanonicalImages) [IsIntegral B.F.subscheme] :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF := by
  have : IsProper fourfoldAbelianBase.toOver.hom := by
    have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
    exact Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨q, hq, ho, hc, ht⟩ := B.exists_target_map
  have hp := B.p_modification
  have hz := h.image.picard (TauCeti.isEffectiveCartier_pow B.E_effective 2)
  rw [LineBundleClass.mk_toInvertibleSheaf_pow B.E_effective] at hz
  have hc' := flag_canonical_class B.bX B.bZ B.π B.μ q hc
    _ _ _ _ B.E_effective B.D_effective B.F_effective
    (B.component.vertex_pullback_effective B.general B.z B.mem B.E_effective)
    ht (h.row.picard B.E_effective) hz (h.blowup.picard B.D_effective)
  have he : LineBundleClass.pullback q (LineBundleClass.mk B.Y.canonicalLineBundle) =
      LineBundleClass.pullback B.p (LineBundleClass.mk B.X.canonicalLineBundle) *
        (LineBundleClass.mk B.F_effective.toInvertibleSheaf)⁻¹ ^ 1 := by
    rw [pow_one]
    exact hc'
  obtain ⟨F, hF, hi, hcan⟩ := canonicalDifferenceAlong_of_picard B.X B.Y B.W B.p q
    B.p_over ho B.F_effective Nat.one_ne_zero he
  exact ⟨q, F, hF, hc, hi, hcan⟩

theorem products_of_images (h : B.CanonicalImages) [IsIntegral B.F.subscheme]
    (hx : ∀ m, HasComplexExceptional (projectiveProductVariety B.X m (projectiveProductGeometry B.X m)))
    (hy : ∀ m, ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) :
    PaperFourfoldProducts := by
  obtain ⟨q, F, hF, _, _, hc⟩ := B.prime_difference_of_images h
  exact paperFourfoldProducts_of_exceptional_products B.X B.Y B.W B.p q ⟨F, hF, hc⟩ hx hy

theorem prime_difference_of_connected_center (h : B.CanonicalImages)
    [ConnectedSpace B.J.subscheme] :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF := by
  have : IsIntegral B.F.subscheme :=
    B.general.component_exceptional_integral fourfoldAbelianBase.toOver.hom B.V
  exact B.prime_difference_of_images h

theorem prime_difference_of_image_center_connected (h : B.CanonicalImages)
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme] :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF := by
  have : IsIntegral B.F.subscheme :=
    B.component.roof_exceptional_integral_of_center_connected B.general B.z B.mem
  exact B.prime_difference_of_images h

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
