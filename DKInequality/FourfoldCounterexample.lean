module

public import DKInequality.EllipticSupport
public import DKInequality.TwistTrace
public import DKInequality.ExceptionalProductZero

/-! The exceptional-object obstruction for the fourfold and all its projective products. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory MonoidalCategory
open TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance counterexampleDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance counterexampleLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    Linear ℂ X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

/-- An exceptional object cannot detect a nonconstant map to the elliptic factor.
A finite multisection would split a nonsplit self-extension by trace. -/
theorem exceptional_elliptic_image_finite {d : ℕ} (X : SmoothProjectiveComplex d)
    (g : X.scheme ⟶ baseEllipticCurve.toScheme) (hg : g ≫ baseEllipticCurve.toOver.hom = X.toBase)
    (Q : CoherentDerived X.scheme) (hQ : IsExceptional ℂ Q) (n : ℤ) :
    (g '' {x | Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x)}).Finite := by
  by_contra hinf
  obtain ⟨V, a, b, w, hs, hn⟩ := exists_elliptic_nonsplit_extension
  obtain ⟨N, hfp, hm, ha⟩ := infinite_image_retraction X ellipticFactor g hg Q hQ n hinf hs
  have : IsSplitMono a := TwistTrace.splitMono_of_tensor ellipticFactor a N hm ha
  let z := ShortComplex.Splitting.ofExactOfRetraction (ShortComplex.mk a b w)
    hs.exact (retraction a) (IsSplitMono.id _) hs.epi_g
  exact hn z.isSplitEpi_g

namespace ProjectiveFourfold.AbelianFourfoldModel

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "Xm" => projectiveProductVariety B.X m (projectiveProductGeometry B.X m)

theorem target_product_no_exceptional : ¬ HasComplexExceptional (Ym) := by
  rintro ⟨Q,hQ⟩
  refine B.product_not_exceptional_of_finite_support m Q (B.finiteFiberSupport_of_elliptic m Q ?_) hQ
  intro j n
  exact exceptional_elliptic_image_finite (Ym) (B.productTargetToBase m ≫ abelianProductFactor j)
    (by rw [Category.assoc, abelianProductFactor_over, B.productTarget_over]) Q hQ n

theorem target_product_no_embedding : ¬ HasComplexDerivedEmbedding (Xm) (Ym) :=
  B.product_no_embedding m (B.target_product_no_exceptional m)

theorem target_no_exceptional : ¬ HasComplexExceptional B.Y :=
  fun h ↦ B.target_product_no_exceptional 0 (hasComplexExceptional_product_zero B.Y h)

/-- The actual pair of fourfolds, with the fixed roof, source map and exceptional ideal. -/
theorem fourfold_counterexample :
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF ∧
      HasComplexExceptional B.X ∧ ¬ HasComplexExceptional B.Y ∧
      ¬ HasComplexDerivedEmbedding B.X B.Y := by
  obtain ⟨q, F, hF, hc, he, hd⟩ := B.prime_discrepancy
  exact ⟨q, F, hF, hc, he, hd, B.source_exceptional, B.target_no_exceptional,
    B.no_embedding_of_target_no_exceptional B.target_no_exceptional⟩

end ProjectiveFourfold.AbelianFourfoldModel

theorem paperFourfoldProducts : PaperFourfoldProducts := by
  obtain ⟨B⟩ := ProjectiveFourfold.AbelianFourfoldModel.exists_model
  exact B.products_of_target_vanishing B.target_product_no_exceptional

theorem paperHigherDimensional : PaperHigherDimensional :=
  paperHigherDimensional_of_product_family paperFourfoldProducts

end DKInequality
