module

public import DKInequality.ThreefoldNegativePowers
import all DKInequality.AbelianPolarizations

/-! Cohomology in degree two for individually negative twists on the three factors. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

local notation "E" => baseEllipticCurve
local notation "B" => baseEllipticCurve.prod baseEllipticCurve
local notation "A" => threefoldAbelianBase.toScheme
local notation "H" => baseEllipticHyperplane

abbrev first : A ⟶ (E).toScheme := prodSectionFst (B) E ≫ prodSectionFst E E
abbrev second : A ⟶ (E).toScheme := prodSectionFst (B) E ≫ prodSectionSnd E E
abbrev third : A ⟶ (E).toScheme := prodSectionSnd (B) E

def factor (p : A ⟶ (E).toScheme) := LineBundleClass.pullback p (LineBundleClass.mk (H))

def negative (a b c : ℕ) : LineBundleClass (A) :=
  (factor first ^ a * factor second ^ b * factor third ^ c)⁻¹

theorem polarization :
    LineBundleClass.mk threefoldHyperplane = factor first * factor second * factor third := by
  unfold threefoldHyperplane prodHyperplane factor first second third prodSectionFst prodSectionSnd
  simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_comp]

theorem uniform (n : ℕ) :
    negative n n n = (LineBundleClass.mk threefoldHyperplane ^ n)⁻¹ := by
  rw [polarization, mul_pow, mul_pow, negative]

private theorem shift (Y : AbelianVariety ℂ) (L : InvertibleSheaf Y.toScheme)
    (c : ℕ) (hc : 0 < c) (j : ℕ) (hL : Subsingleton (Cohomology L.obj j)) :
    Subsingleton (Cohomology (prodHyperplane Y E L ((H).tensorPow c).dual).obj (j+1)) := by
  let _ : (E).toScheme.Over (Spec (.of ℂ)) := ⟨(E).toOver.hom⟩
  have : SmoothOfRelativeDimension 1 ((E).toScheme ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (E).toOver.hom baseEllipticCurve_dim
  have : IsProper ((E).toScheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (E).toOver.hom)
  have : Y.toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from Y.toOver.hom]; infer_instance⟩
  have : CompactSpace Y.toScheme := compactSpace_of_universallyClosed Y.toOver.hom
  have h : IsPullback (prodSectionSnd Y E) (prodSectionFst Y E)
      (E).toOver.hom Y.toOver.hom := by
    let e := eqToIso (AbelianVariety.prod_toScheme Y E)
    apply IsPullback.flip
    exact IsPullback.of_iso_pullback ⟨by
      simp only [prodSectionFst, prodSectionSnd, Category.assoc, pullback.condition]⟩ e rfl rfl
  exact NegativeProduct.vanishing_succ h _ _ j hL (elliptic_no_sections c hc)

/-- Whenever each degree is negative, the degree-two cohomology vanishes. -/
theorem negative_two (L : InvertibleSheaf (A))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hL : LineBundleClass.mk L = negative a b c) :
    Subsingleton (Cohomology L.obj 2) := by
  let T := prodHyperplane E E ((H).tensorPow a).dual ((H).tensorPow b).dual
  let N := prodHyperplane (B) E T ((H).tensorPow c).dual
  have hN : LineBundleClass.mk N = negative a b c := by
    unfold N T prodHyperplane negative factor first second third prodSectionFst prodSectionSnd
    simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, mul_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hL.trans hN.symm)
  have := elliptic_no_sections a ha
  have hT : Subsingleton (Cohomology T.obj 1) :=
    shift E _ b hb 0 (cohomologyZeroEquiv _).injective.subsingleton
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor _ 2).mapIso e).addCommGroupIsoToAddEquiv.injective (shift (B) T c hc 1 hT)

end DKInequality.ThreefoldNegativePowers
