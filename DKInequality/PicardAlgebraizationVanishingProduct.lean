module

public import DKInequality.ThreefoldNegativePowersRestriction
public import DKInequality.ThreefoldNegativePowersVariation
public import DKInequality.ThreefoldProjectiveFiniteness
import all DKInequality.ThreefoldNegativePowers
import all DKInequality.ThreefoldNegativePowersShift
import all DKInequality.NegativeProductAffine
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Positive twists on E³. We first use the degree of the hyperplane on E,
then apply the acyclic exterior product comparison twice. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ThreefoldNegativePowers

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

theorem vanish_iso {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (j : ℕ)
    (h : Subsingleton (Cohomology N j)) : Subsingleton (Cohomology M j) :=
  @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor _ j).mapIso e).addCommGroupIsoToAddEquiv.injective h

theorem vanish_class {X : Scheme.{0}} {M N : InvertibleSheaf X}
    (h : LineBundleClass.mk M = LineBundleClass.mk N) (j : ℕ)
    (hz : Subsingleton (Cohomology N.obj j)) : Subsingleton (Cohomology M.obj j) :=
  vanish_iso (LineBundleClass.mk_eq_mk_iff.mp h).some j hz

attribute [local instance high] Scheme.functionFieldBaseAlgebra

private theorem curve_vanish {Y : Scheme.{0}} [Y.Over (Spec (.of ℂ))]
    [IsProper (Y ↘ Spec (.of ℂ))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of ℂ))]
    [IsIntegral Y] (H : InvertibleSheaf Y) (hH : HasAffineNonvanishingCover H) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 0 < j →
      Subsingleton (Cohomology (H.tensorPow n).obj j) := by
  let y := Y ↘ Spec (.of ℂ)
  have := SmoothOfRelativeDimension.smooth 1 y
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have := Scheme.IsCurveOver.of_smooth ℂ Y
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian ℂ Y
  have : Y.IsSeparated := Scheme.IsSeparated.of_isSeparated y
  have := isDiscreteValuationRing_stalk_of_smooth (X := Y) ℂ
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := ℂ) (X := Y)
  have hF := Scheme.IsCurveOver.isFunctionField (k := ℂ) (X := Y)
  have hk : IsIntegrallyClosedIn ℂ Y.functionField := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_cohomology_of_smooth ℂ (InvertibleSheaf.trivial Y).obj 0
  have := finiteDimensional_cohomology_of_smooth ℂ (InvertibleSheaf.trivial Y).obj 1
  obtain ⟨s, hs, _⟩ := hH (genericPoint Y)
  have hne : s ≠ 0 := by
    intro hz
    rw [hz, nonvanishingLocus_zero] at hs
    exact hs
  have hd : 0 < H.eulerDegree ℂ := by
    refine lt_of_le_of_ne (H.eulerDegree_nonneg_of_ne_zero ℂ s hne) ?_
    intro hh
    have ht := (H.eulerDegree_eq_zero_iff_of_ne_zero ℂ s hne).mp hh.symm
    have he : LineBundleClass.mk H = LineBundleClass.mk H.dual := by
      rw [← LineBundleClass.inv_mk, ht, inv_one]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
    have : Subsingleton ((sectionsFunctor ⊤).obj H.dual.obj) :=
      InfinitesimalTwist.negative_no_sections (n := 1) y (by decide) hH
    have : Subsingleton Γ(H.obj, ⊤) :=
      (ConcreteCategory.bijective_of_isIso ((sectionsFunctor ⊤).map e.hom)).1.subsingleton
    exact hne (Subsingleton.elim s 0)
  have hdp (n : ℕ) : (n : ℤ) ≤ (H.tensorPow n).eulerDegree ℂ := by
    rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorPow]
    induction n with
    | zero => simp [LineBundleClass.eulerDegree_one]
    | succ n ih =>
      rw [pow_succ, LineBundleClass.eulerDegree_mul ℂ hdim, LineBundleClass.eulerDegree_mk]
      omega
  let g := Module.finrank ℂ (Cohomology (InvertibleSheaf.trivial Y).obj 1)
  refine ⟨2 * g, fun n hn j hj ↦ ?_⟩
  by_cases h : j = 1
  · subst j
    apply InvertibleSheaf.subsingleton_cohomology_one_of_two_mul_genus_sub_two_lt_eulerDegree
      hdim hF hk
    change 2 * (g : ℤ) - 2 < _
    exact lt_of_lt_of_le (by omega) (hdp n)
  exact subsingleton_cohomology_of_two_le_of_smooth ℂ _ _ (by omega)

local notation "E" => baseEllipticCurve
local notation "H" => baseEllipticHyperplane

private theorem product_vanish (B : AbelianVariety ℂ) (L : InvertibleSheaf B.toScheme)
    (n j : ℕ) (hE : Subsingleton (Cohomology ((H).tensorPow n).obj 1))
    (hB : Subsingleton (Cohomology (L.tensorPow n).obj j)) :
    Subsingleton (Cohomology ((prodHyperplane B E L (H)).tensorPow n).obj j) := by
  let _ : (E).toScheme.Over (Spec (.of ℂ)) := ⟨(E).toOver.hom⟩
  have : SmoothOfRelativeDimension 1 ((E).toScheme ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (E).toOver.hom baseEllipticCurve_dim
  have : IsProper ((E).toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (E).toOver.hom)
  have : B.toScheme.IsSeparated :=
    ⟨by rw [← terminal.comp_from B.toOver.hom]; infer_instance⟩
  have : CompactSpace B.toScheme := compactSpace_of_universallyClosed B.toOver.hom
  let M := L.tensorPow n
  let N := (H).tensorPow n
  have hz := NegativeProduct.vanish_external_acyclic (product_square B)
    ((InvertibleSheaf.toFiniteLocallyFree B.toScheme).obj M) N.obj hE j hB
  refine vanish_class (N := prodHyperplane B E M N) ?_ j
    (vanish_iso (NegativeProduct.externalIso _ _ M N) j hz)
  unfold prodHyperplane M N
  simp only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow, mul_pow]

/-- All positive cohomological degrees vanish uniformly for large powers of H on E³. -/
theorem ambient_positive : ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 0 < j →
    Subsingleton (Cohomology (threefoldHyperplane.tensorPow n).obj j) := by
  let _ : (E).toScheme.Over (Spec (.of ℂ)) := ⟨(E).toOver.hom⟩
  have : SmoothOfRelativeDimension 1 ((E).toScheme ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (E).toOver.hom baseEllipticCurve_dim
  have : IsProper ((E).toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (E).toOver.hom)
  obtain ⟨N, hN⟩ := curve_vanish (H) baseEllipticHyperplane_hasAffineNonvanishingCover
  refine ⟨N, fun n hn j hj ↦ ?_⟩
  have he := hN n hn 1 one_pos
  have hb := product_vanish E (H) n j he (hN n hn j hj)
  exact product_vanish ((E).prod E) (prodHyperplane E E (H) (H)) n j he hb

end DKInequality.PicardAlgebraization
