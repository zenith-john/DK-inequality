module

public import DKInequality.PicardAlgebraizationBound
public import DKInequality.PicardAlgebraizationLayer
public import DKInequality.PicardAlgebraizationCodimension

/-! The dimension of the obstruction to lifting sections is bounded
independently of both the twist and the infinitesimal order. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option quotPrecheck false

variable (σ : LineSection threefoldSurfaceLine)
local notation "D" => threefoldSurface σ
local notation "I" => (threefoldSurfaceInclusion σ).ker
local notation "H" => LineBundleClass.mk (surfaceHyperplane σ)

abbrev thick (n : ℕ) := ((I)^n).subscheme

abbrev thickOver (n : ℕ) : (thick σ n).Over (Spec (.of ℂ)) :=
  ⟨((I)^n).subschemeι ≫ threefoldAbelianBase.toOver.hom⟩

attribute [local instance] thickOver
local instance : (D).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩

theorem over_thick (n : ℕ) (hn : 0 < n) :
    (threefoldIntoThickening σ n hn).IsOver (Spec (.of ℂ)) := by
  constructor
  exact threefoldIntoThickening_comp_assoc σ n hn _

local instance thick_separated (n : ℕ) : (thick σ n).IsSeparated :=
  ⟨by rw [← terminal.comp_from (((I)^n).subschemeι ≫ threefoldAbelianBase.toOver.hom)]; infer_instance⟩

local instance thick_compact (n : ℕ) : CompactSpace (thick σ n) :=
  QuasiCompact.compactSpace_of_compactSpace (((I)^n).subschemeι ≫ threefoldAbelianBase.toOver.hom)

def nextThick (n : ℕ) : thick σ n ⟶ thick σ (n+1) :=
  IsClosedImmersion.lift ((I)^(n+1)).subschemeι ((I)^n).subschemeι (by
    rw [Scheme.IdealSheafData.ker_subschemeι ((I)^(n+1)),Scheme.IdealSheafData.ker_subschemeι ((I)^n)]
    intro U
    simp only [Scheme.IdealSheafData.ideal_pow,Pi.pow_apply]
    exact Ideal.pow_le_pow_right (by omega))

@[reassoc (attr := simp)]
theorem next_comp (n : ℕ) : nextThick σ n ≫ ((I)^(n+1)).subschemeι = ((I)^n).subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

instance (n : ℕ) : IsClosedImmersion (nextThick σ n) := by
  have : IsClosedImmersion (nextThick σ n ≫ ((I)^(n+1)).subschemeι) := by rw [next_comp]; infer_instance
  exact IsClosedImmersion.of_comp (nextThick σ n) ((I)^(n+1)).subschemeι

local instance next_over (n : ℕ) : (nextThick σ n).IsOver (Spec (.of ℂ)) :=
  ⟨next_comp_assoc σ n _⟩

theorem into_next (n : ℕ) (hn : 0 < n) :
    threefoldIntoThickening σ n hn ≫ nextThick σ n = threefoldIntoThickening σ (n+1) (by omega) := by
  rw [← cancel_mono (((I)^(n+1)).subschemeι),Category.assoc,next_comp,
    threefoldIntoThickening_comp,threefoldIntoThickening_comp]

variable (hσ : σ ≠ 0)

include hσ in
theorem sum_bound (B : InvertibleSheaf (D)) (m : ℤ) (M : ℕ → InvertibleSheaf (D))
    (hM : ∀ i : ℕ, LineBundleClass.mk (M i) = LineBundleClass.mk B * (H) ^ (m-3*(i:ℤ)))
    (n : ℕ) (hn : 0 < n) (Q : InvertibleSheaf (thick σ n))
    (hQ : LineBundleClass.pullback (threefoldIntoThickening σ n hn) (LineBundleClass.mk Q) =
      LineBundleClass.mk B * (H) ^ m) :
    Bounded (Q.obj ⊗ (threefoldIntoThickening σ n hn).ker.sheaf)
      (∑ i ∈ Finset.range n, Module.finrank ℂ (Cohomology (M i).obj 1)) := by
  revert hQ
  induction n,hn using Nat.le_induction with
  | base =>
    intro _
    have : IsIso (threefoldIntoThickening σ 1 Nat.one_pos) :=
      IsClosedImmersion.isIso_of_ker_eq (threefoldSurfaceInclusion σ) ((I)^1).subschemeι _
        (threefoldIntoThickening_comp _ _ _) (by rw [Scheme.IdealSheafData.ker_subschemeι ((I)^1),pow_one])
    have h := bounded_base (threefoldIntoThickening σ 1 Nat.one_pos) Q
    exact ⟨h.1,h.2.trans (Nat.zero_le _)⟩
  | succ n hn ih =>
    intro hQ
    rw [Finset.sum_range_succ,add_comm (∑ i ∈ Finset.range n, Module.finrank ℂ (Cohomology (M i).obj 1))]
    refine bounded_filtration (nextThick σ n) (threefoldIntoThickening σ n hn) _
      (into_next σ n hn) Q _ _ ?_ (ih _ ?_)
    · obtain ⟨P,hP,⟨e⟩⟩ := layer_iso σ hσ n hn (nextThick σ n) (next_comp σ n)
      let q := threefoldIntoThickening σ (n+1) (Nat.succ_pos n)
      have : q.IsOver (Spec (.of ℂ)) := over_thick σ _ _
      refine bounded_layer q Q P _ e _ ?_
      have he : LineBundleClass.mk (((InvertibleSheaf.pullback q).obj Q).tensorProduct P) =
          LineBundleClass.mk (M n) := by
        rw [LineBundleClass.mk_tensorProduct,← LineBundleClass.pullback_mk,hP,hM,
          show LineBundleClass.pullback q (LineBundleClass.mk Q) = _ from hQ,
          zpow_sub,← mul_assoc,show (3 : ℤ)*n = ((3*n : ℕ) : ℤ) by omega,zpow_natCast]
      obtain ⟨u⟩ := LineBundleClass.mk_eq_mk_iff.mp he
      exact Bounded.of_iso u ⟨finite_hone σ (M n),le_rfl⟩
    · rw [← LineBundleClass.pullback_mk,LineBundleClass.pullback_comp,into_next]
      exact hQ

include hσ in
theorem uniform_codimension (B : InvertibleSheaf (D)) :
    ∃ C : ℕ, ∀ (m n : ℕ) (hn : 0 < n) (L : InvertibleSheaf (thick σ n)),
      LineBundleClass.pullback (threefoldIntoThickening σ n hn) (LineBundleClass.mk L) =
        LineBundleClass.mk B →
      LiftableCodimension (threefoldIntoThickening σ n hn) (threefoldThickeningTwist σ n m L) C := by
  obtain ⟨C,hC⟩ := uniform_layer_bound σ hσ B
  refine ⟨C,fun m n hn L hL ↦ ?_⟩
  let Q := threefoldThickeningTwist σ n m L
  let q := threefoldIntoThickening σ n hn
  have : q.IsOver (Spec (.of ℂ)) := over_thick σ _ _
  choose M hM using fun k : ℕ ↦ LineBundleClass.mk_surjective
    (LineBundleClass.mk B * (H) ^ ((m:ℤ)-3*(k:ℤ)))
  have hQ : LineBundleClass.pullback q (LineBundleClass.mk Q) = LineBundleClass.mk B * (H) ^ (m:ℤ) := by
    unfold q Q threefoldThickeningTwist surfaceHyperplane
    rw [LineBundleClass.mk_tensorProduct,LineBundleClass.pullback_mul,hL,
      ← LineBundleClass.pullback_mk,LineBundleClass.pullback_comp,threefoldIntoThickening_comp,
      LineBundleClass.mk_tensorPow,LineBundleClass.pullback_pow,LineBundleClass.pullback_mk,zpow_natCast]
  have h := sum_bound σ hσ B m M hM n hn Q hQ
  have := h.1
  exact LiftableCodimension.of_hone q Q C (h.2.trans (hC m (Finset.range n) M fun i _ ↦ hM i))

end DKInequality.PicardAlgebraization
