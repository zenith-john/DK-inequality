module

public import DKInequality.ThreefoldDerivedEuler
public import DKInequality.ThreefoldElementaryChern
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A modulo-three version of the Euler obstruction. Only the rank modulo
three of the image of a fiber is needed. No support classification enters
this calculation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldModular

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "k₃" => ZMod 3

/-- Coordinates of the structure sheaf, the exceptional curve sheaf
twisted by −1, and a point on the blown-up surface. -/
structure Surface where
  r : k₃
  a : k₃
  u : k₃

/-- The two projective bundle summands, in twists 0 and 1. -/
structure Class where
  s : Surface
  t : Surface

def rank (v : Class) : k₃ := v.s.r + v.t.r

/-- The entry c is the Euler characteristic of the structure sheaf. -/
def baseEuler (c : k₃) (x y : Surface) : k₃ :=
  c * x.r * y.r - x.a * y.r + x.a * y.a + x.r * y.u + x.u * y.r

/-- Upper triangular pairing with cross term from the dual elementary
transform. The coefficient of the point in its class is −m. -/
def euler (c m : k₃) (x y : Class) : k₃ :=
  baseEuler c x.s y.s + baseEuler c x.t y.t + 2 * baseEuler c x.s y.t +
    x.s.a * y.t.r - x.s.r * y.t.a - m * x.s.r * y.t.r

variable {c m : k₃} {q w v : Class}

theorem self_of_rank_zero (h : rank q = 0) :
    euler c m q q = m * q.t.r ^ 2 + (q.s.a + q.t.a) ^ 2 := by
  unfold rank at h
  unfold euler baseEuler
  rw [eq_neg_of_add_eq_zero_left h]
  ring

theorem isotropic (hm : m = 1) (hr : rank q = 0) (h : euler c m q q = 0) :
    q.s.r = 0 ∧ q.t.r = 0 ∧ q.s.a = -q.t.a := by
  rw [self_of_rank_zero hr, hm, one_mul] at h
  have aux (x y : k₃) (he : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
    fin_cases x <;> fin_cases y <;> first | contradiction | exact ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := aux _ _ h
  unfold rank at hr
  rw [h₁, add_zero] at hr
  exact ⟨hr, h₁, eq_neg_of_add_eq_zero_left h₂⟩

theorem symmetric (hm : m = 1) (hr : rank q = 0) (h : euler c m q q = 0) (x : Class) :
    euler c m x q + euler c m q x = rank x * (2 * (q.s.u + q.t.u)) := by
  obtain ⟨h₁,h₂,h₃⟩ := isotropic hm hr h
  unfold euler baseEuler rank
  rw [h₁, h₂, h₃]
  ring

/-- The three source classes cannot have this Euler matrix in the target
if the image of the fiber has rank divisible by three. -/
theorem obstruction (hm : m = 1) (hr : rank q = 0)
    (hqq : euler c m q q = 0) (hww : euler c m w w = 0)
    (hv : euler c m v q + euler c m q v = 2)
    (hw : euler c m w q + euler c m q w = 0) (hp : euler c m w q = -1) : False := by
  rw [symmetric hm hr hqq] at hv hw
  have hne : 2 * (q.s.u + q.t.u) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hv
    exact (by decide : (0 : k₃) ≠ 2) hv
  have hrw := (mul_eq_zero.mp hw).resolve_right hne
  obtain ⟨a,b,d⟩ := isotropic hm hr hqq
  obtain ⟨e,f,g⟩ := isotropic hm hrw hww
  have hz : euler c m w q = 0 := by
    unfold euler baseEuler
    rw [a,b,d,e,f,g]
    ring
  exact (by decide : (0 : k₃) ≠ -1) (hz.symm.trans hp)

local instance modularDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance modularExt (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

local instance modularLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

open ThreefoldDerived

variable (σ : LineSection threefoldSurfaceLine)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

include b in
/-- The geometric inputs here are intrinsic to the target. A positive
rank modulo three must supply at least three first-order deformations.
The image of the fiber has exactly two by full faithfulness. -/
theorem no_embedding (Y : SmoothProjectiveComplex 3) (hm : m = 1)
    (cl : CoherentDerived Y.scheme → Class)
    (he : ∀ U V, euler c m (cl U) (cl V) = (homEuler ℂ U V : k₃))
    (ht : ∀ U, rank (cl U) ≠ 0 → 3 ≤ Module.finrank ℂ (U ⟶ U⟦(1 : ℤ)⟧)) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) Y := by
  rintro ⟨G, _, _, _, ⟨hG⟩, _⟩
  have h (U V : CoherentDerived (threefoldSourceVariety σ).scheme) :
      euler c m (cl (G.obj U)) (cl (G.obj V)) = (homEuler ℂ U V : k₃) := by
    rw [he, homEuler_obj ℂ G hG]
  have hr : rank (cl (G.obj (fiber σ b))) = 0 := by
    by_contra hn
    have ht' := ht _ hn
    rw [← (shiftedHomEquiv ℂ G hG (fiber σ b) (fiber σ b) 1).finrank_eq] at ht'
    let _ := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    have h₂ : Module.finrank ℂ (fiber σ b ⟶ (fiber σ b)⟦(1 : ℤ)⟧) = 2 :=
      (CoherentDerived.singleExtLinearEquiv ℂ (fiberModule σ b) (fiberModule σ b) 1).finrank_eq.symm.trans
        (fiber_self_ranks σ b).one
    exact (by decide : ¬ 3 ≤ 2) (ht'.trans h₂.le)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := source_euler σ b
  apply obstruction (c := c) (v := cl (G.obj (structureObj σ)))
    (w := cl (G.obj (sectionObj σ))) hm hr
  · rw [h, h₁, Int.cast_zero]
  · rw [h, h₂, Int.cast_zero]
  · rw [h, h, h₃, h₄, Int.cast_one]
    decide
  · rw [h, h, h₅, h₆, Int.cast_neg, Int.cast_one, neg_add_cancel]
  · rw [h, h₅, Int.cast_neg, Int.cast_one]

/-- The coefficient in the pairing is measured on the actual elementary
transform. Both remaining conditions are statements about the target,
independent of any putative embedding. -/
theorem paperThreefold_of_target
    (t : ℕ) (ht : (t : k₃) = 1)
    (s₁ s₂ : Γ((threefoldExceptionalTwist b t).obj, ⊤))
    (hab : (threefoldExceptionalTwist b t).obj.nonvanishingLocus s₁ ⊔
      (threefoldExceptionalTwist b t).obj.nonvanishingLocus s₂ = ⊤) :
    let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero b _ s₁ s₂ hab
    let Y := threefoldTargetVariety σ b t s₁ s₂ hV hab
    let V := threefoldElementaryBundle b (threefoldExceptionalTwist b t) s₁ s₂ hab
    let μ := threefoldBlowupBundleEuler b (threefoldSurface_projective σ) (rankTwoKoszulClass V)
    ∀ (c : k₃) (cl : CoherentDerived Y.scheme → Class),
      (∀ U R, euler c (μ : k₃) (cl U) (cl R) = (homEuler ℂ U R : k₃)) →
      (∀ U, rank (cl U) ≠ 0 → 3 ≤ Module.finrank ℂ (U ⟶ U⟦(1 : ℤ)⟧)) →
      PaperThreefold := by
  intro hV Y V μ c cl he hd
  have hm : (μ : k₃) = 1 := by
    unfold μ V
    rw [threefoldElementaryBundle_koszulEuler, Int.cast_natCast, ht]
  obtain ⟨q, _, F, hF, _, _, hcan⟩ := threefold_primeDifference_for_sections σ b t s₁ s₂ hab
  exact ⟨threefoldSourceVariety σ, Y, threefoldResolutionVariety σ b t s₁ s₂ hab,
    threefoldFirstResolutionToSource b s₁ s₂ hab, q, ⟨F, hF, hcan⟩,
    no_embedding σ b Y hm cl he hd⟩

end DKInequality.ThreefoldModular
