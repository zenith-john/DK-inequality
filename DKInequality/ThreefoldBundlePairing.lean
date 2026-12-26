module

public import DKInequality.BundleExpression
public import DKInequality.ThreefoldPointRank
public import DKInequality.ThreefoldPointAvoidance
public import DKInequality.ThreefoldDeformation
import Mathlib.Tactic.Ring

/-! Reduction of the threefold obstruction to a numerical computation
on vector bundles. Points compute the rank even for the virtual bundle
expressions obtained by resolving the cohomology sheaves. -/

open AlgebraicGeometry CategoryTheory DerivedCategory MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldModular

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "k₃" => ZMod 3

def combine (a b : k₃) (x y : Class) : Class :=
  ⟨⟨a*x.s.r + b*y.s.r, a*x.s.a + b*y.s.a, a*x.s.u + b*y.s.u⟩,
   ⟨a*x.t.r + b*y.t.r, a*x.t.a + b*y.t.a, a*x.t.u + b*y.t.u⟩⟩

def origin : Class := ⟨⟨0,0,0⟩,⟨0,0,0⟩⟩

section Extension
variable {ι : Type 1} (f : ι → Class)

def extend : BundleExpression ι → Class
  | .zero => origin
  | .ofBundle E => f E
  | .add u v => combine 1 1 (extend u) (extend v)
  | .scale a u => combine (a : k₃) 0 (extend u) origin

theorem extend_eval (g : Class → k₃) (g₀ : g origin = 0)
    (hg : ∀ a b x y, g (combine a b x y) = a * g x + b * g y)
    (w : BundleExpression ι) (p : ι → ℤ)
    (hp : ∀ E, g (f E) = (p E : k₃)) :
    g (extend f w) = (w.eval p : k₃) := by
  induction w with
  | zero => simpa [extend, BundleExpression.eval] using g₀
  | ofBundle E => exact hp E
  | add u v hu hv => simp [extend, BundleExpression.eval, hg, hu, hv]
  | scale a u hu => simp [extend, BundleExpression.eval, hg, hu]

theorem extend_left (c m : k₃) (y : Class) (w : BundleExpression ι)
    (p : ι → ℤ)
    (hp : ∀ E, euler c m (f E) y = (p E : k₃)) :
    euler c m (extend f w) y = (w.eval p : k₃) :=
  extend_eval f (fun x ↦ euler c m x y) (by simp [origin,euler,baseEuler])
    (by intros; dsimp [combine,euler,baseEuler]; ring) w p hp

theorem extend_right (c m : k₃) (x : Class) (w : BundleExpression ι)
    (p : ι → ℤ)
    (hp : ∀ E, euler c m x (f E) = (p E : k₃)) :
    euler c m x (extend f w) = (w.eval p : k₃) :=
  extend_eval f (euler c m x) (by simp [origin,euler,baseEuler])
    (by intros; dsimp [combine,euler,baseEuler]; ring) w p hp

end Extension

local instance pairingDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance pairingLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable (Y : SmoothProjectiveComplex 3)
local notation "S" => singleFunctor Y.scheme.Modules 0

/-- A pairing calculation on vector bundles suffices, including for
complexes which need not themselves be shifts of sheaves. -/
theorem coordinates_of_expressions {ι : Type 1} (b : ι → FiniteLocallyFreeSheaf Y.scheme)
    (h : ∀ Q : CoherentDerived Y.scheme, BundleExpression.represents Y b Q.obj)
    (c m : k₃) (f : ι → Class)
    (he : ∀ E F, euler c m (f E) (f F) = (sheafEuler Y (b E).obj (b F).obj : k₃))
    (hr : ∀ E, rank (f E) = ((b E).rank (genericPoint Y.scheme) : k₃)) :
    ∃ cl : CoherentDerived Y.scheme → Class,
      (∀ Q R, euler c m (cl Q) (cl R) = (homEuler ℂ Q R : k₃)) ∧
      (∀ Q, rank (cl Q) ≠ 0 →
        ∃ n, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk (genericPoint Y.scheme))) := by
  unfold BundleExpression.represents at h
  choose w hw using h
  refine ⟨fun Q ↦ extend f (w Q), ?_, ?_⟩
  · intro Q R
    rw [← homEuler_obj ℂ (coherentDerivedInclusion Y.scheme)
      (boundedCoherentProperty Y.scheme).fullyFaithfulι Q R]
    change _ = (homEuler ℂ Q.obj R.obj : k₃)
    rw [(hw Q R).2.2.1]
    apply extend_left
    intro E
    have : (b E).obj.IsFinitePresentation := (b E).property.2
    have hh := (hw R (CoherentDerived.single (b E).obj)).2.2.2
    change homEuler ℂ ((S).obj (b E).obj) R.obj =
      BundleExpression.eval (fun F ↦ sheafEuler Y (b E).obj (b F).obj) (w R) at hh
    rw [hh]
    exact extend_right f c m (f E) _ _ (he E)
  · intro Q hn
    by_contra hq
    obtain ⟨i,hi,hz⟩ := exists_point_homEuler_zero Y Q (fun n ↦
      not_nontrivial_iff_subsingleton.mp fun h ↦ hq ⟨n,h⟩)
    have : Y.scheme.IsProjectiveOver ℂ := Y.projective
    have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
    have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
    have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
    let M := (Scheme.Modules.pushforward i).obj (𝟙_ (Spec (.of ℂ)).Modules)
    have hh := (hw Q (CoherentDerived.closedObj i)).2.2.1
    change homEuler ℂ Q.obj ((S).obj M) =
      BundleExpression.eval (fun E ↦ sheafEuler Y (b E).obj M) (w Q) at hh
    apply hn
    calc
      _ = (BundleExpression.eval (fun E ↦ sheafEuler Y (b E).obj M) (w Q) : k₃) := by
        apply extend_eval f rank (by simp [origin,rank])
          (by intros; dsimp [combine,rank]; ring)
        intro E
        unfold M
        rw [sheafEuler_bundle_point Y (b E) i hi, Int.cast_natCast, hr]
      _ = 0 := by rw [← hh, show homEuler ℂ Q.obj ((S).obj M) = 0 from hz, Int.cast_zero]

theorem derived_coordinates (c m : k₃) (f : FiniteLocallyFreeSheaf Y.scheme → Class)
    (he : ∀ E F, euler c m (f E) (f F) = (sheafEuler Y E.obj F.obj : k₃))
    (hr : ∀ E, rank (f E) = (E.rank (genericPoint Y.scheme) : k₃)) :
    ∃ cl : CoherentDerived Y.scheme → Class,
      (∀ Q R, euler c m (cl Q) (cl R) = (homEuler ℂ Q R : k₃)) ∧
      (∀ Q, rank (cl Q) ≠ 0 →
        ∃ n, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk (genericPoint Y.scheme))) :=
  coordinates_of_expressions Y id (BundleExpression.represents_coherent Y (by decide)) c m f he hr


variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
  (t : ℕ) (ht : (t : k₃) = 1)
  (a b : Γ((threefoldExceptionalTwist o t).obj, ⊤))
  (hab : (threefoldExceptionalTwist o t).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o t).obj.nonvanishingLocus b = ⊤)

local notation "V₀" => threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
local notation "T" => threefoldTargetVariety σ o t a b (V₀) hab
include hσ ht

theorem no_embedding_of_bundle_pairing
    (c : k₃) (f : FiniteLocallyFreeSheaf (T).scheme → Class)
    (he : ∀ E F, euler c (t : k₃) (f E) (f F) = (sheafEuler (T) E.obj F.obj : k₃))
    (hr : ∀ E, rank (f E) = (E.rank (genericPoint (T).scheme) : k₃)) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (T) := by
  obtain ⟨cl,hp,hr'⟩ := derived_coordinates (T) c (t : k₃) f he hr
  rw [ht] at hp
  exact InfinitesimalTwist.no_embedding_of_pairing σ hσ o t a b (V₀) hab c cl hp hr'

theorem paperThreefold_of_bundle_pairing
    (c : k₃) (f : FiniteLocallyFreeSheaf (T).scheme → Class)
    (he : ∀ E F, euler c (t : k₃) (f E) (f F) = (sheafEuler (T) E.obj F.obj : k₃))
    (hr : ∀ E, rank (f E) = (E.rank (genericPoint (T).scheme) : k₃)) :
    PaperThreefold := by
  obtain ⟨q, _, F, hF, _, _, hcan⟩ := threefold_primeDifference_for_sections σ o t a b hab
  exact ⟨threefoldSourceVariety σ, (T), threefoldResolutionVariety σ o t a b hab,
    threefoldFirstResolutionToSource o a b hab, q, ⟨F, hF, hcan⟩,
    no_embedding_of_bundle_pairing σ hσ o t ht a b hab c f he hr⟩

end DKInequality.ThreefoldModular
