module

public import DKInequality.ThreefoldTargetGeneration
public import DKInequality.ThreefoldEulerBlocks
import Mathlib.Tactic.Ring

/-! From the numerical Euler form on the blown-up surface to the derived
obstruction on the actual elementary-transform threefold. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open DKInequality.ProjectiveGeneration AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldModular

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

local notation "k₃" => ZMod 3

def embedBlock {B : Scheme.{0}} (f : FiniteLocallyFreeSheaf B → Surface) :
    Index B → Class
  | .inl E => ⟨f E,origin.t⟩
  | .inr E => ⟨origin.s,f E⟩

def crossEuler (c t : k₃) (x y : Surface) :=
  2 * baseEuler c x y + x.a * y.r - x.r * y.a - t * x.r * y.r

local instance basePairingDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance basePairingLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

section Matrix

variable {B : Scheme.{0}} (Y : SmoothProjectiveComplex 3)
    (p : Y.scheme ⟶ B) (K : InvertibleSheaf Y.scheme) (N : Y.scheme.Modules)
local notation "L" => (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj K

theorem block_matrix (d : (L).dual.obj ≅ N)
    (c m : k₃) (f : FiniteLocallyFreeSheaf B → Surface)
    (he : ∀ E F, baseEuler c (f E) (f F) =
      (sheafEuler Y ((Scheme.Modules.pullback p).obj E.obj)
        ((Scheme.Modules.pullback p).obj F.obj) : k₃))
    (hu : ∀ E F, crossEuler c m (f E) (f F) =
      (eulerCharBelow ℂ Y.scheme
        ((Scheme.Modules.pullback p).obj (E.dual ⊗ F).obj ⊗ K.obj) 4 : k₃))
    (hl : ∀ E : FiniteLocallyFreeSheaf B,
      eulerCharBelow ℂ Y.scheme ((Scheme.Modules.pullback p).obj E.obj ⊗ N) 4 = 0)
    (u v : Index B) :
    euler c m (embedBlock f u) (embedBlock f v) =
      (sheafEuler Y (generator p (L) u).obj (generator p (L) v).obj : k₃) := by
  cases u with
  | inl E =>
    cases v with
    | inl F =>
      rw [generator, generator, block_zero]
      simpa [euler, embedBlock, origin, baseEuler] using he E F
    | inr F =>
      rw [generator, generator, block_upper Y p K]
      simpa [euler, embedBlock, origin, baseEuler, crossEuler] using hu E F
  | inr E =>
    cases v with
    | inl F =>
      rw [generator, generator, block_lower Y p K E F N d, hl]
      simp [euler, embedBlock, origin, baseEuler]
    | inr F =>
      rw [generator, generator, both_twisted Y K, block_zero]
      simpa [euler, embedBlock, origin, baseEuler] using he E F

end Matrix

structure BasePairing {Z : Scheme.{0}} (χ : Z.Modules → ℤ)
    (V : FiniteLocallyFreeSheaf Z) (c t : k₃) (f : FiniteLocallyFreeSheaf Z → Surface) : Prop where
  diagonal : ∀ E F, baseEuler c (f E) (f F) = (χ (E.dual ⊗ F).obj : k₃)
  upper : ∀ E F, crossEuler c t (f E) (f F) =
    (χ ((E.dual ⊗ F).obj ⊗ V.dual.obj) : k₃)
  ranks : ∀ E x, (f E).r = (E.rank x : k₃)

variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "A" => (threefoldTargetAlgebra o m a b hV).obj
local notation "Y" => threefoldTargetVariety σ o m a b hV hab
local notation "π" => threefoldTargetProjection o m a b hV
local notation "B" => threefoldBlownUpBase o

local notation "V₀" => (⟨_, hV⟩ : FiniteLocallyFreeSheaf (B))

local notation "K" => threefoldTargetTwist σ o m a b hV 1
local notation "L" => (InvertibleSheaf.toFiniteLocallyFree (Y).scheme).obj (K)
local notation "P" => FiniteLocallyFreeSheaf.pullback (π)

set_option backward.isDefEq.respectTransparency true in
theorem no_embedding_of_base (c : k₃) (f : FiniteLocallyFreeSheaf (B) → Surface) (hσ : σ ≠ 0) (hm : (m : k₃) = 1)
    (hb : @BasePairing (B) (threefoldBaseEuler o) (V₀) c (m : k₃) f) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (Y) := by
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  let p : (Y).scheme ⟶ B := π
  let l : InvertibleSheaf (Y).scheme := K
  have hr' (i : Index (B)) : rank (embedBlock f i) =
      ((generator p ((InvertibleSheaf.toFiniteLocallyFree (Y).scheme).obj l) i).rank (genericPoint (Y).scheme) : k₃) := by
    have h := generator_rank p l i
    rw [h]
    cases i <;> simp [rank,embedBlock,origin,hb.ranks _ (genericPoint (B))]
  let N : (Y).scheme.Modules := (A).relativeProjTwistingSheaf (-1)
  let d : ((InvertibleSheaf.toFiniteLocallyFree (Y).scheme).obj l).dual.obj ≅ N :=
    cancel_line l ((A).relativeProjTwistingSheaf 0) N
      (threefoldTargetTwistTensorIso σ o m a b hV 0 1)
      (threefoldTargetTwistTensorIso σ o m a b hV (-1) 1)
  have hp' := block_matrix (Y) p l N d c (m : k₃) f
    (fun E F ↦ (hb.diagonal E F).trans (congrArg (fun z : ℤ ↦ (z : k₃))
      (threefoldTarget_sheafEuler_pullback σ o m a b hV hab E F).symm))
    (fun E F ↦ (hb.upper E F).trans (congrArg (fun z : ℤ ↦ (z : k₃))
      (threefoldTarget_twist_one_euler σ o m a b hV hab (E.dual ⊗ F)).symm))
    (threefoldTarget_twist_neg_one_euler σ o m a b hV hab)
  obtain ⟨cl,hp,hq⟩ := coordinates_of_expressions (Y) (generator (π) (L))
    (target_expressions σ o m a b hV hab) c (m : k₃) (embedBlock f)
    hp' hr'
  rw [hm] at hp
  exact InfinitesimalTwist.no_embedding_of_pairing σ hσ o m a b hV hab c cl hp hq

end DKInequality.ThreefoldModular
