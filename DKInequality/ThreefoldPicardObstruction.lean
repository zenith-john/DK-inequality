module

public import DKInequality.ThreefoldBasePairing
public import DKInequality.ThreefoldBlowupPairing
public import DKInequality.ThreefoldCrossEuler
public import DKInequality.ThreefoldExceptionalSections
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The threefold obstruction for the explicit cubic system on the abelian
threefold. The only additional geometric condition in the Picard version
is surjectivity of restriction on line bundle classes. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldModular

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

local notation "𝔽" => ZMod 3
variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "B" => threefoldBlownUpBase o
local notation "χ" => threefoldBaseEuler o
local notation "c" => ((χ) (𝟙_ (B).Modules) : 𝔽)
local notation "V" => (⟨_, hV⟩ : FiniteLocallyFreeSheaf (B))
local notation "Y" => threefoldTargetVariety σ o m a b hV hab

/-- Rank, negative degree on the exceptional line, and reduced Euler characteristic. -/
def coordinates (E : FiniteLocallyFreeSheaf (B)) : Surface :=
  letI : IsIntegral (B) := threefoldBlownUpBase_integral o
  let r := (E.rank (genericPoint (B)) : 𝔽)
  ⟨r, (threefoldExceptionalCoefficient o E : 𝔽), ((χ) E.obj : 𝔽) - (c) * r⟩

include hab in
theorem base_pairing (hL : SurfaceEuler.LineTest (SurfaceEuler.surface σ)) :
    BasePairing (χ) (V) (c) (m : 𝔽) (coordinates σ o) := by
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  have h (E F : FiniteLocallyFreeSheaf (B)) :
      baseEuler (c) (coordinates σ o E) (coordinates σ o F) = ((χ) (E.dual ⊗ F).obj : 𝔽) := by
    rw [threefoldBlowupEuler_of_lineTest σ o hL E F]
    dsimp only [baseEuler, coordinates]
    ring
  refine ⟨h, ?_, ?_⟩
  · intro E F
    rw [crossEuler, h, threefoldCrossEuler_mod_three σ o m a b hV hab E F]
    rfl
  · intro E x
    exact congrArg Nat.cast (E.rank.apply_eq_of_preconnectedSpace (genericPoint (B)) x)

theorem no_embedding_of_lineTest (hσ : σ ≠ 0) (hm : (m : 𝔽) = 1)
    (hL : SurfaceEuler.LineTest (SurfaceEuler.surface σ)) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (Y) :=
  no_embedding_of_base σ o m a b hV hab (c) (coordinates σ o) hσ hm
    (base_pairing σ o m a b hV hab hL)

theorem no_embedding_of_noetherLefschetz (hσ : σ ≠ 0) (hm : (m : 𝔽) = 1)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ))) :
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (Y) :=
  no_embedding_of_lineTest σ o m a b hV hab hσ hm
    (SurfaceEuler.lineTest_of_noetherLefschetz σ hσ hNL)

local notation "h₀" => threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
local notation "Y₀" => threefoldTargetVariety σ o m a b (h₀) hab

/-- Both conclusions, with the actual source, elementary transform and
common resolution. The result applies to every allowed point and pencil. -/
theorem counterexample_of_lineTest (hσ : σ ≠ 0) (hm : (m : 𝔽) = 1)
    (hL : SurfaceEuler.LineTest (SurfaceEuler.surface σ)) :
    (∃ q, HasPrimeCanonicalDifference (threefoldSourceVariety σ) (Y₀)
      (threefoldResolutionVariety σ o m a b hab) (threefoldFirstResolutionToSource o a b hab) q 2) ∧
      ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (Y₀) := by
  obtain ⟨q, _, F, hF, _, _, hcan⟩ := threefold_primeDifference_for_sections σ o m a b hab
  exact ⟨⟨q,F,hF,hcan⟩,no_embedding_of_lineTest σ o m a b (h₀) hab hσ hm hL⟩

theorem paperThreefold_of_lineTest (hσ : σ ≠ 0)
    (hL : SurfaceEuler.LineTest (SurfaceEuler.surface σ)) : PaperThreefold := by
  have : Smooth (threefoldSurfaceToComplex σ) := SmoothOfRelativeDimension.smooth 2 _
  obtain ⟨f,hf,_⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
    (threefoldSurfaceToComplex σ) Set.univ_nonempty
  let u : ThreefoldRationalPoint (threefoldSurfaceToComplex σ) := Over.homMk f hf
  obtain ⟨x,y,hxy⟩ := threefoldExceptionalTwist_one_sections u
  obtain ⟨⟨q,hq⟩,hn⟩ := counterexample_of_lineTest σ u 1 x y hxy hσ (by decide) hL
  exact ⟨_,_,_,_,q,hq,hn⟩

/-- A single smooth integral member with surjective Picard restriction suffices. -/
theorem paperThreefold_of_noetherLefschetz (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ))) :
    PaperThreefold :=
  paperThreefold_of_lineTest σ hσ (SurfaceEuler.lineTest_of_noetherLefschetz σ hσ hNL)

end DKInequality.ThreefoldModular
