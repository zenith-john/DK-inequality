module

public import DKInequality.ThreefoldBlowupPairingGenerators

/-! The diagonal block of the Euler form for the point blowup in the
threefold construction. The Noether–Lefschetz surjection on the original
surface is the only Picard input. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open DKInequality.SurfaceEuler DKInequality.SurfaceEuler.Blowup

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (hσ : σ ≠ 0)
    (hNL : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)))

local notation "B" => threefoldBlownUpBase o
local notation "X" => blownUp σ o
local notation "O" => 𝟙_ (B).Modules
local notation "J" => (threefoldExceptionalIdealLine o).dual
local notation "𝔽" => ZMod 3

include hσ hNL in
/-- Euler pairing modulo three of arbitrary coherent sheaves on the
point blowup, using the additive extension of the exceptional coefficient. -/
theorem threefoldBlowupPairing_coherent
    (M N : (B).Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    Pair (X) (J).obj M N :=
  pair σ o (lineTest_of_noetherLefschetz σ hσ hNL) M N

/-- The Euler form modulo three in the rank, exceptional coefficient and
Euler characteristic coordinates, assuming the line test on the original surface. -/
theorem threefoldBlowupEuler_of_lineTest (hL : LineTest (surface σ))
    (E F : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    let r := (E.rank (genericPoint (B)) : 𝔽)
    let s := (F.rank (genericPoint (B)) : 𝔽)
    (threefoldBaseEuler o (E.dual ⊗ F).obj : 𝔽) =
      r * (threefoldBaseEuler o F.obj : 𝔽) + (threefoldBaseEuler o E.obj : 𝔽) * s -
      (threefoldBaseEuler o (O) : 𝔽) * r * s -
      (threefoldExceptionalCoefficient o E : 𝔽) * s +
      (threefoldExceptionalCoefficient o E : 𝔽) * (threefoldExceptionalCoefficient o F : 𝔽) := by
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  have h := pair σ o hL E.obj F.obj
  unfold Pair at h
  have h₀ (M : (B).Modules) [M.IsFinitePresentation] :
      sheafEuler (X) (𝟙_ (X).scheme.Modules) M = threefoldBaseEuler o M :=
    χ_eq σ o M
  have h₁ : sheafEuler (X) E.obj F.obj = threefoldBaseEuler o (E.dual ⊗ F).obj :=
    bundle_sheafEuler (X) E F.obj
  rw [h₁, h₀ F.obj, h₀ E.obj, h₀ (O), rank_bundle E, rank_bundle F,
    coeff_bundle σ o E, coeff_bundle σ o F] at h
  exact h

include hσ hNL in
/-- The Euler form modulo three in the rank, exceptional coefficient and
Euler characteristic coordinates on the blown-up surface. -/
theorem threefoldBlowupEuler_mod_three (E F : FiniteLocallyFreeSheaf (B)) :
    letI : IsIntegral (B) := threefoldBlownUpBase_integral o
    let r := (E.rank (genericPoint (B)) : 𝔽)
    let s := (F.rank (genericPoint (B)) : 𝔽)
    (threefoldBaseEuler o (E.dual ⊗ F).obj : 𝔽) =
      r * (threefoldBaseEuler o F.obj : 𝔽) + (threefoldBaseEuler o E.obj : 𝔽) * s -
      (threefoldBaseEuler o (O) : 𝔽) * r * s -
      (threefoldExceptionalCoefficient o E : 𝔽) * s +
      (threefoldExceptionalCoefficient o E : 𝔽) * (threefoldExceptionalCoefficient o F : 𝔽) :=
  threefoldBlowupEuler_of_lineTest σ o (lineTest_of_noetherLefschetz σ hσ hNL) E F

end DKInequality
