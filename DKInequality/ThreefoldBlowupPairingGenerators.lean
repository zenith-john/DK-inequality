module

public import DKInequality.ThreefoldBlowupPairingLinear
public import DKInequality.ThreefoldBlowupGeneration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Computation of the Euler matrix on the pullback block and the two
exceptional lines of the point blowup. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler.Blowup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "B" => threefoldBlownUpBase o
local notation "D" => threefoldExceptional o
local notation "j" => threefoldExceptionalι o
local notation "g" => threefoldBaseBlowupMap o
local notation "π" => threefoldExceptionalProjection o
local notation "I" => threefoldExceptionalIdealLine o
local notation "J" => (threefoldExceptionalIdealLine o).dual
local notation "O" => 𝟙_ (B).Modules
local notation "X" => blownUp σ o
local notation "S" => threefoldSurface σ
local notation "P" => Scheme.Modules.pullback (g)
local notation "𝔽" => ZMod 3


local notation "Z" => χ σ o
local notation "a" => coeff (X) (J).obj
local notation "Rel" => Pair (X) (J).obj
local notation "T" => (InvertibleSheaf.toFiniteLocallyFree (B)).obj
local notation "U" => 𝟙_ (S).Modules

local instance blownUp_integral : IsIntegral (B) := threefoldBlownUpBase_integral o

/-- The three types of generators used for the Euler computation. -/
def generator (M : (B).Modules) : Prop :=
  (∃ E : FiniteLocallyFreeSheaf (S), M = (P).obj E.obj) ∨
    M = (I).obj ∨ M = (J).obj

omit [IsIntegral (S)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
theorem generator_fp (M : (B).Modules) (h : generator σ o M) : M.IsFinitePresentation := by
  rcases h with ⟨E,rfl⟩ | rfl | rfl
  · exact isFinitePresentation_pullback (g) E.obj
  · exact ((T) (I)).property.2
  · exact ((T) (J)).property.2

/-- The Euler expression for the exceptional coefficient agrees with
minus the degree of the restricted bundle. -/
theorem coeff_bundle (E : FiniteLocallyFreeSheaf (B)) :
    (a) E.obj = (threefoldExceptionalCoefficient o E : 𝔽) := by
  unfold coeff threefoldExceptionalCoefficient
  rw [J_pair, rank_bundle, Int.cast_sub, Int.cast_sub, Int.cast_natCast]
  change _ = (E.rank (genericPoint (B)) : 𝔽) - (onCurve σ o E.obj : 𝔽)
  unfold χ
  ring!

theorem coeff_pull (E : FiniteLocallyFreeSheaf (S)) :
    (a) ((P).obj E.obj) = 0 := by
  have h := J_pair σ o ((FiniteLocallyFreeSheaf.pullback (g)).obj E)
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, onCurve_pull] at h
  unfold coeff
  rw [h, pull_rank σ o E, Int.cast_sub, Int.cast_natCast]
  unfold χ
  ring!

theorem coeff_I : (a) (I).obj = -1 := by
  have h : sheafEuler (X) (J).obj (I).obj = (Z) (I).obj - onCurve σ o (I).obj :=
    J_pair σ o ((T) (I))
  unfold coeff
  rw [h, onCurve_I, rank_line, Int.cast_sub, Int.cast_ofNat, Nat.cast_one]
  unfold χ
  ring!

theorem coeff_J : (a) (J).obj = 1 := by
  have h : sheafEuler (X) (J).obj (J).obj = (Z) (J).obj - onCurve σ o (J).obj :=
    J_pair σ o ((T) (J))
  unfold coeff
  rw [h, onCurve_J, rank_line, sub_zero, Nat.cast_one]
  unfold χ
  ring!

private theorem val_I :
    sheafEuler (X) (𝟙_ (X).scheme.Modules) (I).obj =
      sheafEuler (X) (𝟙_ (X).scheme.Modules) (𝟙_ (X).scheme.Modules) - 1 := χ_I σ o

private theorem val_J :
    sheafEuler (X) (𝟙_ (X).scheme.Modules) (J).obj =
      sheafEuler (X) (𝟙_ (X).scheme.Modules) (𝟙_ (X).scheme.Modules) := χ_J σ o

private theorem pair_J (E : FiniteLocallyFreeSheaf (B)) :
    (Rel) (J).obj E.obj := by
  unfold Pair
  rw [J_pair, rank_line, coeff_J, Nat.cast_one, val_J σ o]
  unfold coeff
  rw [J_pair, Int.cast_sub]
  unfold χ
  ring!

private theorem pair_I (E : FiniteLocallyFreeSheaf (B))
    (he : onCurve σ o ((J).obj ⊗ E.obj) =
      onCurve σ o E.obj - (rank E.obj : ℤ)) :
    (Rel) (I).obj E.obj := by
  unfold Pair
  rw [I_pair, rank_line, coeff_I, Nat.cast_one, val_I σ o, he]
  unfold coeff
  rw [J_pair]
  simp only [χ, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  ring!

private theorem pair_I_generators (M : (B).Modules) (h : generator σ o M) :
    (Rel) (I).obj M := by
  rcases h with ⟨E,rfl⟩ | rfl | rfl
  · rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (g) E]
    apply pair_I
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, onCurve_J_pull, onCurve_pull,
      pull_rank σ o E, sub_self]
  · refine pair_I σ o ((T) (I)) ?_
    change onCurve σ o ((J).obj ⊗ (I).obj) = onCurve σ o (I).obj - (rank (I).obj : ℤ)
    rw [onCurve_JI, onCurve_I, rank_line]
    decide
  · refine pair_I σ o ((T) (J)) ?_
    change onCurve σ o ((J).obj ⊗ (J).obj) = onCurve σ o (J).obj - (rank (J).obj : ℤ)
    rw [onCurve_JJ, onCurve_J, rank_line]
    decide

private theorem pair_J_generators (M : (B).Modules) (h : generator σ o M) :
    (Rel) (J).obj M := by
  rcases h with ⟨E,rfl⟩ | rfl | rfl
  · rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (g) E]
    exact pair_J σ o _
  · exact pair_J σ o ((T) (I))
  · exact pair_J σ o ((T) (J))

variable (hL : LineTest (surface σ))

include hL in
private theorem dual_value (E : FiniteLocallyFreeSheaf (S)) :
    (sheafEuler (surface σ) E.obj (U) : 𝔽) = (sheafEuler (surface σ) (U) E.obj : 𝔽) := by
  have h := pairing_of_lines (surface σ) hL E.obj (U)
  erw [rank_unit (surface σ), Nat.cast_one] at h
  linear_combination (norm := ring!) h

include hL in
private theorem pair_pull_generators (E : FiniteLocallyFreeSheaf (S))
    (M : (B).Modules) (h : generator σ o M) : (Rel) ((P).obj E.obj) M := by
  unfold Pair
  rw [coeff_pull, pull_rank σ o E, pull_value σ o E]
  rcases h with ⟨F,rfl⟩ | rfl | rfl
  · rw [pull_pair, pull_rank σ o F, pull_value σ o F, unit_unit]
    have h := pairing_of_lines (surface σ) hL E.obj F.obj
    linear_combination (norm := ring!) h
  · rw [pull_I, Int.cast_sub, Int.cast_natCast, dual_value σ hL E, rank_line,
      Nat.cast_one, val_I σ o, Int.cast_sub, Int.cast_one]
    ring!
  · rw [pull_J, dual_value σ hL E, rank_line, Nat.cast_one, val_J σ o]
    ring!

local instance (Y : Scheme.{0}) : HasDerivedCategory Y.Modules := HasDerivedCategory.standard Y.Modules

theorem generates : Generates (X) (generator σ o) := by
  intro Q hiso htri hQ M hM
  exact threefoldBlowup_generation σ o Q
    (fun E ↦ hQ _ (.inl ⟨E,rfl⟩)) (hQ _ (.inr (.inl rfl)))
    (hQ _ (.inr (.inr rfl))) M

include hL in
theorem pair (M N : (B).Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (Rel) M N := by
  have : (J).obj.IsFinitePresentation := ((T) (J)).property.2
  refine pair_of_generators (X) (generator σ o) (generator_fp σ o)
    (generates σ o) (J).obj ?_ M N
  intro A C hA hC
  rcases hA with ⟨E,rfl⟩ | rfl | rfl
  · exact pair_pull_generators σ o hL E C hC
  · exact pair_I_generators σ o C hC
  · exact pair_J_generators σ o C hC

end DKInequality.SurfaceEuler.Blowup
