module

public import DKInequality.PicardLiftingVariations
public import DKInequality.ThreefoldNegativePowersLocal
public import DKInequality.VeryGeneralMatrix

/-! Lifting transition data for the cubic system on the abelian threefold.
We fix a finite affine cover throughout the entire tower. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry DKInequality.ThreefoldNegativePowers DKInequality.VeryGeneral

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {X : Scheme.{0}} {J T : Type}

def CanLift (U : J → X.Opens) (I : X.IdealSheafData) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ t : Transitions U I n,
    ∃ v : Transitions U I (n+1), ∀ a, v.g a - t.g a ∈ (I^n).sections (meet U a)

theorem CanLift.tower {U : J → X.Opens} {I : X.IdealSheafData} (h : CanLift U I)
    (t : Transitions U I 1) :
    ∃ v : ∀ n : ℕ, Transitions U I (n+1), v 0 = t ∧
      ∀ n a, (v (n+1)).g a - (v n).g a ∈ (I^(n+1)).sections (meet U a) := by
  choose step hs using fun n ↦ h (n+1) (Nat.succ_pos _)
  let v (n : ℕ) := Nat.rec (motive := fun k ↦ Transitions U I (k+1)) t step n
  exact ⟨v,rfl,fun n ↦ hs n (v n)⟩

local notation "A" => threefoldAbelianBase.toScheme
local notation "L" => threefoldSurfaceLine
local instance : (A).Over (Spec (.of ℂ)) := abelianVarietyOver threefoldAbelianBase

variable {U : J → (A).Opens} [Finite J] [Fintype T]

/-- The affine criterion for lifting on the actual threefold. The
cohomology detection hypothesis is discharged by the elliptic pencils. -/
theorem canLift_of_derivations (σ : LineSection L) (hσ : σ ≠ 0)
    (hu : ∀ j, IsAffineOpen (U j)) (hc : ⨆ i, U i = ⊤)
    (s : T → Γ((L).obj,⊤)) (hs : ∀ w, ∃ c : T → ℂ, ∑ t, c t • s t = w)
    (v : ∀ a : Fin 3 → J, Γ((L).obj,meet U a))
    (f : Functions U 2) (r : T → Functions U 2)
    (hv : ∀ a, (L).obj.nonvanishingLocus (v a) = meet U a)
    (hf : ∀ a, σ.app (meet U a) (1 : Γ((A),meet U a)) = f a • v a)
    (hr : ∀ a t, (L).obj.presheaf.map (meet U a).leTop.op (s t) = r t a • v a)
    [∀ a : Fin 2 → J, Algebra ℚ Γ((A),meet U a)]
    [∀ a : Fin 3 → J, Algebra ℚ Γ((A),meet U a)]
    (d : ∀ a : Fin 2 → J, T → Derivation ℚ Γ((A),meet U a) Γ((A),meet U a))
    (e : ∀ a : Fin 3 → J, T → Derivation ℚ Γ((A),meet U a) Γ((A),meet U a))
    (hde : Compatible d e) (he : ∀ a i, e a i (f a) = r i a) :
    CanLift U (threefoldSurfaceInclusion σ).ker := by
  have : (A).IsSeparated := ⟨by rw [← Limits.terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
  let I := (threefoldSurfaceInclusion σ).ker
  let φ := fun t ↦ variation σ hσ (s t)
  have hgen (a) : I.sections (meet U a) = Ideal.span {f a} :=
    equation_sections σ (meet_affine hu a) _ (hv a) _ (hf a)
  have hm : Contractions (surfaceCartier σ hσ) φ f r :=
    fun n t a x z hx ↦ variation_multiply_app σ hσ (s t) n (meet_affine hu a)
      (v a) (hv a) (f a) (r t a) z (hf a) (hr a t) x hx
  intro n hn t
  apply t.lift_of_boundary hu hn
  refine boundary_of_tests (surfaceCartier σ hσ) φ f r hu hc hm
    (onPiece_injective σ hσ s hs) t.errorSections (t.obstruction_closed hu hn) ?_
  rw [t.regular_error]
  exact Transitions.tests d e hu f r hgen hde he t hn

end DKInequality.PicardLifting
