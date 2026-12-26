module

public import DKInequality.FourfoldTargetVertex
public import DKInequality.FourfoldExceptionalNonempty
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-! The projective line over a vertex is an effective Cartier divisor on the smooth
image centre. The local dimension formula works even when the centre is disconnected. -/

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {X C : Scheme}

/-- All open neighbourhoods of a point on a smooth scheme of pure dimension `n`
have dimension `n`. -/
private theorem smooth_localDimension (n : ℕ) (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] (x : X) : TauCeti.topologicalKrullDimAt X x = n := by
  have : Nonempty X := ⟨x⟩
  refine le_antisymm ((TauCeti.topologicalKrullDimAt_le x).trans_eq
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension p)) ?_
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  refine le_iInf fun U ↦ ?_
  let V : X.Opens := ⟨U.val, U.property.1⟩
  have : Nonempty V.toScheme := ⟨⟨x, U.property.2⟩⟩
  have : SmoothOfRelativeDimension n (V.ι ≫ p) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) (V.ι ≫ p))
  exact (topologicalKrullDim_eq_of_smoothOfRelativeDimension (V.ι ≫ p)).ge

/-- The kernel of a closed immersion of an integral curve into a smooth surface is
the ideal of a reduced prime divisor. -/
theorem effectiveCartier_of_curve_in_smoothSurface (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 p] (i : C ⟶ X) [IsClosedImmersion i]
    [IsIntegral C] (hdim : topologicalKrullDim C = 1) : i.ker.IsEffectiveCartier := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  have := SmoothOfRelativeDimension.smooth 2 p
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType p)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : TauCeti.AlgebraicGeometry.IsRegular X := ⟨isRegularLocalRing_stalk_of_smooth p⟩
  let η := i (genericPoint C)
  have hη : closure ({η} : Set X) = Set.range i := by
    have h := ((genericPoint_spec C).image i.continuous).def
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h
  have hcodim : Order.coheight η = 1 := by
    have h := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure k η
    rw [smooth_localDimension 2 p, Nat.cast_ofNat, ringKrullDim_stalk_eq_coheight, hη,
      topologicalKrullDim_range_of_isPreimmersion i, hdim, ← one_add_one_eq_two] at h
    exact_mod_cast ENat.WithBot.add_one_cancel.mp h.symm
  have hker : i.ker = vanishingIdeal ⟨closure {η}, isClosed_closure⟩ := by
    have hs : i.ker.support = ⟨closure {η}, isClosed_closure⟩ := by
      apply SetLike.coe_injective
      exact i.support_ker.trans (i.isClosedEmbedding.isClosed_range.closure_eq.trans hη.symm)
    refine le_antisymm ?_ (vanishingIdeal_le_ker_of_range_subset i hη.ge)
    rw [← hs, vanishingIdeal_support]
    exact le_radical _
  rw [hker]
  exact isEffectiveCartier_vanishingIdeal_closure_singleton_of_isRegular
    (coheight_le_of_relativeDimensionLE_of_field (d := 2) p) hcodim

namespace AbelianFourfoldModel
variable (B : AbelianFourfoldModel)

instance centerLine_closedImmersion : IsClosedImmersion B.centerLine := by
  have : IsClosedImmersion (B.centerLine ≫ B.I.subschemeι) := by
    rw [B.centerLine_comp]
    infer_instance
  exact IsClosedImmersion.of_comp B.centerLine B.I.subschemeι

/-- The entire projective line over the chosen vertex cuts out an effective Cartier
divisor on the image centre, with its scheme-theoretic fibre structure. -/
theorem centerLine_effective : B.centerLine.ker.IsEffectiveCartier := by
  have := B.I_smoothDimension
  have : SmoothOfRelativeDimension 1 (projectiveSpaceMap ℂ 1) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ 1
  exact effectiveCartier_of_curve_in_smoothSurface (B.I.subschemeι ≫ B.Z.toBase) B.centerLine
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (projectiveSpaceMap ℂ 1))

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
