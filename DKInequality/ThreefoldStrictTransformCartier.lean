module

public import DKInequality.ThreefoldStrictTransformChart
public import DKInequality.ThreefoldFirstResolutionGeometry
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Effective Cartier structure on the strict transform. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace DKInequality

universe u

/-- If an effective Cartier ideal times an ideal is effective Cartier, the
second ideal is effective Cartier as well. -/
theorem isEffectiveCartier_of_mul_left {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hIJ : (I * J).IsEffectiveCartier) : J.IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro x
  obtain ⟨U, hxU, a, ha, hIa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI x
  obtain ⟨V, hVU, hxV, c, hc, hIJc⟩ := hIJ.exists_eq_span_singleton_le U.val hxU
  let a' := X.presheaf.map (homOfLE hVU).op a
  have ha' : IsSMulRegular Γ(X, V) a' := U.property.isSMulRegular_map hVU ha
  have hIa' : I.ideal V = Ideal.span {a'} := by
    rw [← I.map_ideal hVU, hIa, Ideal.map_span, Set.image_singleton]
    rfl
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIa'] at hIJc
  have hmem : c ∈ Ideal.span {a'} * J.ideal V := hIJc.symm ▸ Ideal.subset_span (by simp)
  obtain ⟨b, _, hab⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have hb : IsSMulRegular Γ(X, V) b := by
    intro z w hzw
    apply hc
    change c • z = c • w
    simpa only [← hab, mul_smul] using congrArg (a' • ·) hzw
  refine ⟨V, hxV, b, hb, (ha'.span_singleton_mul_right_inj).mp ?_⟩
  rwa [Ideal.span_singleton_mul_span_singleton, hab]

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- The scheme-theoretic strict transform is an effective Cartier divisor
on the actual smooth integral first resolution. -/
theorem threefoldStrictTransform_isEffectiveCartier [IsIntegral S]
    [SmoothOfRelativeDimension 2 p] (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) :
    (threefoldStrictTransformι o σ₁ σ₂ hσ).ker.IsEffectiveCartier := by
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let D := (threefoldExceptionalProductι o).ker
  let q := J.blowupToBase
  have := threefoldIntermediate_integral o
  have : IsIntegral J.blowup := threefoldFirstResolution_integral o σ₁ σ₂ hσ hS
  have : IsModification q := threefoldFirstResolutionToIntermediate_modification o σ₁ σ₂ hσ hS
  have hD : D.IsEffectiveCartier := threefoldExceptionalProduct_isEffectiveCartier o
  let V : (threefoldIntermediate o).Opens := D.support.compl
  have hdom : IsSchemeTheoreticallyDominant V.ι := hD.isSchemeTheoreticallyDominant_support_compl_ι
  have hne : (D.support.compl : Set (threefoldIntermediate o)).Nonempty := by
    by_contra hn
    have : IsEmpty V := ⟨fun z ↦ hn ⟨z.val, z.property⟩⟩
    have h := Scheme.ker_eq_top_of_isEmpty V.ι
    rw [V.ι.ker_eq_bot] at h
    have h' := congrArg (fun I : (threefoldIntermediate o).IdealSheafData ↦ I.support) h
    rw [Scheme.IdealSheafData.support_bot, Scheme.IdealSheafData.support_top] at h'
    have hm : genericPoint (threefoldIntermediate o) ∈ (⊤ : TopologicalSpace.Closeds (threefoldIntermediate o)) :=
      trivial
    rw [h'] at hm
    exact hm
  have hη : q (genericPoint J.blowup) ∉ D.support := by
    rw [q.genericPoint_eq_of_isDominant]
    exact ((genericPoint_spec _).mem_open_set_iff D.support.compl.isOpen).mpr (by simpa only [Set.univ_inter] using hne)
  have htotal := hD.comap_of_isIntegral q hη
  rw [threefoldStrictTransform_totalTransform o σ₁ σ₂ hσ] at htotal
  exact isEffectiveCartier_of_mul_left J.isEffectiveCartier_comap_blowupToBase htotal

end DKInequality