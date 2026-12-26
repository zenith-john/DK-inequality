module

public import DKInequality.ThreefoldLocalizedCanonicalChart
import Mathlib.RingTheory.Localization.BaseChange

/-! The two principal refinements cover the blowup over the principal base chart. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace DKInequality

universe u

noncomputable section

variable {U : Scheme.{u}} (J : U.IdealSheafData)
  {V : U.affineOpens} (hV : IsAffineOpen V.val) {b : Γ(U, V)}

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option maxHeartbeats 800000 in
/-- Points on a standard chart lying over the principal base open already
lie on its actual principal refinement. -/
theorem mem_range_localizedCanonicalBlowupChart (hb : b ∈ J.ideal V)
    (t : Γ(U, V)) (y : Spec (.of ((J.ideal V).affineBlowup b (Localization.Away b))))
    (hy : t ∉ (Spec.algebraMap Γ(U, V) _ y).asIdeal) :
    blowupCanonicalChart J hV hb y ∈ Set.range (localizedCanonicalBlowupChart J hV hb t) := by
  let R := Γ(U, V)
  let T := Localization.Away t
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let D := localizedCanonicalBlowupChartRing J b t
  let e : T ⊗[R] B ≃ₐ[T] D := affineBlowupFlatBaseChangeEquiv (A := T) (J.ideal V) hb
  let f : CommRingCat.of (T ⊗[R] B) ⟶ CommRingCat.of D := CommRingCat.ofHom e.toRingHom
  have hf : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have hSpec : IsIso (Spec.map f) := inferInstance
  have hy' : y ∈ Set.range (Spec.algebraMap B (T ⊗[R] B)) := by
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap B (T ⊗[R] B)))
    rw [PrimeSpectrum.localization_away_comap_range (T ⊗[R] B) (algebraMap R B t)]
    exact hy
  obtain ⟨z, hz⟩ := hy'
  refine ⟨inv (Spec.map f) z, ?_⟩
  have hz' : Spec.map f (inv (Spec.map f) z) = z := by
    simp
  change blowupCanonicalChart J hV hb
    (Spec.algebraMap B (T ⊗[R] B) (Spec.map f (inv (Spec.map f) z))) = _
  rw [hz', hz]

/-- The two principal refinements cover the blowup over the principal
open wherever the two elements generate the center ideal. -/
theorem localizedCanonicalBlowupChart_exists_mem_range {a b : Γ(U, V)}
    (hJ : J.ideal V = Ideal.span {a, b}) (t : Γ(U, V)) (x : J.blowup)
    (hx : J.blowupToBase x ∈ V.val)
    (ht : t ∉ (hV.primeIdealOf ⟨J.blowupToBase x, hx⟩).asIdeal) :
    ∃ (d : Γ(U, V)) (hd : d ∈ J.ideal V), (d = a ∨ d = b) ∧
      x ∈ Set.range (localizedCanonicalBlowupChart J hV hd t) := by
  have hx' : x ∈ (J.blowupChart hV).opensRange := by
    rw [J.opensRange_blowupChart hV]
    exact hx
  obtain ⟨x', rfl⟩ := hx'
  let gen : Fin 2 → Γ(U, V) := ![a, b]
  have hgen : Ideal.span (Set.range gen) = J.ideal V := by
    dsimp only [gen]
    rw [Matrix.range_cons_cons_empty, hJ]
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι hgen).ge (Set.mem_univ x'))
  let d := gen i
  have hd : d ∈ J.ideal V := hgen ▸ Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨y, hy⟩ := (show x' ∈ (affineBlowupι (Localization.Away d) hd).opensRange from hi)
  have he : J.blowupChart hV x' = blowupCanonicalChart J hV hd y := by
    change _ = J.blowupChart hV (affineBlowupι (Localization.Away d) hd y)
    rw [hy]
  refine ⟨d, hd, ?_, ?_⟩
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [he]
    apply mem_range_localizedCanonicalBlowupChart J hV hd t y
    have hh := congrArg (fun f : Spec (.of ((J.ideal V).affineBlowup d
      (Localization.Away d))) ⟶ U ↦ f y) (blowupCanonicalChart_toBase J hV hd)
    have hpt : Spec.algebraMap Γ(U, V) _ y =
        hV.primeIdealOf ⟨J.blowupToBase (J.blowupChart hV x'), hx⟩ := by
      apply hV.fromSpec.isOpenEmbedding.injective
      rw [hV.fromSpec_primeIdealOf]
      change _ = J.blowupToBase (J.blowupChart hV x')
      rw [he]
      exact hh.symm
    rw [hpt]
    exact ht

end

end DKInequality