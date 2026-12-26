module

public import DKInequality.FourfoldComponentRoof

/-! Both projections of the simultaneous incidence are isomorphisms over rank one. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}
    (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)

theorem simultaneousRankOne_isIso :
    let W := matrixNonzeroOpen f
    IsIso (simultaneousComponentToImage a f W) ∧ IsIso (simultaneousComponentToRow a f W) := by
  intro W
  let U := imageIncidenceToBase a f ⁻¹ᵁ W
  let V := rowIncidenceToBase a f ⁻¹ᵁ W
  let e := incidenceRankOneIso k a f
  have : Mono (V.ι ≫ rowIncidenceToBase a f) := by
    rw [← rowIncidenceRankOneIso_over_base k a f]
    infer_instance
  have h : IsPullback (𝟙 U.toScheme) e.hom (U.ι ≫ imageIncidenceToBase a f)
      (V.ι ≫ rowIncidenceToBase a f) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp]
                                       exact (incidenceRankOneIso_over_base k a f).symm⟩
  have hp := simultaneousComponent_cartesian a f W
  constructor
  · rw [← hp.isoIsPullback_hom_fst _ _ h]
    infer_instance
  · rw [← hp.isoIsPullback_hom_snd _ _ h]
    infer_instance

theorem simultaneousRankOne_smooth (a : A ⟶ Spec (.of ℂ))
    [SmoothOfRelativeDimension 6 a] {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    let P := simultaneousComponentOpen a f (matrixNonzeroOpen f)
    SmoothOfRelativeDimension 4
      (P.ι ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a) := by
  intro P
  let U := imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
  have := (simultaneousRankOne_isIso a f).1
  have := (h.smooth_incidence_rankOne a).1
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 4)
    (simultaneousComponentToImage a f (matrixNonzeroOpen f) ≫ U.ι ≫ imageIncidenceToBase a f ≫ a))

end DKInequality.ProjectiveFourfold
