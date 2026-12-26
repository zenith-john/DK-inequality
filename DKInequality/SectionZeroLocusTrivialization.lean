module

public import DKInequality.SectionZeroLocusBaseChange

/-! Affine equations for zero schemes after trivializing the line bundle. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality

universe u
variable {X : Scheme.{u}}

/-- Evaluate a section against a frame of the dual on an affine chart. -/
def sectionCoefficient (L : InvertibleSheaf X) (s : LineSection L)
    (U : X.affineOpens)
    (frame : Γ(X, U) ≃ₗ[Γ(X, U)] Γ((InvertibleSheaf.dual L).obj, U)) : Γ(X, U) :=
  let e : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let φ := e.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  φ.app U (frame 1)

set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart with a dual frame, the section zero ideal is generated
by the coefficient of the section in the corresponding line-bundle frame. -/
theorem sectionZeroIdeal_ideal_eq_span_coefficient (L : InvertibleSheaf X) (s : LineSection L)
    (U : X.affineOpens)
    (frame : Γ(X, U) ≃ₗ[Γ(X, U)] Γ((InvertibleSheaf.dual L).obj, U)) :
    (sectionZeroIdeal L s).ideal U = Ideal.span {sectionCoefficient L s U frame} := by
  let e : (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let φ := e.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  change φ.imageIdealSheaf.ideal U = Ideal.span ({φ.app U (frame 1)} : Set Γ(X, U))
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal]
  ext r
  rw [Scheme.Modules.Hom.mem_imageIdeal]
  change (∃ z : Γ((InvertibleSheaf.dual L).obj, U), (φ.app U z : Γ(X, U)) = r) ↔
    r ∈ Ideal.span ({φ.app U (frame 1)} : Set Γ(X, U))
  rw [Ideal.mem_span_singleton]
  have hframe (a : Γ(X, U)) : frame a = a • frame 1 := by
    rw [← frame.map_smul]
    congr 1
    exact (mul_one a).symm
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := frame.surjective z
    refine ⟨a, ?_⟩
    rw [hframe, Scheme.Modules.Hom.app_smul]
    exact mul_comm (G := Γ(X, U)) a (φ.app U (frame 1))
  · rintro ⟨a, rfl⟩
    refine ⟨frame a, ?_⟩
    rw [hframe, Scheme.Modules.Hom.app_smul]
    exact mul_comm (G := Γ(X, U)) a (φ.app U (frame 1))

end DKInequality
