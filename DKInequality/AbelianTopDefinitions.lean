module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! Nonvanishing and disjoint sections for dimension induction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.AbelianTop

variable {X Y : Scheme.{0}}

/-- A nonzero cohomology group with finite type quasi-coherent coefficients. -/
def Nonvanishing (X : Scheme.{0}) (n : ℕ) : Prop :=
  ∃ M : X.Modules, M.IsQuasicoherent ∧ M.IsFiniteType ∧ Nontrivial (Cohomology M n)

/-- A projection with arbitrarily many disjoint closed sections. -/
def ManySections (p : Y ⟶ X) : Prop :=
  ∀ r : ℕ, ∃ i : Fin (r + 1) → (X ⟶ Y),
    (∀ j, IsClosedImmersion (i j)) ∧ (∀ j, i j ≫ p = 𝟙 _) ∧
    Pairwise fun a b ↦ Disjoint (Set.range (i a)) (Set.range (i b))

end DKInequality.AbelianTop