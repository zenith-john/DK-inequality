module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-! Bounded objects with finitely presented homology sheaves in the ambient derived
category of sheaves of modules. For locally Noetherian schemes this is the usual
coherence condition on the homology sheaves. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

@[expose] public section

namespace DKInequality

variable (X : Scheme) [HasDerivedCategory X.Modules]

/-- In cohomological grading, the homology of a shift by `a` in degree `n` is the
original homology in degree `a + n`. -/
noncomputable def schemeHomologyShiftIso (Q : DerivedCategory X.Modules) (a n : ℤ) :
    (DerivedCategory.homologyFunctor X.Modules n).obj (Q⟦a⟧) ≅
      (DerivedCategory.homologyFunctor X.Modules (a + n)).obj Q :=
  ((DerivedCategory.homologyFunctor X.Modules 0).shiftIso a n (a + n) rfl).app Q

/-- A derived object with bounded homology, all of whose homology sheaves are finitely
presented. -/
def boundedCoherent (Q : DerivedCategory X.Modules) : Prop :=
  (∃ l u : ℤ, ∀ n : ℤ, n < l ∨ u < n →
    IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj Q)) ∧
  ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj Q).IsFinitePresentation

/-- The property defining the full subcategory of bounded coherent derived objects. -/
abbrev boundedCoherentProperty : ObjectProperty (DerivedCategory X.Modules) :=
  boundedCoherent X

instance : (boundedCoherentProperty X).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨⟨l, u, hb⟩, hfp⟩ := h
    exact ⟨⟨l, u, fun n hn =>
        (hb n hn).of_iso ((DerivedCategory.homologyFunctor X.Modules n).mapIso e).symm⟩,
      fun n => (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
        ((DerivedCategory.homologyFunctor X.Modules n).mapIso e) (hfp n)⟩

theorem boundedCoherent_shift (Q : DerivedCategory X.Modules) (a : ℤ)
    (h : boundedCoherent X Q) : boundedCoherent X (Q⟦a⟧) := by
  obtain ⟨⟨l, u, hb⟩, hfp⟩ := h
  refine ⟨⟨l - a, u - a, ?_⟩, fun n =>
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (schemeHomologyShiftIso X Q a n).symm (hfp (a + n))⟩
  intro n hn
  apply (hb (a + n) ?_).of_iso (schemeHomologyShiftIso X Q a n)
  rcases hn with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

instance : (boundedCoherentProperty X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun Q h => boundedCoherent_shift X Q a h⟩

/-- The full subcategory of bounded coherent derived objects on `X`. -/
abbrev CoherentDerived := (boundedCoherentProperty X).FullSubcategory

/-- Inclusion of the bounded coherent subcategory into the ambient derived category. -/
noncomputable abbrev coherentDerivedInclusion : CoherentDerived X ⥤ DerivedCategory X.Modules :=
  (boundedCoherentProperty X).ι

variable {X} {Y : Scheme} [HasDerivedCategory Y.Modules]

/-- A functor preserves distinguished triangles when it takes triangles distinguished
in the ambient source category to triangles distinguished in the ambient target category. -/
def CoherentDerived.PreservesDistinguished (F : CoherentDerived X ⥤ CoherentDerived Y)
    [F.CommShift ℤ] : Prop :=
  ∀ T : Triangle (CoherentDerived X),
    (coherentDerivedInclusion X).mapTriangle.obj T ∈ distTriang (DerivedCategory X.Modules) →
    (coherentDerivedInclusion Y).mapTriangle.obj (F.mapTriangle.obj T) ∈
      distTriang (DerivedCategory Y.Modules)

/-- The existence of a fully faithful additive functor commuting with shift and
preserving distinguished triangles on the bounded coherent derived categories. -/
def HasCoherentDerivedEmbedding (X Y : Scheme)
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] : Prop :=
  ∃ (F : CoherentDerived X ⥤ CoherentDerived Y) (_ : F.Additive) (_ : F.CommShift ℤ),
    Nonempty F.FullyFaithful ∧ CoherentDerived.PreservesDistinguished F

end DKInequality
