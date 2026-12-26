module

public import DKInequality.ThreefoldCanonicalExample
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation

/-! The three sheaves on the source of the modular obstruction, in degree zero. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace CoherentDerived

variable {X : Scheme.{0}} [HasDerivedCategory X.Modules]

omit [HasDerivedCategory X.Modules] in
theorem finitePresentation_of_isZero (M : X.Modules) (h : IsZero M) :
    M.IsFinitePresentation := by
  have h₀ : IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{1}) :=
    TauCeti.SheafOfModules.isZero_free PEmpty
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso (h₀.iso h)
    (TauCeti.SheafOfModules.isFinitePresentation_free PEmpty)

/-- A finitely presented module placed in degree zero has bounded coherent homology. -/
theorem boundedCoherent_single (M : X.Modules) [hM : M.IsFinitePresentation] :
    boundedCoherent X ((DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  let A := (DerivedCategory.singleFunctor X.Modules 0).obj M
  have h (n : ℤ) (hn : n < 0 ∨ 0 < n) :
      IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj A) :=
    hn.elim (fun h ↦ A.isZero_of_isGE 0 n h) (fun h ↦ A.isZero_of_isLE 0 n h)
  refine ⟨⟨0, 0, h⟩, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst n
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M).symm hM
  · exact finitePresentation_of_isZero _ (h n (lt_or_gt_of_ne hn))

/-- The degree-zero object associated to a finitely presented module. -/
def single (M : X.Modules) [M.IsFinitePresentation] : CoherentDerived X :=
  ⟨_, boundedCoherent_single M⟩

theorem single_isZero_homology (M : X.Modules) [M.IsFinitePresentation] (n : ℤ) (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj (single M).obj) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor X.Modules 0).obj M) 0 n h
  · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor X.Modules 0).obj M) 0 n h

def single_zero_homology (M : X.Modules) [M.IsFinitePresentation] :
    (DerivedCategory.homologyFunctor X.Modules 0).obj (single M).obj ≅ M :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M

/-- The structure sheaf, placed in degree zero. -/
def structureObj (X : Scheme.{0}) [HasDerivedCategory X.Modules] : CoherentDerived X :=
  single (SheafOfModules.unit X.ringCatSheaf)

/-- The structure sheaf of a closed subscheme, viewed as a complex on the ambient scheme. -/
def closedObj [IsLocallyNoetherian X] {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] :
    CoherentDerived X :=
  single ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))

open CategoryTheory.Abelian

variable (k : Type) [Field k] [Linear k X.Modules]
  (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation]

/-- The coherent subcategory has exactly the same shifted Hom spaces as the
ambient derived category. In nonnegative degrees these are the Ext spaces. -/
def singleExtLinearEquiv [HasExt.{1} X.Modules] (n : ℕ) :
    Ext.{1} M N n ≃ₗ[k] (single M ⟶ (single N)⟦(n : ℤ)⟧) :=
  (Ext.homLinearEquiv (R := k) (X := M) (Y := N) (n := n)).trans
    (shiftedHomEquiv k (coherentDerivedInclusion X) (boundedCoherentProperty X).fullyFaithfulι
      (single M) (single N) (n : ℤ)).symm

omit [Linear k X.Modules] in
/-- Negative Ext groups of objects in degree zero vanish. -/
theorem single_negative (n : ℤ) (hn : n < 0) :
    Subsingleton (single M ⟶ (single N)⟦n⟧) := by
  let A := (DerivedCategory.singleFunctor X.Modules 0).obj M
  let B := (DerivedCategory.singleFunctor X.Modules 0).obj N
  have h : (B⟦n⟧).IsGE (-n) := DerivedCategory.TStructure.t.isGE_shift B 0 n (-n) (by omega)
  have hzero (f : A ⟶ B⟦n⟧) : f = 0 :=
    DerivedCategory.TStructure.t.zero f 0 (-n) (by omega)
  refine ⟨fun f g ↦ (coherentDerivedInclusion X).map_injective ?_⟩
  let e := ((coherentDerivedInclusion X).commShiftIso n).app (single N)
  apply (cancel_mono e.hom).mp
  exact (hzero (_ ≫ e.hom)).trans (hzero (_ ≫ e.hom)).symm

/-- If the higher Ext groups vanish, the Euler sum is just the dimension
of the degree-zero Hom space of sheaves. -/
theorem homEuler_single_of_higher_vanish [HasExt.{1} X.Modules]
    (h : ∀ n : ℕ, Subsingleton (Ext.{1} M N (n + 1))) :
    homEuler k (single M) (single N) = Module.finrank k (M ⟶ N) := by
  unfold homEuler
  rw [finsum_eq_single _ 0]
  · have e := (singleExtLinearEquiv k M N 0).symm.trans (Ext.linearEquiv₀ (R := k))
    simpa using congrArg (fun n : ℕ ↦ (n : ℤ)) e.finrank_eq
  · intro i hi
    have hs : Subsingleton (single M ⟶ (single N)⟦i⟧) := by
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact single_negative M N i hi
      lift i to ℕ using hi.le
      cases i with
      | zero => simp at hi
      | succ n =>
        have := h n
        exact (singleExtLinearEquiv k M N (n + 1)).symm.injective.subsingleton
    simp [Module.finrank_zero_of_subsingleton]

end CoherentDerived

namespace ThreefoldDerived

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

variable (σ : LineSection threefoldSurfaceLine)
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

set_option quotPrecheck false
local notation "X" => threefoldExampleSource σ
local notation "S" => threefoldSurface σ
local notation "s" => threefoldSurfaceToComplex σ
local notation "π" => TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)

/-- Inclusion of the projective line over the surface point `b`. -/
def fiberι : projectiveLine ℂ ⟶ X :=
  pullback.lift (π ≫ b.left) (𝟙 _) (by erw [Category.assoc, show b.left ≫ s = 𝟙 _ from Over.w b, Category.comp_id])

@[reassoc (attr := simp)]
theorem fiberι_fst : fiberι σ b ≫ pullback.fst s π = π ≫ b.left := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fiberι_snd : fiberι σ b ≫ pullback.snd s π = 𝟙 _ := pullback.lift_snd _ _ _

instance : IsClosedImmersion (fiberι σ b) :=
  (fiberι σ b).isClosedImmersion_of_comp_eq_id (fiberι_snd σ b)

/-- Inclusion of the section at infinity of the product bundle. -/
def sectionι : S ⟶ X :=
  pullback.lift (𝟙 _) (s ≫ projectiveLine.infinitySection ℂ) (by
    have h := projectiveLine.infinitySection_over ℂ
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at h
    rw [Category.assoc, h, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem sectionι_fst : sectionι σ ≫ pullback.fst s π = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sectionι_snd : sectionι σ ≫ pullback.snd s π = s ≫ projectiveLine.infinitySection ℂ :=
  pullback.lift_snd _ _ _

instance : IsClosedImmersion (sectionι σ) :=
  (sectionι σ).isClosedImmersion_of_comp_eq_id (sectionι_fst σ)

/-- The section and the fiber meet at the specified point at infinity. -/
theorem section_meets_fiber :
    b.left ≫ sectionι σ = projectiveLine.infinitySection ℂ ≫ fiberι σ b := by
  have h := projectiveLine.infinitySection_over ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at h
  apply pullback.hom_ext
  · erw [Category.assoc, sectionι_fst, Category.assoc, fiberι_fst, ← Category.assoc,
      h, Category.comp_id]
  · erw [Category.assoc, sectionι_snd, ← Category.assoc, show b.left ≫ s = 𝟙 _ from Over.w b, Category.id_comp,
      Category.assoc, fiberι_snd, Category.comp_id]

local instance : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian (threefoldExampleSourceToComplex σ)

/-- The object `𝒪_{ℓ_b}` of the modular obstruction. -/
def fiber : CoherentDerived X := CoherentDerived.closedObj (fiberι σ b)

/-- The object `𝒪_{Σ × {∞}}`. -/
def sectionObj : CoherentDerived X := CoherentDerived.closedObj (sectionι σ)

/-- The object `𝒪_X`. -/
def structureObj : CoherentDerived X := CoherentDerived.structureObj X

end ThreefoldDerived
end DKInequality
