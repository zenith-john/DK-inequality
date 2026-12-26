module

public import DKInequality.BundleResolution
public import DKInequality.BundleEuler
public import DKInequality.ThreefoldSectionExt
public import DKInequality.ThreefoldDerivedResolution
public import DKInequality.SupportedDevissage
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion

/-! On a smooth projective scheme the Euler pairing is finite on arbitrary
bounded coherent objects. We first identify Ext from a vector bundle with
cohomology over the ground field, by the exact tensor adjunction. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules MonoidalCategory MonoidalClosed
open DerivedCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Scheme.{0}} (k : Type) [Field k] [X.Over (Spec (.of k))]
local instance : Linear k X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of k))

theorem tensorLeft_ground_linear (E : X.Modules) : (tensorLeft E).Linear k := by
  constructor
  intro M N f a
  let s := X ↘ Spec (.of k)
  let r := (Scheme.ΓSpecIso (.of k)).inv a
  change E ◁ ((schemeFunctionCenter s r).app M ≫ f) =
    (schemeFunctionCenter s r).app (E ⊗ M) ≫ (E ◁ f)
  rw [MonoidalCategory.whiskerLeft_comp]
  congr 1
  apply TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf)
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  have h := (whiskerLeft_app_tmulRight E ((schemeFunctionCenter s r).app M)
      (U := U.unop) y x).trans
    (tmulRight_smul E (L := M) (U := U.unop) (s.appLE ⊤ U.unop (by simp) r) y x)
  simp only [tmulRight_apply] at h
  exact h

theorem bundle_ext_cohomology [HasExt.{1} X.Modules] (E : FiniteLocallyFreeSheaf X)
    (M : X.Modules) (n : ℕ) :
    Nonempty (Ext.{1} E.obj M n ≃ₗ[k]
      Cohomology ((FiniteLocallyFreeSheaf.dual E).obj ⊗ M) n) := by
  let D := (FiniteLocallyFreeSheaf.dual E).obj
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj E
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let adj : tensorLeft E.obj ⊣ tensorLeft D := tensorLeftAdjunction D E.obj
  let adj' : tensorLeft D ⊣ tensorLeft E.obj := tensorLeftAdjunction E.obj D
  have : PreservesLimits (tensorLeft E.obj) := adj'.rightAdjoint_preservesLimits
  have : PreservesLimits (tensorLeft D) := adj.rightAdjoint_preservesLimits
  have : (tensorLeft D).Additive := Functor.additive_of_preserves_binary_products _
  have : (tensorLeft E.obj).Additive := Functor.additive_of_preserves_binary_products _
  have : (tensorLeft D).Linear k := tensorLeft_ground_linear k D
  obtain ⟨e⟩ := CoherentDerived.nonempty_extUnitEquiv k (D ⊗ M) n
  exact ⟨(CoherentDerived.extFirstIso k (ρ_ E.obj) M n).trans
    ((adj.extLinearEquiv k).trans e)⟩

variable [HasDerivedCategory X.Modules]

local instance : HasExt.{1} X.Modules := HasExt.standard X.Modules

local notation "S" => singleFunctor X.Modules 0

theorem bundle_single_cohomology (E : FiniteLocallyFreeSheaf X) (M : X.Modules) (n : ℕ) :
    Nonempty (((S).obj E.obj ⟶ ((S).obj M)⟦(n : ℤ)⟧) ≃ₗ[k]
      Cohomology ((FiniteLocallyFreeSheaf.dual E).obj ⊗ M) n) := by
  obtain ⟨e⟩ := bundle_ext_cohomology k E M n
  exact ⟨(Ext.homLinearEquiv (R := k) (X := E.obj) (Y := M) (n := n)).symm.trans e⟩

variable [X.IsProjectiveOver k] [Infinite k] [Nonempty X]

theorem bundle_homFinite (d : ℕ) (hd : 0 < topologicalKrullDim X)
    (hd' : topologicalKrullDim X ≤ d) (E : FiniteLocallyFreeSheaf X)
    (M : X.Modules) [M.IsFinitePresentation] :
    HomFinite k ((S).obj E.obj) ((S).obj M) := by
  have : IsProper (X ↘ Spec (.of k)) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  let A := (FiniteLocallyFreeSheaf.dual E).obj ⊗ M
  have : (FiniteLocallyFreeSheaf.dual E).obj.IsFinitePresentation :=
    (FiniteLocallyFreeSheaf.dual E).property.2
  have : A.IsFinitePresentation := TauCeti.SheafOfModules.isFinitePresentation_tensorObj
    (R := X.sheaf) (M := (FiniteLocallyFreeSheaf.dual E).obj) (N := M)
  have neg (i : ℤ) (hi : i < 0) : Subsingleton ((S).obj E.obj ⟶ ((S).obj M)⟦i⟧) := by
    have : (((S).obj M)⟦i⟧).IsGE (-i) :=
      DerivedCategory.TStructure.t.isGE_shift _ 0 i (-i) (by omega)
    exact subsingleton_of_forall_eq 0 fun f ↦ DerivedCategory.TStructure.t.zero f 0 (-i) (by omega)
  constructor
  · intro i
    by_cases hi : i < 0
    · have := neg i hi
      infer_instance
    lift i to ℕ using le_of_not_gt hi
    have := finite_projective_of_positive_dimension k hd A i
    exact Module.Finite.equiv (bundle_single_cohomology k E M i).some.symm
  · apply (Set.finite_Icc (0 : ℤ) d).subset
    intro i hi
    have hn : 0 ≤ i := le_of_not_gt fun hn ↦ hi (neg i hn)
    refine ⟨hn, le_of_not_gt fun h ↦ hi ?_⟩
    lift i to ℕ using hn
    have := projective_cohomology_vanish k A i (lt_of_le_of_lt hd' (by exact_mod_cast h))
    exact (bundle_single_cohomology k E M i).some.injective.subsingleton


theorem single_homFinite (d : ℕ) (hd : 0 < d)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    HomFinite k ((S).obj M) ((S).obj N) := by
  suffices DivisiblePair k 1 ((S).obj M) ((S).obj N) from this.1
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := d)
  have hx : 0 < topologicalKrullDim X := by rw [hdim]; exact_mod_cast hd
  let P := leftPair k 1 ((S).obj N)
  have hb (E : FiniteLocallyFreeSheaf X) : P ((S).obj E.obj) :=
    ⟨bundle_homFinite k d hx hdim.le E N, one_dvd _⟩
  refine bundle_resolution_induction k (fun M ↦ P ((S).obj M)) hb ?_ d _
    (smooth_localProjectiveBound k d _)
  intro M hM E p hp ih
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  exact P.ext_of_isTriangulatedClosed₃ _ hs.singleTriangle_distinguished ih (hb E)

/-- Finiteness for both arguments of the Euler pairing follows from the
geometry. Here only the first argument requires a finite resolution. -/
theorem coherent_homFinite (d : ℕ) (hd : 0 < d)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (Q R : CoherentDerived X) : HomFinite k Q R := by
  suffices DivisiblePair k 1 Q R from this.1
  apply divisiblePair_of_homology k 1
  intro i j
  have := Q.property.2 i
  have := R.property.2 j
  exact ⟨single_homFinite k d hd _ _, one_dvd _⟩

end DKInequality
