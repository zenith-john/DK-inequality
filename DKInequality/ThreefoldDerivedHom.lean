module

public import DKInequality.ThreefoldDerivedCohomology
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.Topology.KrullDimension.Irreducible
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Degree-zero morphisms between the sheaves of the section and the fiber. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace CoherentDerived

variable {X Y Z : Scheme.{0}}

/-- Restriction of functions to a closed subscheme presented by a closed immersion. -/
def restrictClosed (i : Y ⟶ X) :
    (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

instance (i : Y ⟶ X) [IsClosedImmersion i] : Epi (restrictClosed i) :=
  Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ i.app_surjective U hU

/-- If restriction to one closed subscheme factors through restriction to
another, the kernels have the reverse inclusion. -/
theorem ker_le_of_restrictClosed (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (g : (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward j).obj (SheafOfModules.unit Z.ringCatSheaf))
    (hg : restrictClosed i ≫ g = restrictClosed j) : i.ker ≤ j.ker := by
  intro U t ht
  rw [i.ker_apply, RingHom.mem_ker] at ht
  rw [j.ker_apply, RingHom.mem_ker]
  have h : Scheme.Modules.Hom.app (restrictClosed i) U.val t = 0 := ht
  have h' := ConcreteCategory.congr_hom (congrArg (fun f ↦ Scheme.Modules.Hom.app f U.val) hg) t
  exact h'.symm.trans ((congrArg (Scheme.Modules.Hom.app g U.val) h).trans (map_zero _))

variable (k : Type) [Field k] [Linear k X.Modules]

/-- If the target has only scalar global sections, a nonzero morphism
between two closed-subscheme structure sheaves forces containment. -/
theorem subsingleton_closed_hom (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (h : Module.finrank k ((show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward j).obj (SheafOfModules.unit Z.ringCatSheaf)) = 1)
    (hne : ¬ i.ker ≤ j.ker) :
    Subsingleton ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward j).obj (SheafOfModules.unit Z.ringCatSheaf)) := by
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  by_contra hf
  have hif : restrictClosed i ≫ f ≠ 0 := by
    intro hzero
    exact hf ((cancel_epi (restrictClosed i)).mp (hzero.trans comp_zero.symm))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h hif (restrictClosed j)
  exact hne (ker_le_of_restrictClosed i j (c • f) (by rw [Linear.comp_smul, hc]))

/-- A quotient with a one-dimensional space of global sections has
one-dimensional endomorphism space. -/
theorem finrank_end_of_epi {M N : X.Modules} (p : M ⟶ N) [Epi p]
    (h : Module.finrank k (M ⟶ N) = 1) : Module.finrank k (N ⟶ N) = 1 := by
  have hid : 𝟙 N ≠ 0 := by
    obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp h
    intro he
    exact hv (by rw [← Category.comp_id v, he, comp_zero])
  have hp : p ≠ 0 := by
    intro he
    exact hid ((cancel_epi p).mp (by rw [Category.comp_id, comp_zero, he]))
  refine finrank_eq_one_iff'.mpr ⟨𝟙 N, hid, fun f ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h hp (p ≫ f)
  exact ⟨c, (cancel_epi p).mp (by rw [Linear.comp_smul, Category.comp_id, hc])⟩

omit [Linear k X.Modules] in
/-- Maps from a proper closed subscheme to the structure sheaf vanish
when the global functions on the ambient scheme are the ground field. -/
theorem subsingleton_hom_to_unit (p : X ⟶ Spec (.of k)) [IsIntegral X] [IsIso p.appTop]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i.ker ≠ ⊥) :
    Subsingleton ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf)) := by
  let _ := schemeGroundFieldLinear p
  have h := finrank_unit_pushforward p (𝟙 X) p (Category.id_comp _)
  have hne : ¬ i.ker ≤ (𝟙 X : X ⟶ X).ker := by
    rw [Scheme.Hom.ker_eq_bot_of_isIso (𝟙 X), le_bot_iff]
    exact hi
  have := subsingleton_closed_hom k i (𝟙 X) h hne
  let e := (Scheme.Modules.pushforwardId X).app (SheafOfModules.unit X.ringCatSheaf)
  exact ⟨fun f g ↦ (cancel_mono e.inv).mp (Subsingleton.elim _ _)⟩

/-- The degree-zero identification with morphisms of sheaves is linear. -/
def singleHomLinearEquiv [HasDerivedCategory X.Modules] [HasExt.{1} X.Modules]
    (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (single M ⟶ single N) ≃ₗ[k] (M ⟶ N) :=
  (Linear.homCongr k (Iso.refl (single M))
    ((shiftFunctorZero (CoherentDerived X) ℤ).app (single N))).symm.trans
      ((singleExtLinearEquiv k M N 0).symm.trans (Ext.linearEquiv₀ (R := k)))

end CoherentDerived

namespace ThreefoldDerived

variable (σ : LineSection threefoldSurfaceLine)
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "x" => threefoldExampleSourceToComplex σ

abbrev sectionModule : (threefoldExampleSource σ).Modules :=
  (Scheme.Modules.pushforward (sectionι σ)).obj (SheafOfModules.unit (threefoldSurface σ).ringCatSheaf)

theorem section_ideal_not_le_fiber : ¬ (sectionι σ).ker ≤ (fiberι σ b).ker := by
  intro h
  have h' := Scheme.IdealSheafData.comap_mono (fiberι σ b) h
  dsimp only at h'
  rw [section_ideal_on_fiber, Scheme.Hom.comap_ker_self] at h'
  have hz := le_bot_iff.mp h'
  have htop : (Set.range (projectiveLine.infinitySection ℂ)) = Set.univ := by
    rw [← (projectiveLine.infinitySection ℂ).isClosedEmbedding.isClosed_range.closure_eq,
      ← Scheme.Hom.support_ker, hz, Scheme.IdealSheafData.support_bot]
    rfl
  obtain ⟨z⟩ : Nonempty (Spec (.of (Polynomial ℂ))) := inferInstanceAs (Nonempty (PrimeSpectrum _))
  obtain ⟨u, hu⟩ := (show projectiveLine.polynomialChartι ℂ 0 z ∈
    Set.range (projectiveLine.infinitySection ℂ) by rw [htop]; exact Set.mem_univ _)
  exact projectiveLine.infinitySection_notMem_range_polynomialChartι ℂ u ⟨z, hu.symm⟩

theorem section_fiber_zero :
    Subsingleton (sectionModule σ ⟶ fiberModule σ b) := by
  let _ := schemeGroundFieldLinear x
  exact CoherentDerived.subsingleton_closed_hom ℂ (sectionι σ) (fiberι σ b)
    (structure_fiber_finrank σ b) (section_ideal_not_le_fiber σ b)

theorem fiber_end_finrank :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ (fiberModule σ b ⟶ fiberModule σ b) = 1 := by
  let _ := schemeGroundFieldLinear x
  exact CoherentDerived.finrank_end_of_epi ℂ (CoherentDerived.restrictClosed (fiberι σ b))
    (structure_fiber_finrank σ b)

local notation "s" => threefoldSurfaceToComplex σ
local notation "S" => threefoldSurface σ
local notation "X" => threefoldExampleSource σ

theorem sectionι_over : sectionι σ ≫ x = s := by
  unfold threefoldExampleSourceToComplex
  rw [← Category.assoc, sectionι_fst, Category.id_comp]

variable [IsIntegral (threefoldSurface σ)]

include b in
theorem structure_section_finrank :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ ((show (X).Modules from SheafOfModules.unit (X).ringCatSheaf) ⟶
      sectionModule σ) = 1 := by
  have : IsIso (s).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (appTop_bijective_of_section (show b.left ≫ s = 𝟙 _ from Over.w b))
  exact CoherentDerived.finrank_unit_pushforward x (sectionι σ) s (sectionι_over σ)

include b in
theorem section_end_finrank :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ (sectionModule σ ⟶ sectionModule σ) = 1 := by
  let _ := schemeGroundFieldLinear x
  exact CoherentDerived.finrank_end_of_epi ℂ (CoherentDerived.restrictClosed (sectionι σ))
    (structure_section_finrank σ b)

variable [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]

theorem fiber_ideal_not_le_section : ¬ (fiberι σ b).ker ≤ (sectionι σ).ker := by
  intro h
  have h' := Scheme.IdealSheafData.comap_mono (sectionι σ) h
  dsimp only at h'
  rw [fiber_ideal_on_section, Scheme.Hom.comap_ker_self] at h'
  have : IsClosedImmersion b.left := b.left.isClosedImmersion_of_comp_eq_id
    (show b.left ≫ s = 𝟙 _ from Over.w b)
  have htop : Set.range b.left = Set.univ := by
    rw [← b.left.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker,
      le_bot_iff.mp h', Scheme.IdealSheafData.support_bot]
    rfl
  have : Subsingleton (Over.mk (𝟙 (Spec (.of ℂ)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of ℂ)))
  have hs : Subsingleton (S) := (Set.range_eq_univ.mp htop).subsingleton
  have hd := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr hs
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension s (n := 2)] at hd
  norm_num at hd

theorem fiber_section_zero :
    Subsingleton (fiberModule σ b ⟶ sectionModule σ) := by
  let _ := schemeGroundFieldLinear x
  exact CoherentDerived.subsingleton_closed_hom ℂ (fiberι σ b) (sectionι σ)
    (structure_section_finrank σ b) (fiber_ideal_not_le_section σ b)

omit [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
include b in
theorem source_appTop_isIso : IsIso (x).appTop := by
  have : IsLocallyNoetherian (threefoldSurface σ) :=
    LocallyOfFiniteType.isLocallyNoetherian s
  have : IsIntegral (X) := threefoldSource_integral s
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (appTop_bijective_of_section (show (b.left ≫ sectionι σ) ≫ x = 𝟙 _ by
      rw [Category.assoc, sectionι_over]
      exact Over.w b))

/-- The degree-zero terms in the pairing of the two supported objects
with the structure sheaf. -/
theorem fiber_structure_zero :
    Subsingleton (fiberModule σ b ⟶ (show (X).Modules from SheafOfModules.unit (X).ringCatSheaf)) := by
  have : IsLocallyNoetherian (threefoldSurface σ) :=
    LocallyOfFiniteType.isLocallyNoetherian s
  have : IsIntegral (X) := threefoldSource_integral s
  have := source_appTop_isIso σ b
  exact CoherentDerived.subsingleton_hom_to_unit ℂ x (fiberι σ b)
    (fun h ↦ fiber_ideal_not_le_section σ b (h.le.trans bot_le))

local instance (T : Scheme.{0}) : HasDerivedCategory T.Modules :=
  HasDerivedCategory.standard T.Modules

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules

local instance : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian x

/-- The supported objects are simple in degree zero, with no morphisms
between them in either direction. -/
theorem supported_hom :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ (fiber σ b ⟶ fiber σ b) = 1 ∧
    Module.finrank ℂ (sectionObj σ ⟶ sectionObj σ) = 1 ∧
    Subsingleton (sectionObj σ ⟶ fiber σ b) ∧
    Subsingleton (fiber σ b ⟶ sectionObj σ) ∧
    Subsingleton (fiber σ b ⟶ structureObj σ) := by
  let _ := schemeGroundFieldLinear x
  have := section_fiber_zero σ b
  have := fiber_section_zero σ b
  have := fiber_structure_zero σ b
  exact ⟨(CoherentDerived.singleHomLinearEquiv ℂ (fiberModule σ b) (fiberModule σ b)).finrank_eq.trans
      (fiber_end_finrank σ b),
    (CoherentDerived.singleHomLinearEquiv ℂ (sectionModule σ) (sectionModule σ)).finrank_eq.trans
      (section_end_finrank σ b),
    (CoherentDerived.singleHomLinearEquiv ℂ (sectionModule σ) (fiberModule σ b)).injective.subsingleton,
    (CoherentDerived.singleHomLinearEquiv ℂ (fiberModule σ b) (sectionModule σ)).injective.subsingleton,
    (CoherentDerived.singleHomLinearEquiv ℂ (fiberModule σ b)
      (SheafOfModules.unit (X).ringCatSheaf)).injective.subsingleton⟩

end ThreefoldDerived
end DKInequality