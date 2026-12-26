module

public import DKInequality.ThreefoldDerivedMixedChart

/-! Ext from the fiber to the structure sheaf and to the section on the actual product. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Polynomial

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldDerived
open ThreefoldKoszul

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules
local notation "π" => TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)
local notation "L" => projectiveLine ℂ

variable (σ : LineSection threefoldSurfaceLine)
  [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "s" => threefoldSurfaceToComplex σ
local notation "x" => threefoldExampleSourceToComplex σ
local notation "S" => threefoldSurface σ
local notation "B" => threefoldExampleSource σ

/-- Shrink the étale chart about the specified point to an affine chart. -/
theorem affine_plane_chart :
    ∃ (R : CommRingCat.{0}) (l : Spec R ⟶ S) (g : Spec R ⟶ Spec (.of ℂ[X][X])),
      IsOpenImmersion l ∧ Flat g ∧ Set.range b.left ⊆ Set.range l ∧
      (planeOrigin ℂ).ker.comap g = b.left.ker.comap l := by
  obtain ⟨V, W, g, hg, hb, _, hI⟩ := threefoldPoint_exists_etale_origin b
  let j := W.ι ≫ V.ι
  obtain ⟨w, hw⟩ := hb ⟨IsLocalRing.closedPoint ℂ, rfl⟩
  obtain ⟨U, hU, hwU, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top w)
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  refine ⟨Γ(W.toScheme, U), hU.fromSpec ≫ j, hU.fromSpec ≫ g, inferInstance,
    inferInstance, ?_, ?_⟩
  · have hu : w ∈ Set.range hU.fromSpec := by
      rw [← Scheme.Hom.coe_opensRange hU.fromSpec, hU.opensRange_fromSpec]
      exact hwU
    obtain ⟨t, ht⟩ := hu
    rintro _ ⟨z, rfl⟩
    refine ⟨t, ?_⟩
    rw [Scheme.Hom.comp_apply, ht, show j w = _ from hw]
    exact congrArg b.left (Subsingleton.elim (IsLocalRing.closedPoint ℂ) (show ↥(Spec (.of ℂ)) from z))
  · rw [Scheme.IdealSheafData.comap_comp, hI, threefoldPointIdeal_eq_ker,
      ← Scheme.IdealSheafData.comap_comp]

/-- The product chart is a projective line over an affine scheme. Both the
fiber and the section are compatible with this chart as closed subschemes. -/
theorem mixed_chart :
    ∃ (R : CommRingCat.{0}) (l : Spec R ⟶ S)
      (j : projectiveLine R ⟶ B) (i : L ⟶ projectiveLine R)
      (g : projectiveLine R ⟶ Spec (.of ℂ[X][X])) (u : Spec R ⟶ projectiveLine R),
      IsOpenImmersion j ∧ IsClosedImmersion i ∧ Flat g ∧
      i ≫ j = fiberι σ b ∧ (planeOrigin ℂ).ker.comap g = i.ker ∧
      IsClosedImmersion u ∧ IsPullback l u (sectionι σ) j ∧ IsIso u.appTop := by
  obtain ⟨R, l, g, hl, hg, hb, hI⟩ := affine_plane_chart σ b
  let φ := Spec.preimage (l ≫ s)
  let : Algebra ℂ R := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = l ≫ s := Spec.map_preimage _
  let q := TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  let t := projectiveLine.baseChangeProjection ℂ R
  have hR : IsPullback t q π (l ≫ s) := by
    rw [← hφ]
    exact projectiveLine.isPullback_baseChangeProjection ℂ R
  let a := pullback.fst s π
  let j : projectiveLine R ⟶ B :=
    pullback.lift (q ≫ l) t (by rw [Category.assoc]; exact hR.w.symm)
  have hj : IsPullback q j l a := by
    have hp : IsPullback (j ≫ pullback.snd s π) q π (l ≫ s) := by
      simpa only [j, pullback.lift_snd] using hR
    exact (hp.of_right (by simp [j]) (IsPullback.of_hasPullback s π).flip).flip
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj hl
  have hs := projectiveLine.smoothOfRelativeDimension ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hs
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 _
  have : Flat q := MorphismProperty.of_isPullback hR (inferInstanceAs (Flat π))
  let b' := IsOpenImmersion.lift l b.left hb
  have hb' : b' ≫ l = b.left := IsOpenImmersion.lift_fac _ _ _
  have hfb : (π ≫ b') ≫ l = fiberι σ b ≫ a := by
    rw [Category.assoc, hb', show fiberι σ b ≫ a = _ from fiberι_fst σ b]
  have hf : Set.range (fiberι σ b) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact ⟨hj.lift _ _ hfb z, congrArg (fun m : L ⟶ B ↦ m z) (hj.lift_snd _ _ hfb)⟩
  let i := IsOpenImmersion.lift j (fiberι σ b) hf
  have hi : i ≫ j = fiberι σ b := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (i ≫ j) := by rw [hi]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i j
  have hsec : (𝟙 (Spec R)) ≫ l = (l ≫ sectionι σ) ≫ a := by
    rw [Category.id_comp, Category.assoc, show sectionι σ ≫ a = _ from sectionι_fst σ,
      Category.comp_id]
  let u := hj.lift _ _ hsec
  have hu : u ≫ q = 𝟙 _ := hj.lift_fst _ _ _
  have huj : u ≫ j = l ≫ sectionι σ := hj.lift_snd _ _ _
  have : IsClosedImmersion u := u.isClosedImmersion_of_comp_eq_id hu
  refine ⟨R, l, j, i, q ≫ g, u, inferInstance, inferInstance, inferInstance, hi, ?_,
    inferInstance, ?_, ?_⟩
  · have hk : i.ker = (fiberι σ b).ker.comap j :=
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
        (IsOpenImmersion.isPullback_lift_id (fiberι σ b) j hf)
    rw [Scheme.IdealSheafData.comap_comp, hI, hk, fiber_ideal,
      ← Scheme.IdealSheafData.comap_comp b.left.ker q l, hj.w, Scheme.IdealSheafData.comap_comp]
  · refine (IsPullback.of_right ?_ huj hj).flip
    rw [hu, show sectionι σ ≫ a = _ from sectionι_fst σ]
    exact IsPullback.id_horiz l
  · have : IsIso q.appTop := by
      rw [← hR.flip.isoPullback_hom_fst, Scheme.Hom.comp_appTop]
      have : IsIso (pullback.fst (l ≫ s) π).appTop := threefoldSource_isIso_app (l ≫ s) ⊤
      infer_instance
    have : IsIso (q.appTop ≫ u.appTop) := by
      rw [← Scheme.Hom.comp_appTop, hu, Scheme.Hom.id_appTop]
      infer_instance
    exact IsIso.of_isIso_comp_left q.appTop _

/-- All positive cohomology of the unit vanishes on each affine-base product chart. -/
theorem chart_acyclic (R : CommRingCat.{0}) (n : ℕ) :
    Subsingleton (Cohomology (unitSheaf (projectiveLine R)) (n + 1)) := by
  let e := (cohomologyFunctor (projectiveLine R) (n + 1)).mapIso
    (Proj.unitIsoTwistingSheafZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)))
  have : Subsingleton ↑((cohomologyFunctor (projectiveLine R) (n + 1)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 0)) :=
    (Pi.basisFun R (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := 0) (by simp) (Nat.succ_pos n)
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- In both mixed directions starting at the fiber the only positive group
is the one-dimensional Ext in degree two. -/
theorem fiber_mixed_ranks :
    letI := schemeGroundFieldLinear x
    CoherentDerived.PositiveExtRanks ℂ (fiberModule σ b) (unitSheaf B) 0 1 0 ∧
    CoherentDerived.PositiveExtRanks ℂ (fiberModule σ b) (sectionModule σ) 0 1 0 := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨R, l, j, i, g, u, hj, hi, hg, he, hI, hu, hcart, happ⟩ := mixed_chart σ b
  have : CompactSpace (projectiveLine R) :=
    QuasiCompact.compactSpace_of_compactSpace
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R))
  have : (projectiveLine R).IsSeparated :=
    ⟨by rw [← terminal.comp_from j, ← terminal.comp_from x]; infer_instance⟩
  constructor
  · refine mixed_of_chart j x (fiberι σ b) (fiberι_over σ b) i he g hI
      (unitSheaf B) (unitSheaf (projectiveLine R)) (Scheme.Modules.restrictUnitIso j)
      (𝟙 _) ?_ (chart_acyclic R 0) (chart_acyclic R)
    simp only [Category.comp_id]
    exact ⟨fun _ _ h ↦ h, fun w ↦ ⟨w, rfl⟩⟩
  · exact mixed_of_chart j x (fiberι σ b) (fiberι_over σ b) i he g hI
      (sectionModule σ) (pushUnit u) (restrict_pushUnit j hcart) (CoherentDerived.restrictClosed u)
      (restrict_bijective u (ConcreteCategory.bijective_of_isIso _))
      (chart_acyclic R 0) (affine_section_acyclic u)

local instance (Y : Scheme.{0}) : HasDerivedCategory Y.Modules :=
  HasDerivedCategory.standard Y.Modules

variable [IsIntegral (threefoldSurface σ)]

/-- For these two coefficient sheaves all Ext groups away from degree two
actually vanish. Finite dimensionality in low degrees is part of the proof. -/
theorem mixed_vanishing {X : Scheme.{0}} [Linear ℂ X.Modules] {P Q : X.Modules}
    (h : CoherentDerived.PositiveExtRanks ℂ P Q 0 1 0) [Subsingleton (P ⟶ Q)]
    (n : ℕ) (hn : n ≠ 2) : Subsingleton (Ext.{1} P Q n) := by
  match n with
  | 0 => exact Ext.homEquiv₀.injective.subsingleton
  | 1 =>
    have := h.finite 1 (by decide)
    exact (Module.finrank_eq_zero_iff_of_free ℂ _).mp h.one
  | 2 => exact False.elim (hn rfl)
  | 3 =>
    have := h.finite 3 (by decide)
    exact (Module.finrank_eq_zero_iff_of_free ℂ _).mp h.three
  | n + 4 => exact h.above _ (by omega)

/-- On the original product the two mixed groups vanish away from degree two. -/
theorem fiber_mixed_vanishing (n : ℕ) (hn : n ≠ 2) :
    Subsingleton (Ext.{1} (fiberModule σ b) (unitSheaf B) n) ∧
    Subsingleton (Ext.{1} (fiberModule σ b) (sectionModule σ) n) := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨hO,hH⟩ := fiber_mixed_ranks σ b
  have := fiber_section_zero σ b
  have := fiber_structure_zero σ b
  exact ⟨mixed_vanishing hO n hn, mixed_vanishing hH n hn⟩

/-- The mixed Ext dimensions, including the ordinary Hom term. -/
theorem fiber_mixed_dimensions (n : ℕ) :
    letI := schemeGroundFieldLinear x
    Module.finrank ℂ (Ext.{1} (fiberModule σ b) (unitSheaf B) n) = (if n = 2 then 1 else 0) ∧
    Module.finrank ℂ (Ext.{1} (fiberModule σ b) (sectionModule σ) n) = (if n = 2 then 1 else 0) := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨hO,hH⟩ := fiber_mixed_ranks σ b
  by_cases h : n = 2
  · subst n
    exact ⟨hO.two, hH.two⟩
  obtain ⟨hvO,hvH⟩ := fiber_mixed_vanishing σ b n h
  rw [ite_eq_right h]
  exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩

/-- Both Euler pairings starting at the fiber have value one. -/
theorem fiber_mixed_euler :
    letI := schemeGroundFieldLinear x
    homEuler ℂ (fiber σ b) (structureObj σ) = 1 ∧
    homEuler ℂ (fiber σ b) (sectionObj σ) = 1 := by
  let _ := schemeGroundFieldLinear x
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian x
  have := fiber_section_zero σ b
  have := fiber_structure_zero σ b
  obtain ⟨hO,hH⟩ := fiber_mixed_ranks σ b
  refine ⟨(CoherentDerived.homEuler_of_positiveExtRanks ℂ (fiberModule σ b)
      (unitSheaf B) hO).trans ?_,
    (CoherentDerived.homEuler_of_positiveExtRanks ℂ (fiberModule σ b)
      (sectionModule σ) hH).trans ?_⟩
  all_goals norm_num [Module.finrank_zero_of_subsingleton]

end DKInequality.ThreefoldDerived