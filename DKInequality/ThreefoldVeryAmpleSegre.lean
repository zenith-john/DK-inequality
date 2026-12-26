module

public import DKInequality.ThreefoldVeryAmpleFrames
import all DKInequality.Segre
import all DKInequality.ProjectiveProducts

/-! The Segre embedding pulls back the hyperplane bundle to the exterior product. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

@[expose] public section
noncomputable section
namespace DKInequality.VeryAmple

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι κ : Type}

abbrev base (ι : Type) := Proj.toSpecCoeff (grading ι)
abbrev left (ι κ : Type) := pullback.fst (base ι) (base κ)
abbrev right (ι κ : Type) := pullback.snd (base ι) (base κ)
abbrev segre (ι κ : Type) := Segre.morphism ℂ (ι := ι) (κ := κ)
abbrev rect (i : ι) (j : κ) := Segre.chartIntoProduct ℂ i j

private theorem chartMap_ratio (i : ι) (j : κ) (z : ι × κ) :
    Segre.chartAwayMap ℂ i j (polynomialProjectiveRatio ℂ (i,j) z) =
      (Algebra.TensorProduct.includeLeftRingHom (R := ℂ) (B := polynomialProjectiveChartRing ℂ j)
        (polynomialProjectiveRatio ℂ i z.1)) *
      ((Algebra.TensorProduct.includeRight (R := ℂ) (A := polynomialProjectiveChartRing ℂ i)).toRingHom
        (polynomialProjectiveRatio ℂ j z.2)) := by
  have ha : Segre.chartCoordinateMap ℂ i j (MvPolynomial.X (i, j)) = 1 := by
    simp [Segre.chartCoordinateMap]
  have hunit : (Segre.chartCoordinateMap_pivot_isUnit ℂ i j).unit = 1 :=
    Units.ext ((Segre.chartCoordinateMap_pivot_isUnit ℂ i j).unit_spec.trans ha)
  dsimp only [Segre.chartAwayMap, polynomialProjectiveRatio]
  rw [Away.lift_mk, hunit]
  simp [Segre.chartCoordinateMap, Segre.chartCoordinate, Algebra.TensorProduct.includeLeftRingHom,
    Algebra.TensorProduct.tmul_mul_tmul, polynomialProjectiveRatio]

abbrev rectangle (i : ι) (j : κ) := rect i j ''ᵁ ⊤

theorem rectangle_eq (i : ι) (j : κ) :
    rectangle i j = left ι κ ⁻¹ᵁ chart i ⊓ right ι κ ⁻¹ᵁ chart j := by
  rw [rectangle, Scheme.Hom.image_top_eq_opensRange]
  exact Segre.chartIntoProduct_range ℂ _ _

theorem rectangle_segre (i : ι) (j : κ) :
    rectangle i j = segre ι κ ⁻¹ᵁ chart (i,j) := by
  rw [rectangle, Scheme.Hom.image_top_eq_opensRange]
  exact (Segre.morphism_preimage_basicOpen ℂ _ _).symm

private theorem on_rectangle {τ : Type} (i : ι) (j : κ) (x y : τ)
    (f : Segre.product ℂ ι κ ⟶ polynomialProjective ℂ τ)
    (h : rectangle i j ≤ f ⁻¹ᵁ chart x)
    (g : polynomialProjectiveChartRing ℂ x →+* Segre.chartRing ℂ i j)
    (he : rect i j ≫ f = Spec.map (CommRingCat.ofHom g) ≫ polynomialProjectiveChartι ℂ x) :
    ((rect i j).appIso ⊤).hom (f.appLE (chart x) _ h (ratio x y)) =
      (Scheme.ΓSpecIso (.of (Segre.chartRing ℂ i j))).inv (g (polynomialProjectiveRatio ℂ x y)) := by
  rw [Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact chart_ratio x y (CommRingCat.ofHom g) _ he _

private theorem ratio_mul (i : ι) (j : κ) (z : ι × κ)
    (h : rectangle i j ≤ segre ι κ ⁻¹ᵁ chart (i,j))
    (hl : rectangle i j ≤ left ι κ ⁻¹ᵁ chart i)
    (hr : rectangle i j ≤ right ι κ ⁻¹ᵁ chart j) :
    (segre ι κ).appLE _ _ h (ratio (i,j) z) =
      (left ι κ).appLE _ _ hl (ratio i z.1) * (right ι κ).appLE _ _ hr (ratio j z.2) := by
  apply (ConcreteCategory.bijective_of_isIso ((rect i j).appIso ⊤).hom).injective
  rw [map_mul, on_rectangle i j (i,j) z _ h (Segre.chartAwayMap ℂ i j)
    (Segre.chartIntoProduct_morphism ℂ i j),
    on_rectangle i j i z.1 _ hl Algebra.TensorProduct.includeLeftRingHom
      (Segre.chartIntoProduct_fst ℂ i j),
    on_rectangle i j j z.2 _ hr (Algebra.TensorProduct.includeRight (R := ℂ)).toRingHom
      (Segre.chartIntoProduct_snd ℂ i j), chartMap_ratio, map_mul]

private theorem ratio_mul_of_le (i : ι) (j : κ) (z : ι × κ)
    (V : (Segre.product ℂ ι κ).Opens) (hV : V ≤ rectangle i j)
    (h : V ≤ segre ι κ ⁻¹ᵁ chart (i,j))
    (hl : V ≤ left ι κ ⁻¹ᵁ chart i) (hr : V ≤ right ι κ ⁻¹ᵁ chart j) :
    (segre ι κ).appLE _ _ h (ratio (i,j) z) =
      (left ι κ).appLE _ _ hl (ratio i z.1) * (right ι κ).appLE _ _ hr (ratio j z.2) := by
  have e := congrArg ((Segre.product ℂ ι κ).presheaf.map (homOfLE hV).op)
    (ratio_mul i j z (rectangle_segre i j).le ((rectangle_eq i j).le.trans inf_le_left)
      ((rectangle_eq i j).le.trans inf_le_right))
  rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_map, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at e
  exact e

/-- The projective hyperplane bundle restricts to 𝒪(1,1) under the Segre embedding. -/
theorem segre_hyper (ι κ : Type) [Fintype ι] [Fintype κ] :
    LineBundleClass.pullback (segre ι κ) (LineBundleClass.mk (hyper (ι × κ))) =
      LineBundleClass.pullback (left ι κ) (LineBundleClass.mk (hyper ι)) *
        LineBundleClass.pullback (right ι κ) (LineBundleClass.mk (hyper κ)) := by
  let L := (InvertibleSheaf.pullback (left ι κ)).obj (hyper ι)
  let M := (InvertibleSheaf.pullback (right ι κ)).obj (hyper κ)
  let t := fun z : ι × κ ↦ exteriorSection (L := L) (M := M)
    (sectionOf (left ι κ) z.1) (sectionOf (right ι κ) z.2)
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    ← LineBundleClass.mk_tensorProduct]
  refine class_eq_of_frames _ _ (sectionOf (segre ι κ)) t
    (fun z ↦ rectangle z.1 z.2) ?_ ?_ ?_ ?_
  · apply top_unique
    intro x _
    obtain ⟨z, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((polynomialProjectiveChart_cover ℂ).ge (TopologicalSpace.Opens.mem_top (segre ι κ x)))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨z, by rw [rectangle_segre]; exact hz⟩
  · rintro ⟨i,j⟩
    exact (rectangle_segre i j).le.trans (sectionOf_locus (segre ι κ) (i,j)).ge
  · rintro ⟨i,j⟩
    apply le_of_eq
    refine (rectangle_eq i j).trans ?_
    rw [← sectionOf_locus, ← sectionOf_locus]
    exact (nonvanishingLocus_tensorSectionOn (L := L) (M := M)
      (sectionOf (left ι κ) i) (sectionOf (right ι κ) j)).symm
  · rintro ⟨i,j⟩ V hV
    have h := hV.trans (rectangle_segre i j).le
    have hl := hV.trans ((rectangle_eq i j).le.trans inf_le_left)
    have hr := hV.trans ((rectangle_eq i j).le.trans inf_le_right)
    refine ⟨fun z ↦ (segre ι κ).appLE _ _ h (ratio (i,j) z), fun z ↦
      ⟨sectionOf_ratio _ _ _ _ h, ?_⟩⟩
    dsimp only
    rw [ratio_mul_of_le i j z V hV h hl hr]
    exact exteriorSection_ratio (L := L) (M := M) _ _ _ _ V _ _
      (sectionOf_ratio _ _ _ _ hl) (sectionOf_ratio _ _ _ _ hr)


/-- Very ampleness in a specified family of homogeneous coordinates. -/
def Embedded (A : AbelianVariety ℂ) (L : InvertibleSheaf A.toScheme) (ι : Type) : Prop :=
  ∃ f : A.toScheme ⟶ polynomialProjective ℂ ι,
    IsClosedImmersion f ∧ f ≫ base ι = A.toOver.hom ∧
      LineBundleClass.pullback f (LineBundleClass.mk (hyper ι)) = LineBundleClass.mk L

open scoped MonoidalCategory in
theorem Embedded.prod {A B : AbelianVariety ℂ} {L : InvertibleSheaf A.toScheme}
    {M : InvertibleSheaf B.toScheme} [Fintype ι] [Fintype κ]
    (hL : Embedded A L ι) (hM : Embedded B M κ) :
    Embedded (A.prod B) (prodHyperplane A B L M) (ι × κ) := by
  obtain ⟨i,hi,hiS,hiL⟩ := hL
  obtain ⟨j,hj,hjS,hjM⟩ := hM
  let e := (eqToIso (AbelianVariety.prod_toScheme A B)).hom
  let g := pullback.map A.toOver.hom B.toOver.hom (base ι) (base κ) i j (𝟙 _)
    ((Category.comp_id _).trans hiS.symm) ((Category.comp_id _).trans hjS.symm)
  have he : IsIso e := by dsimp [e]; infer_instance
  have hg : IsClosedImmersion g := closedImmersion_productMap _ _ _ _ _ _ hiS hjS
  have hl : g ≫ left ι κ = pullback.fst _ _ ≫ i := pullback.lift_fst _ _ _
  have hr : g ≫ right ι κ = pullback.snd _ _ ≫ j := pullback.lift_snd _ _ _
  refine ⟨e ≫ g ≫ segre ι κ, inferInstance, ?_, ?_⟩
  · have h : segre ι κ ≫ base (ι × κ) = left ι κ ≫ base ι := Segre.morphism_over ℂ
    rw [Category.assoc, Category.assoc, h, ← Category.assoc g, hl, Category.assoc, hiS]
    change e ≫ (A.toOver ⊗ B.toOver).hom = (A.prod B).toOver.hom
    have hw := Over.w (eqToHom (AbelianVariety.prod_toOver A B))
    rw [Over.eqToHom_left] at hw
    exact hw
  · rw [← Category.assoc, ← LineBundleClass.pullback_comp, segre_hyper,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      Category.assoc, Category.assoc, hl, hr, ← Category.assoc, ← Category.assoc,
      ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp _ j, hiL, hjM,
      LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct]
    rfl

end DKInequality.VeryAmple
