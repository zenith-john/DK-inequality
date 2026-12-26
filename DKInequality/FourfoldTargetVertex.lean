module

public import DKInequality.FourfoldVertexPlane
public import DKInequality.FourfoldComponentExceptional
public import DKInequality.FourfoldRulingKTheory
import TauCeti.AlgebraicGeometry.Geometrically.Integral

/-! The target fiber over the chosen vertex and its projective-line ruling. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open scoped MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}
  (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
  (b : Spec (.of k) ⟶ A) (hab : b ≫ a = 𝟙 _) (h : vertexIdeal f ≤ b.ker)

/-- The image direction is free at a vertex. -/
def imageLineLift : Proj (projectiveGrading k 1) ⟶ imageIncidence a f :=
  (rationalProjectiveSpaceProductIso b hab 1).inv ≫ imageIncidenceVertexLift a b f h

theorem imageLineLift_cartesian :
    IsPullback (imageLineLift a f b hab h) (projectiveSpaceMap k 1) (imageIncidenceToBase a f) b := by
  let e := rationalProjectiveSpaceProductIso b hab 1
  refine (imageIncidenceVertex_cartesian a b f h).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · change _ ≫ 𝟙 _ = e.hom ≫ e.inv ≫ _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · change _ ≫ 𝟙 _ = incidenceProjectiveProjection (b ≫ a) 1 ≫ projectiveSpaceMap k 1
    rw [Category.comp_id]
    let p := incidenceBaseProjection (b ≫ a) 1
    calc
      p = p ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = p ≫ b ≫ a := congrArg (fun v ↦ p ≫ v) hab.symm
      _ = _ := pullback.condition


namespace AbelianFourfoldModel
local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "P₁" => Proj (projectiveGrading ℂ 1)
attribute [local instance] proper_base_for_plane
variable (B : AbelianFourfoldModel)

/-- The map to the abelian sixfold from the selected image component. -/
abbrev imageToBase : B.Z.scheme ⟶ fourfoldAbelianBase.toScheme :=
  (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι ≫ imageIncidenceToBase a₆ B.f

abbrev fullLine : P₁ ⟶ imageIncidence a₆ B.f :=
  imageLineLift a₆ B.f B.vertexPoint B.vertexPoint_over B.vertexIdeal_le_vertexPoint_ker

theorem fullLine_cartesian :
    IsPullback B.fullLine (projectiveSpaceMap ℂ 1) (imageIncidenceToBase a₆ B.f) B.vertexPoint :=
  imageLineLift_cartesian _ _ _ _ _

theorem fullLine_range :
    Set.range B.fullLine ⊆ Set.range (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change imageIncidenceToBase a₆ B.f (B.fullLine x) ∈ B.V
  rw [← Scheme.Hom.comp_apply, B.fullLine_cartesian.w, Scheme.Hom.comp_apply,
    B.vertexPoint_apply]
  exact B.mem

/-- The entire projective line at the chosen vertex lies in the selected component. -/
def vertexLine : P₁ ⟶ B.Z.scheme :=
  IsOpenImmersion.lift (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι B.fullLine B.fullLine_range

theorem vertexLine_to_image :
    B.vertexLine ≫ (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι =
      imageLineLift a₆ B.f B.vertexPoint B.vertexPoint_over B.vertexIdeal_le_vertexPoint_ker :=
  IsOpenImmersion.lift_fac ..

/-- Scheme-theoretic fiber over the complex point, with the specified maps. -/
theorem vertexLine_cartesian :
    IsPullback B.vertexLine (projectiveSpaceMap ℂ 1) B.imageToBase B.vertexPoint := by
  have hu : IsPullback B.vertexLine (𝟙 _) (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι B.fullLine :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp]; exact B.vertexLine_to_image⟩
  simpa only [Category.id_comp] using hu.paste_vert B.fullLine_cartesian

instance : IsClosedImmersion B.vertexLine :=
  MorphismProperty.of_isPullback B.vertexLine_cartesian.flip
    (inferInstance : IsClosedImmersion B.vertexPoint)


theorem vertexLine_in_center : B.I ≤ B.vertexLine.ker := by
  let i := (imageIncidenceToBase a₆ B.f ⁻¹ᵁ B.V).ι
  change (centerIdeal a₆ B.f).comap i ≤ _
  rw [← map_bot, le_map_iff_comap_le, ← comap_comp]
  rw [show B.vertexLine ≫ i = B.fullLine from B.vertexLine_to_image]
  rw [fullLine, imageLineLift, comap_comp]
  have h := centerIdeal_le_ker_of_vertex a₆ B.vertexPoint B.f B.vertexIdeal_le_vertexPoint_ker
  rw [← map_bot, le_map_iff_comap_le, le_bot_iff] at h
  rw [h, comap_bot]

def centerLine : P₁ ⟶ B.I.subscheme :=
  IsClosedImmersion.lift B.I.subschemeι B.vertexLine (by
    rw [ker_subschemeι]
    exact B.vertexLine_in_center)

theorem centerLine_comp : B.centerLine ≫ B.I.subschemeι = B.vertexLine :=
  IsClosedImmersion.lift_fac ..

abbrev targetToBase := B.π ≫ B.imageToBase
abbrev vertexSurface := pullback (exceptionalProjection B.I) B.centerLine
abbrev ruling : B.vertexSurface ⟶ P₁ := pullback.snd (exceptionalProjection B.I) B.centerLine
abbrev vertexSurfaceι : B.vertexSurface ⟶ B.Y.scheme :=
  pullback.fst (exceptionalProjection B.I) B.centerLine ≫ B.D.subschemeι

theorem vertexSurface_cartesian :
    IsPullback B.vertexSurfaceι B.ruling B.π B.vertexLine := by
  have h := (IsPullback.of_hasPullback (exceptionalProjection B.I) B.centerLine).paste_horiz
    (flag_subscheme_pullback B.I B.π)
  rw [B.centerLine_comp] at h
  exact h

theorem vertexSurface_fiber :
    IsPullback B.vertexSurfaceι (B.ruling ≫ projectiveSpaceMap ℂ 1) B.targetToBase B.vertexPoint :=
  B.vertexSurface_cartesian.paste_vert B.vertexLine_cartesian

instance : IsClosedImmersion B.vertexSurfaceι :=
  MorphismProperty.of_isPullback B.vertexSurface_cartesian.flip inferInstance

instance ruling_dimension : SmoothOfRelativeDimension 1 B.ruling := by
  have : SmoothOfRelativeDimension 1 (exceptionalProjection B.I) :=
    (B.general.component_image_geometry a₆ B.V).2.1
  unfold ruling
  infer_instance

instance ruling_integral : GeometricallyIntegral B.ruling := by
  have : GeometricallyIntegral (exceptionalProjection B.I) :=
    (B.general.component_image_geometry a₆ B.V).2.2
  unfold ruling
  infer_instance

instance vertexSurface_integral : IsIntegral B.vertexSurface := by
  have : IsLocallyNoetherian (P₁) := LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceMap ℂ 1)
  have := SmoothOfRelativeDimension.smooth 1 B.ruling
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian B.ruling

theorem vertexSurface_dimension :
    SmoothOfRelativeDimension 2 (B.ruling ≫ projectiveSpaceMap ℂ 1) := by
  have : SmoothOfRelativeDimension 1 (projectiveSpaceMap ℂ 1) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ 1
  change SmoothOfRelativeDimension (1 + 1) _
  infer_instance

/-- The same square expressed using the intrinsic residue field of the chosen point. -/
theorem vertexSurface_residue_cartesian :
    IsPullback B.vertexSurfaceι ((B.ruling ≫ projectiveSpaceMap ℂ 1) ≫
      Spec.map (residueFieldIsoBase a₆ B.vertexBasePoint B.vertexBasePoint_closed).hom)
      B.targetToBase (fourfoldAbelianBase.toScheme.fromSpecResidueField B.vertexBasePoint) := by
  let e := asIso (Spec.map (residueFieldIsoBase a₆ B.vertexBasePoint B.vertexBasePoint_closed).hom)
  exact B.vertexSurface_fiber.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by simp) (Category.comp_id _)

/-- Identification with Mathlib's intrinsic scheme-theoretic fiber. -/
def vertexSurfaceFiberIso : B.vertexSurface ≅ B.targetToBase.fiber B.vertexBasePoint :=
  B.vertexSurface_residue_cartesian.isoPullback

theorem vertexSurfaceFiberIso_hom_ι :
    B.vertexSurfaceFiberIso.hom ≫ B.targetToBase.fiberι B.vertexBasePoint = B.vertexSurfaceι :=
  B.vertexSurface_residue_cartesian.isoPullback_hom_fst

theorem vertexSurface_range :
    Set.range B.vertexSurfaceι = B.targetToBase ⁻¹' {B.vertexBasePoint} := by
  rw [← B.targetToBase.range_fiberι, ← B.vertexSurfaceFiberIso_hom_ι,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr B.vertexSurfaceFiberIso.hom.surjective, Set.image_univ]

/-- Restriction of the exceptional divisor line bundle to the surface. -/
abbrev exceptionalNormalFactor : FiniteLocallyFreeSheaf B.vertexSurface :=
  (InvertibleSheaf.toFiniteLocallyFree B.vertexSurface).obj
    ((InvertibleSheaf.pullback B.vertexSurfaceι).obj B.D_effective.toInvertibleSheaf.dual)

theorem vertexSurface_even (D : FiniteLocallyFreeSheaf B.vertexSurface) :
    let H := rulingNegative B.ruling
    ∃ v : BundleK₀ B.vertexSurface,
      bundleClass (𝟙_ (FiniteLocallyFreeSheaf B.vertexSurface)) -
        bundleClass (H ⊗ H) - bundleClass D + bundleClass (D ⊗ (H ⊗ H)) = 2 • v :=
  ruling_normal_even B.ruling D

theorem vertexSurface_flag_even :
    let H := rulingNegative B.ruling
    let D := B.exceptionalNormalFactor
    ∃ v : BundleK₀ B.vertexSurface,
      bundleClass (𝟙_ (FiniteLocallyFreeSheaf B.vertexSurface)) -
        bundleClass (H ⊗ H) - bundleClass D + bundleClass (D ⊗ (H ⊗ H)) = 2 • v :=
  B.vertexSurface_even B.exceptionalNormalFactor

variable (m : ℕ)
local notation "z" => B.vertexSurfaceι ≫ B.Y.toBase
local notation "πm" => projectiveSpaceMap ℂ m

abbrev vertexSurfaceProduct := projectiveSpaceProduct (z) m
abbrev productRuling := pullback.fst (z) πm ≫ B.ruling

theorem vertexSurfaceProduct_fiber :
    IsPullback (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m)
      (pullback.fst (z) πm ≫ B.ruling ≫ projectiveSpaceMap ℂ 1)
      (pullback.fst B.Y.toBase πm ≫ B.targetToBase) B.vertexPoint :=
  (projectiveSpaceProductMap_cartesian B.Y.toBase B.vertexSurfaceι m).paste_vert
    B.vertexSurface_fiber

instance vertexSurfaceProduct_integral : IsIntegral (B.vertexSurfaceProduct m) := by
  have : SmoothOfRelativeDimension 4 B.Y.toBase := B.Y.smoothDimension
  have : Smooth B.Y.toBase := SmoothOfRelativeDimension.smooth 4 _
  have : IsLocallyNoetherian B.vertexSurface := LocallyOfFiniteType.isLocallyNoetherian (z)
  exact projectiveSpaceProduct_integral (z) m

instance productRuling_surjective : Surjective (B.productRuling m) := by
  have := projectiveSpaceMap_geometricallyIntegral ℂ m
  unfold productRuling
  infer_instance

theorem vertexSurfaceProduct_even (D : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m)) :
    let H := rulingNegative (B.productRuling m)
    ∃ v : BundleK₀ (B.vertexSurfaceProduct m),
      bundleClass (𝟙_ (FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m))) -
        bundleClass (H ⊗ H) - bundleClass D + bundleClass (D ⊗ (H ⊗ H)) = 2 • v :=
  ruling_normal_even (B.productRuling m) D

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
