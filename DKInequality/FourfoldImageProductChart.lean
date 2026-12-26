module

public import DKInequality.FourfoldPivotGlobal
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Restrict
import Mathlib.Tactic.FinCases

/-! The first polynomial chart of the image-line incidence ambient scheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable (k : Type) [Field k]

theorem projectiveHomogeneousCoordinate_eq_coord (i : Fin 2) :
    (projectiveHomogeneousCoordinate k 1 i).val = projectiveLine.coord k i := by
  change SymmetricAlgebra.ι k (Fin 2 → k) (Pi.basisFun k (Fin 2) i) = _
  rw [Pi.basisFun_apply]
  fin_cases i <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord k 0]

/-- Polynomial coordinates on the first chart of the projective line used by the
image-line incidence scheme. -/
def firstLineChartFromPolynomial :
    Spec (CommRingCat.of (MvPolynomial Unit k)) ⟶ Proj (projectiveGrading k 1) :=
  Spec.map (MvPolynomial.uniqueAlgEquiv k Unit).symm.toRingEquiv.toCommRingCatIso.hom ≫
    projectiveLine.polynomialChartι k 0

instance : IsOpenImmersion (firstLineChartFromPolynomial k) := by
  unfold firstLineChartFromPolynomial
  change IsOpenImmersion (Spec.map
    (MvPolynomial.uniqueAlgEquiv k Unit).symm.toRingEquiv.toCommRingCatIso.hom ≫
      projectiveLine.polynomialChartι k 0)
  infer_instance

theorem firstLineChartFromPolynomial_over :
    firstLineChartFromPolynomial k ≫ projectiveSpaceMap k 1 =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial Unit k)) := by
  rw [firstLineChartFromPolynomial, Category.assoc]
  change Spec.map _ ≫ (projectiveLine.polynomialChartι k 0 ≫
    (projectiveLine k ↘ Spec (.of k))) = _
  rw [projectiveLine.polynomialChartι_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ (MvPolynomial.uniqueAlgEquiv k Unit).symm.commutes r

theorem firstLineChartFromPolynomial_range :
    (firstLineChartFromPolynomial k).opensRange = (firstProjectiveChart k 1).val := by
  unfold firstLineChartFromPolynomial
  rw [Scheme.Hom.opensRange_comp_of_isIso, projectiveLine.opensRange_polynomialChartι]
  exact congrArg (Proj.basicOpen (projectiveGrading k 1))
    (projectiveHomogeneousCoordinate_eq_coord k 0).symm

theorem firstLineChart_image_awayι_top :
    projectiveLine.awayι k 0 ''ᵁ ⊤ = (firstProjectiveChart k 1).val := by
  rw [projectiveLine.image_awayι_top]
  exact congrArg (Proj.basicOpen (projectiveGrading k 1))
    (projectiveHomogeneousCoordinate_eq_coord k 0).symm

set_option backward.isDefEq.respectTransparency false in
/-- The first coordinate ratio evaluates to the indeterminate in the pinned
projective-line dehomogenization chart. -/
theorem firstLineChart_ratio_one :
    projectiveLine.chartSectionsEquiv k 0
      ((Proj (projectiveGrading k 1)).presheaf.map (eqToHom (firstLineChart_image_awayι_top k)).op
        (projectiveCoordinateRatio k 1 1)) = Polynomial.X := by
  let g : projectiveGrading k 1 1 :=
    ⟨projectiveLine.coord k 0, projectiveLine.coord_mem k 0⟩
  let r : projectiveGrading k 1 1 :=
    ⟨projectiveLine.coord k 1, projectiveLine.coord_mem k 1⟩
  have hg : projectiveHomogeneousCoordinate k 1 0 = g :=
    Subtype.ext (projectiveHomogeneousCoordinate_eq_coord k 0)
  have hr : projectiveHomogeneousCoordinate k 1 1 = r :=
    Subtype.ext (projectiveHomogeneousCoordinate_eq_coord k 1)
  let hd := congrArg (fun z : projectiveGrading k 1 1 ↦
    Proj.basicOpen (projectiveGrading k 1) z.val) hg
  have h := homogeneousCoordinateRatio_congr k 1 hg hr
  change (Proj (projectiveGrading k 1)).presheaf.map (eqToHom hd).op
    (homogeneousCoordinateRatio k 1 g r) = projectiveCoordinateRatio k 1 1 at h
  rw [← h]
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have hEq : (eqToHom hd).op ≫ (eqToHom (firstLineChart_image_awayι_top k)).op =
      (eqToHom (projectiveLine.image_awayι_top k 0)).op := Subsingleton.elim _ _
  rw [hEq]
  change projectiveLine.chartSectionsEquiv k 0
    ((Proj (projectiveGrading k 1)).presheaf.map (eqToHom (projectiveLine.image_awayι_top k 0)).op
      (Proj.awayToSection _ (projectiveLine.coord k 0)
        (HomogeneousLocalization.Away.mk _ (projectiveLine.coord_mem k 0) 1
          (projectiveLine.coord k 1) (by exact projectiveLine.coord_mem k 1)))) = _
  erw [projectiveLine.chartSectionsEquiv_awayToSection]
  apply (projectiveLine.awayEquivPolynomial k 0).symm.injective
  rw [AlgEquiv.symm_apply_apply, projectiveLine.awayEquivPolynomial_symm_X]
  rfl

theorem firstLineChartFromPolynomial_top :
    (⊤ : (Spec (CommRingCat.of (MvPolynomial Unit k))).Opens) ≤
      firstLineChartFromPolynomial k ⁻¹ᵁ (firstProjectiveChart k 1).val := by
  have hr := (firstLineChartFromPolynomial k).preimage_opensRange
  rw [firstLineChartFromPolynomial_range] at hr
  exact hr.ge

set_option backward.isDefEq.respectTransparency false in
/-- The ratio x₁/x₀ pulls back to X under the first polynomial chart. -/
theorem firstLineChartFromPolynomial_ratio_one :
    (Scheme.ΓSpecIso (.of (MvPolynomial Unit k))).hom
      ((firstLineChartFromPolynomial k).appLE (firstProjectiveChart k 1).val ⊤
        (firstLineChartFromPolynomial_top k) (projectiveCoordinateRatio k 1 1)) = MvPolynomial.X () := by
  let g := projectiveLine.awayι k 0
  let e := (MvPolynomial.uniqueAlgEquiv k Unit).symm.toRingEquiv.toCommRingCatIso.hom
  let d := (projectiveLine.awayEquivPolynomial k 0).toRingEquiv.toCommRingCatIso.hom
  let p := Spec.map (d ≫ e)
  let C := (firstProjectiveChart k 1).val
  let ratio := projectiveCoordinateRatio k 1 1
  have hg : (⊤ : (Spec (.of (HomogeneousLocalization.Away (projectiveGrading k 1)
      (projectiveLine.coord k 0)))).Opens) ≤ g ⁻¹ᵁ C := by
    have hh := g.preimage_opensRange
    change (g ⁻¹ᵁ g.opensRange) = ⊤ at hh
    have he : g.opensRange = C :=
      (Scheme.Hom.image_top_eq_opensRange g).symm.trans (firstLineChart_image_awayι_top k)
    rw [he] at hh
    exact hh.ge
  have ht : (⊤ : (Spec (.of (MvPolynomial Unit k))).Opens) ≤ p ⁻¹ᵁ ⊤ := by simp
  have hpg : p ≫ g = firstLineChartFromPolynomial k := by
    rw [firstLineChartFromPolynomial, projectiveLine.polynomialChartι_def]
    change Spec.map (d ≫ e) ≫ g = Spec.map e ≫ Spec.map d ≫ g
    rw [Spec.map_comp, Category.assoc]
  have hcomp := (Scheme.Hom.appLE_comp_appLE p g C ⊤ ⊤ hg ht).trans
    ((p ≫ g).congr_appLE hpg C ⊤ _ (firstLineChartFromPolynomial_top k))
  rw [← hcomp, CommRingCat.comp_apply]
  have haway : g.appLE C ⊤ hg ratio =
      (g.appIso ⊤).hom ((Proj (projectiveGrading k 1)).presheaf.map
        (eqToHom (firstLineChart_image_awayι_top k)).op ratio) := by
    have hh := congrArg (fun F ↦ F ratio) (g.map_appLE' hg (firstLineChart_image_awayι_top k))
    rw [Scheme.Hom.appIso_hom']
    exact hh.symm
  let z := g.appLE C ⊤ hg ratio
  rw [show p.appLE ⊤ ⊤ ht = p.appTop from Scheme.Hom.appLE_eq_app _]
  change (Scheme.ΓSpecIso (.of (MvPolynomial Unit k))).hom (p.appTop z) = _
  have hn := congrArg (fun F ↦ F ((Scheme.ΓSpecIso _).hom z))
    (Scheme.ΓSpecIso_inv_naturality (d ≫ e))
  change (Scheme.ΓSpecIso (.of (MvPolynomial Unit k))).inv ((d ≫ e) ((Scheme.ΓSpecIso _).hom z)) =
    p.appTop ((Scheme.ΓSpecIso _).inv ((Scheme.ΓSpecIso _).hom z)) at hn
  rw [Iso.hom_inv_id_apply] at hn
  rw [← hn, Iso.inv_hom_id_apply]
  change (d ≫ e) ((Scheme.ΓSpecIso _).hom (g.appLE C ⊤ hg ratio)) = _
  rw [haway]
  erw [CommRingCat.comp_apply, ← projectiveLine.chartSectionsEquiv_apply]
  change (MvPolynomial.uniqueAlgEquiv k Unit).symm
    (projectiveLine.chartSectionsEquiv k 0
      ((Proj (projectiveGrading k 1)).presheaf.map (eqToHom (firstLineChart_image_awayι_top k)).op ratio)) = _
  rw [firstLineChart_ratio_one]
  apply (MvPolynomial.uniqueAlgEquiv k Unit).injective
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]

abbrev firstLineChart (k : Type) [Field k] := (firstProjectiveChart k 1).val.toScheme

def firstLineChartSpecIso :
    Spec (CommRingCat.of (MvPolynomial Unit k)) ≅ firstLineChart k :=
  IsOpenImmersion.isoOfRangeEq (firstLineChartFromPolynomial k)
    (firstProjectiveChart k 1).val.ι
    (congrArg SetLike.coe
      ((firstLineChartFromPolynomial_range k).trans (Scheme.Opens.opensRange_ι _).symm))

theorem firstLineChartSpecIso_over :
    (firstLineChartSpecIso k).hom ≫ (firstProjectiveChart k 1).val.ι ≫ projectiveSpaceMap k 1 =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial Unit k)) := by
  erw [← Category.assoc, firstLineChartSpecIso, IsOpenImmersion.isoOfRangeEq_hom_fac]
  exact firstLineChartFromPolynomial_over k

def firstLineChartAffineIso : 𝔸(Unit; Spec (.of k)) ≅ firstLineChart k :=
  AffineSpace.SpecIso Unit (.of k) ≪≫ firstLineChartSpecIso k

theorem firstLineChartAffineIso_over :
    (firstLineChartAffineIso k).hom ≫ (firstProjectiveChart k 1).val.ι ≫ projectiveSpaceMap k 1 =
      (𝔸(Unit; Spec (.of k)) ↘ Spec (.of k)) := by
  rw [firstLineChartAffineIso, Iso.trans_hom, Category.assoc,
    firstLineChartSpecIso_over, ← AffineSpace.SpecIso_inv_over (n := Unit) (.of k),
    Iso.hom_inv_id_assoc]

variable {A : Scheme.{0}} (a : A ⟶ Spec (.of k))

/-- The product of a base affine open and the first projective-line chart. -/
abbrev firstImageProduct (V : A.affineOpens) :=
  pullback (V.val.ι ≫ a) ((firstProjectiveChart k 1).val.ι ≫ projectiveSpaceMap k 1)

/-- Over any affine base open the product with the first projective-line chart
is a relative affine line. -/
def firstImageProductAffineIso (V : A.affineOpens) :
    𝔸(Unit; V.val.toScheme) ≅ firstImageProduct k a V := by
  let e := firstLineChartAffineIso k
  let f := V.val.ι ≫ a
  let g := (firstProjectiveChart k 1).val.ι ≫ projectiveSpaceMap k 1
  have h : IsPullback (AffineSpace.map Unit f ≫ e.hom)
      (𝔸(Unit; V.val.toScheme) ↘ V.val.toScheme) g f :=
    (AffineSpace.isPullback_map (n := Unit) f).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa [e, g] using (firstLineChartAffineIso_over k).symm) (by simp)
  exact h.flip.isoPullback

/-- The coordinate ring of the product chart is a polynomial ring over the
coordinate ring of the specified base affine open. -/
def firstImageProductSpecIso (V : A.affineOpens) :
    firstImageProduct k a V ≅ Spec (CommRingCat.of (MvPolynomial Unit Γ(A, V))) := by
  let e := V.property.isoSpec
  let h := AffineSpace.map Unit e.hom
  have : IsIso h := by
    refine ⟨⟨AffineSpace.map Unit e.inv, ?_, ?_⟩⟩ <;>
      simp [h, ← AffineSpace.map_comp]
  exact (firstImageProductAffineIso k a V).symm ≪≫ asIso h ≪≫ AffineSpace.SpecIso Unit _

def firstImageProductι (V : A.affineOpens) :
    firstImageProduct k a V ⟶ projectiveSpaceProduct a 1 :=
  pullback.map _ _ _ _ V.val.ι (firstProjectiveChart k 1).val.ι (𝟙 _) (by simp) (by simp)

instance (V : A.affineOpens) : IsOpenImmersion (firstImageProductι k a V) := by
  rw [firstImageProductι, pullback_map_eq_pullbackFstFstIso_inv]
  infer_instance

/-- The first product chart is precisely the intersection of the inverse
images of the chosen base affine open and the first projective coordinate open. -/
theorem firstImageProductι_range (V : A.affineOpens) :
    (firstImageProductι k a V).opensRange =
      incidenceBaseProjection a 1 ⁻¹ᵁ V.val ⊓
        incidenceProjectiveProjection a 1 ⁻¹ᵁ (firstProjectiveChart k 1).val := by
  apply TopologicalSpace.Opens.ext
  change Set.range (firstImageProductι k a V) = _
  rw [firstImageProductι, Scheme.Pullback.range_map, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  rfl

/-- The affine product chart as an affine open of the incidence ambient scheme. -/
def firstImageAmbientChart (V : A.affineOpens) : (projectiveSpaceProduct a 1).affineOpens := by
  have : IsAffine (firstImageProduct k a V) :=
    IsAffine.of_isIso (firstImageProductSpecIso k a V).hom
  exact ⟨(firstImageProductι k a V).opensRange, isAffineOpen_opensRange _⟩

/-- The ring of functions on the actual affine open is a polynomial ring over
the chosen base affine open. -/
def firstImageAmbientChartRingIso (V : A.affineOpens) :
    Γ(projectiveSpaceProduct a 1, firstImageAmbientChart k a V) ≃+* MvPolynomial Unit Γ(A, V) := by
  have h : (firstImageProductι k a V) ''ᵁ ⊤ = (firstImageAmbientChart k a V).val :=
    Scheme.Hom.image_top_eq_opensRange _
  exact (((projectiveSpaceProduct a 1).presheaf.mapIso (eqToIso h).op) ≪≫
      (firstImageProductι k a V).appIso ⊤ ≪≫
      Scheme.Γ.mapIso (firstImageProductSpecIso k a V).symm.op ≪≫ Scheme.ΓSpecIso _)
    |>.commRingCatIsoToRingEquiv

theorem firstImageProductAffineIso_fst (V : A.affineOpens) :
    (firstImageProductAffineIso k a V).hom ≫ pullback.fst _ _ =
      (𝔸(Unit; V.val.toScheme) ↘ V.val.toScheme) := by
  simp [firstImageProductAffineIso]

theorem firstImageProductAffineIso_snd (V : A.affineOpens) :
    (firstImageProductAffineIso k a V).hom ≫ pullback.snd _ _ =
      AffineSpace.map Unit (V.val.ι ≫ a) ≫ (firstLineChartAffineIso k).hom := by
  simp [firstImageProductAffineIso]

theorem firstImageProductSpecIso_inv_fst (V : A.affineOpens) :
    (firstImageProductSpecIso k a V).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(A, V) →+* MvPolynomial Unit Γ(A, V))) ≫
        V.property.isoSpec.inv := by
  let e := V.property.isoSpec
  let h := AffineSpace.map Unit e.hom
  have : IsIso h := by
    refine ⟨⟨AffineSpace.map Unit e.inv, ?_, ?_⟩⟩ <;> simp [h, ← AffineSpace.map_comp]
  have hi : inv h = AffineSpace.map Unit e.inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    simp [h, ← AffineSpace.map_comp]
  change (((firstImageProductAffineIso k a V).symm ≪≫ asIso h ≪≫
      AffineSpace.SpecIso Unit _).inv ≫ pullback.fst _ _) = _
  simp only [Iso.trans_inv, Iso.symm_inv,
    asIso_inv, Category.assoc, firstImageProductAffineIso_fst]
  rw [hi, AffineSpace.map_over, ← Category.assoc, AffineSpace.SpecIso_inv_over]

/-- Polynomial coordinates parametrizing the actual affine open of the
projective product. -/
def firstImageAmbientChartFromSpec (V : A.affineOpens) :
    Spec (CommRingCat.of (MvPolynomial Unit Γ(A, V))) ⟶ projectiveSpaceProduct a 1 :=
  (firstImageProductSpecIso k a V).inv ≫ firstImageProductι k a V

theorem firstImageAmbientChartFromSpec_to_base (V : A.affineOpens) :
    firstImageAmbientChartFromSpec k a V ≫ incidenceBaseProjection a 1 =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(A, V) →+* MvPolynomial Unit Γ(A, V))) ≫
        V.property.fromSpec := by
  have h : firstImageProductι k a V ≫ incidenceBaseProjection a 1 =
      pullback.fst _ _ ≫ V.val.ι := by
    simp [firstImageProductι, incidenceBaseProjection]
  rw [firstImageAmbientChartFromSpec, Category.assoc, h, ← Category.assoc,
    firstImageProductSpecIso_inv_fst, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart's polynomial-coordinate identification is the pullback along
the polynomial parametrization, followed by the affine global-sections isomorphism. -/
theorem firstImageAmbientChartRingIso_apply (V : A.affineOpens)
    (hU : (⊤ : (Spec (CommRingCat.of (MvPolynomial Unit Γ(A, V)))).Opens) ≤
      firstImageAmbientChartFromSpec k a V ⁻¹ᵁ (firstImageAmbientChart k a V).val)
    (s : Γ(projectiveSpaceProduct a 1, firstImageAmbientChart k a V)) :
    firstImageAmbientChartRingIso k a V s =
      (Scheme.ΓSpecIso _).hom ((firstImageAmbientChartFromSpec k a V).appLE
        (firstImageAmbientChart k a V).val ⊤ hU s) := by
  let j := firstImageProductι k a V
  let e := firstImageProductSpecIso k a V
  let U := (firstImageAmbientChart k a V).val
  let eqU : j ''ᵁ ⊤ = U := Scheme.Hom.image_top_eq_opensRange _
  let hj : (⊤ : (firstImageProduct k a V).Opens) ≤ j ⁻¹ᵁ U := by
    rw [← eqU, Scheme.Hom.preimage_image_eq]
  change (Scheme.ΓSpecIso _).hom (e.inv.appTop
    ((j.appIso ⊤).hom (((projectiveSpaceProduct a 1).presheaf.map (eqToHom eqU).op) s))) = _
  have h₁ : (j.appIso ⊤).hom (((projectiveSpaceProduct a 1).presheaf.map (eqToHom eqU).op) s) =
      j.appLE U ⊤ hj s := by
    erw [Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply, Scheme.Hom.map_appLE']
  have h₂ : e.inv.appTop (j.appLE U ⊤ hj s) =
      (firstImageAmbientChartFromSpec k a V).appLE U ⊤ hU s := by
    rw [← show e.inv.appLE ⊤ ⊤ (by simp) = e.inv.appTop from Scheme.Hom.appLE_eq_app _,
      ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  rw [h₁, h₂]

theorem firstImageAmbientChart_le_base (V : A.affineOpens) :
    (firstImageAmbientChart k a V).val ≤ incidenceBaseProjection a 1 ⁻¹ᵁ V.val := by
  change (firstImageProductι k a V).opensRange ≤ _
  rw [firstImageProductι_range]
  exact inf_le_left

theorem firstImageAmbientChart_le_projective (V : A.affineOpens) :
    (firstImageAmbientChart k a V).val ≤
      incidenceProjectiveProjection a 1 ⁻¹ᵁ (firstProjectiveChart k 1).val := by
  change (firstImageProductι k a V).opensRange ≤ _
  rw [firstImageProductι_range]
  exact inf_le_right

theorem firstImageAmbientChartFromSpec_covers (V : A.affineOpens) :
    (⊤ : (Spec (CommRingCat.of (MvPolynomial Unit Γ(A, V)))).Opens) ≤
      firstImageAmbientChartFromSpec k a V ⁻¹ᵁ (firstImageAmbientChart k a V).val := by
  let j := firstImageProductι k a V
  let e := firstImageProductSpecIso k a V
  change ⊤ ≤ (e.inv ≫ j) ⁻¹ᵁ j.opensRange
  rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.preimage_image_eq, TopologicalSpace.Opens.map_top]

set_option backward.isDefEq.respectTransparency false in
/-- Under the chart-ring isomorphism, functions pulled back from the affine
base open are constant polynomials. -/
theorem firstImageAmbientChartRingIso_base (V : A.affineOpens) (r : Γ(A, V)) :
    firstImageAmbientChartRingIso k a V ((incidenceBaseProjection a 1).appLE
      V.val (firstImageAmbientChart k a V).val (firstImageAmbientChart_le_base k a V) r) =
      MvPolynomial.C r := by
  let j := firstImageAmbientChartFromSpec k a V
  let U := (firstImageAmbientChart k a V).val
  let b := incidenceBaseProjection a 1
  let c : Γ(A, V) →+* MvPolynomial Unit Γ(A, V) := MvPolynomial.C
  rw [firstImageAmbientChartRingIso_apply k a V (firstImageAmbientChartFromSpec_covers k a V)]
  have hcomp := congrArg (fun F ↦ F r)
    (Scheme.Hom.appLE_comp_appLE j b V.val U ⊤ (firstImageAmbientChart_le_base k a V)
      (firstImageAmbientChartFromSpec_covers k a V))
  rw [CommRingCat.comp_apply] at hcomp
  let g := Spec.map (CommRingCat.ofHom c)
  have hg : (⊤ : (Spec (.of (MvPolynomial Unit Γ(A, V)))).Opens) ≤ g ⁻¹ᵁ ⊤ := by simp
  have hf : (⊤ : (Spec (.of Γ(A, V))).Opens) ≤ V.property.fromSpec ⁻¹ᵁ V.val := by
    have hpre := V.property.fromSpec.preimage_opensRange
    simp only [V.property.opensRange_fromSpec] at hpre
    exact hpre.ge
  have h : V.property.fromSpec.appLE V.val ⊤ hf = (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, V.property.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rw [show (eqToHom V.property.fromSpec_preimage_self).op ≫ (homOfLE hf).op = 𝟙 _ from
      Subsingleton.elim _ _]
    simp
  have he := Scheme.Hom.appLE_comp_appLE g V.property.fromSpec V.val ⊤ ⊤ hf hg
  have hc := (j ≫ b).congr_appLE (firstImageAmbientChartFromSpec_to_base k a V) V.val ⊤
    ((firstImageAmbientChartFromSpec_covers k a V).trans
      ((TopologicalSpace.Opens.map j.base).map (homOfLE (firstImageAmbientChart_le_base k a V))).le)
    (hg.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hf)).le)
  rw [hcomp, hc, ← he]
  rw [CommRingCat.comp_apply, h, ← show (Spec.map (CommRingCat.ofHom c)).appTop =
    (Spec.map (CommRingCat.ofHom c)).appLE ⊤ ⊤ (by simp)
      from (Scheme.Hom.appLE_eq_app _).symm]
  have hn := congrArg (fun F ↦ F r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom c))
  simp only [CommRingCat.comp_apply] at hn
  exact (congrArg (Scheme.ΓSpecIso (.of (MvPolynomial Unit Γ(A, V)))).hom hn.symm).trans
    (Iso.inv_hom_id_apply _ _)

def firstImageBaseAlgebraMap (V : A.affineOpens) : k →+* Γ(A, V) :=
  (Scheme.Spec.preimage (V.property.fromSpec ≫ a)).unop.hom

theorem firstImageBaseAlgebraMap_spec (V : A.affineOpens) :
    Spec.map (CommRingCat.ofHom (firstImageBaseAlgebraMap k a V)) = V.property.fromSpec ≫ a := by
  exact Scheme.Spec.map_preimage _

theorem firstImageAmbientChartFromSpec_to_projective (V : A.affineOpens) :
    firstImageAmbientChartFromSpec k a V ≫ incidenceProjectiveProjection a 1 =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Unit) (firstImageBaseAlgebraMap k a V))) ≫
        firstLineChartFromPolynomial k := by
  let e := V.property.isoSpec
  let h := AffineSpace.map Unit e.hom
  have : IsIso h := by
    refine ⟨⟨AffineSpace.map Unit e.inv, ?_, ?_⟩⟩ <;> simp [h, ← AffineSpace.map_comp]
  have hi : inv h = AffineSpace.map Unit e.inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    simp [h, ← AffineSpace.map_comp]
  have hp : firstImageProductι k a V ≫ incidenceProjectiveProjection a 1 =
      pullback.snd _ _ ≫ (firstProjectiveChart k 1).val.ι := by
    simp [firstImageProductι, incidenceProjectiveProjection]
  rw [firstImageAmbientChartFromSpec, Category.assoc, hp, ← Category.assoc]
  change (((firstImageProductAffineIso k a V).symm ≪≫ asIso h ≪≫
      AffineSpace.SpecIso Unit _).inv ≫ pullback.snd _ _) ≫ _ = _
  simp only [Iso.trans_inv, Iso.symm_inv,
    asIso_inv, Category.assoc, firstImageProductAffineIso_snd]
  rw [hi, ← AffineSpace.map_comp_assoc]
  change (AffineSpace.SpecIso Unit _).inv ≫
      AffineSpace.map Unit (V.property.fromSpec ≫ a) ≫
        (firstLineChartAffineIso k).hom ≫ (firstProjectiveChart k 1).val.ι = _
  rw [← firstImageBaseAlgebraMap_spec k a V, AffineSpace.map_SpecMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, firstLineChartAffineIso, Iso.trans_hom,
    firstLineChartSpecIso]
  erw [Iso.inv_hom_id_assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]

set_option backward.isDefEq.respectTransparency false in
/-- Under the actual product chart-ring isomorphism the pulled-back
projective coordinate ratio is the polynomial indeterminate. -/
theorem firstImageAmbientChartRingIso_ratio_one (V : A.affineOpens) :
    firstImageAmbientChartRingIso k a V ((incidenceProjectiveProjection a 1).appLE
      (firstProjectiveChart k 1).val (firstImageAmbientChart k a V).val
      (firstImageAmbientChart_le_projective k a V) (projectiveCoordinateRatio k 1 1)) =
      MvPolynomial.X () := by
  let j := firstImageAmbientChartFromSpec k a V
  let U := (firstImageAmbientChart k a V).val
  let b := incidenceProjectiveProjection a 1
  let C := (firstProjectiveChart k 1).val
  let r := projectiveCoordinateRatio k 1 1
  let d := CommRingCat.ofHom (MvPolynomial.map (σ := Unit) (firstImageBaseAlgebraMap k a V))
  let g := Spec.map d
  let f := firstLineChartFromPolynomial k
  rw [firstImageAmbientChartRingIso_apply k a V (firstImageAmbientChartFromSpec_covers k a V)]
  have hcomp := congrArg (fun F ↦ F r)
    (Scheme.Hom.appLE_comp_appLE j b C U ⊤ (firstImageAmbientChart_le_projective k a V)
      (firstImageAmbientChartFromSpec_covers k a V))
  rw [CommRingCat.comp_apply] at hcomp
  have hg : (⊤ : (Spec (.of (MvPolynomial Unit Γ(A, V)))).Opens) ≤ g ⁻¹ᵁ ⊤ := by simp
  let hf := firstLineChartFromPolynomial_top k
  have he := Scheme.Hom.appLE_comp_appLE g f C ⊤ ⊤ hf hg
  have hc := (j ≫ b).congr_appLE (firstImageAmbientChartFromSpec_to_projective k a V) C ⊤
    ((firstImageAmbientChartFromSpec_covers k a V).trans
      ((TopologicalSpace.Opens.map j.base).map (homOfLE (firstImageAmbientChart_le_projective k a V))).le)
    (hg.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hf)).le)
  rw [hcomp, hc, ← he, CommRingCat.comp_apply,
    show g.appLE ⊤ ⊤ hg = g.appTop from Scheme.Hom.appLE_eq_app _]
  have hr : f.appLE C ⊤ hf r = (Scheme.ΓSpecIso (.of (MvPolynomial Unit k))).inv (MvPolynomial.X ()) := by
    let e := Scheme.ΓSpecIso (.of (MvPolynomial Unit k))
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom (f.appLE C ⊤ hf r) = e.hom (e.inv (MvPolynomial.X ()))
    exact (firstLineChartFromPolynomial_ratio_one k).trans (Iso.inv_hom_id_apply e _).symm
  rw [hr]
  have hn := congrArg (fun F ↦ F (MvPolynomial.X ()))
    (Scheme.ΓSpecIso_inv_naturality d)
  change (Scheme.ΓSpecIso (.of (MvPolynomial Unit Γ(A, V)))).inv (d (MvPolynomial.X ())) =
    g.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial Unit k))).inv (MvPolynomial.X ())) at hn
  rw [← hn, Iso.inv_hom_id_apply]
  exact MvPolynomial.map_X _ _

section NormalizedIncidence

variable {L : InvertibleSheaf A}

def firstImageTensorGenerator (V : A.affineOpens) (v : Γ(L.obj, V)) :
    Γ((incidenceLineBundle a L 1).obj, firstImageAmbientChart k a V) :=
  let U := (firstImageAmbientChart k a V).val
  let b := incidenceBaseProjection a 1
  let p := incidenceProjectiveProjection a 1
  let C := (firstProjectiveChart k 1).val
  let g := projectiveHomogeneousCoordinate k 1 0
  let x := b.pullbackSectionsLE L.obj V.val U (firstImageAmbientChart_le_base k a V) v
  let y := p.pullbackSectionsLE (projectiveOOne k 1).obj C U
    (firstImageAmbientChart_le_projective k a V)
    (Proj.twistingSheaf.chartGenerator 1 g.val g.property C le_rfl)
  let E := InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback b).obj L)
    ((InvertibleSheaf.pullback p).obj (projectiveOOne k 1))
  E.inv.app U (Scheme.Modules.tmulRight ((InvertibleSheaf.pullback b).obj L).obj y x)

abbrev ImageDualFrame (V : A.affineOpens) :=
  Γ(projectiveSpaceProduct a 1, firstImageAmbientChart k a V)
    ≃ₗ[Γ(projectiveSpaceProduct a 1, firstImageAmbientChart k a V)]
      Γ((InvertibleSheaf.dual (incidenceLineBundle a L 1)).obj, firstImageAmbientChart k a V)

set_option backward.isDefEq.respectTransparency false in
/-- The chart's incidence coefficient is the affine base coefficient times
one or the polynomial variable, according to the homogeneous coordinate. -/
theorem firstImageMonomial_polynomial (V : A.affineOpens) (v : Γ(L.obj, V))
    (frame : ImageDualFrame k a (L := L) V)
    (hnorm : sectionCoefficientLinear (incidenceLineBundle a L 1) (firstImageAmbientChart k a V)
      frame (firstImageTensorGenerator k a V v) = 1)
    (s : LineSection L) (r : Γ(A, V)) (hs : s.app V (1 : Γ(A, V)) = r • v)
    (i : Fin 2) :
    firstImageAmbientChartRingIso k a V (sectionCoefficient (incidenceLineBundle a L 1)
        (incidenceMonomial a 1 s i) (firstImageAmbientChart k a V) frame) =
      MvPolynomial.C r * (![1, MvPolynomial.X ()] i : MvPolynomial Unit Γ(A, V)) := by
  have h := incidenceMonomial_coefficient_of_trivialization k a 1 s i V.val
    (firstImageAmbientChart k a V) (firstImageAmbientChart_le_base k a V)
    (firstImageAmbientChart_le_projective k a V) v r hs frame hnorm
  erw [h, map_mul, firstImageAmbientChartRingIso_base]
  congr 1
  fin_cases i
  · erw [projectiveCoordinateRatio_zero, map_one, map_one]
    rfl
  · exact firstImageAmbientChartRingIso_ratio_one k a V

def PivotMatrix.baseEntry {R : Type*} [CommRing R] (M : PivotMatrix R) :
    Fin 2 → Fin 3 → R :=
  ![![(M.pivot : R), M.upperMiddle, M.upperRight], ![M.lowerLeft, M.lowerMiddle, M.lowerRight]]

/-- The actual image-incidence open is the affine determinantal pivot locus.
The inputs are a base frame, its six matrix entries with a unit in the pivot,
and a dual frame normalized on the induced tensor generator. -/
def firstImageIncidencePivotIso (V : A.affineOpens) (v : Γ(L.obj, V))
    (frame : ImageDualFrame k a (L := L) V)
    (hnorm : sectionCoefficientLinear (incidenceLineBundle a L 1) (firstImageAmbientChart k a V)
      frame (firstImageTensorGenerator k a V v) = 1)
    (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f i j).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) :=
  imageIncidenceAffinePivotIso k a M f (firstImageAmbientChart k a V) frame
    (firstImageAmbientChartRingIso k a V) (by
      intro j
      rw [imageIncidenceEquation, sectionCoefficient_sub, map_sub,
        firstImageMonomial_polynomial k a V v frame hnorm _ _ (hentries 1 j) 0,
        firstImageMonomial_polynomial k a V v frame hnorm _ _ (hentries 0 j) 1]
      fin_cases j <;> erw [mul_one] <;> rfl)

/-- Rescale a dual frame when its pairing with the tensor generator is a unit. -/
def normalizeImageDualFrame (V : A.affineOpens) (v : Γ(L.obj, V))
    (frame : ImageDualFrame k a (L := L) V)
    (hunit : IsUnit (sectionCoefficientLinear (incidenceLineBundle a L 1)
      (firstImageAmbientChart k a V) frame (firstImageTensorGenerator k a V v))) :
    ImageDualFrame k a (L := L) V :=
  frame.trans (LinearEquiv.smulOfUnit hunit.unit⁻¹)

set_option backward.isDefEq.respectTransparency false in
theorem normalizeImageDualFrame_pairing (V : A.affineOpens) (v : Γ(L.obj, V))
    (frame : ImageDualFrame k a (L := L) V)
    (hunit : IsUnit (sectionCoefficientLinear (incidenceLineBundle a L 1)
      (firstImageAmbientChart k a V) frame (firstImageTensorGenerator k a V v))) :
    sectionCoefficientLinear (incidenceLineBundle a L 1) (firstImageAmbientChart k a V)
      (normalizeImageDualFrame k a V v frame hunit) (firstImageTensorGenerator k a V v) = 1 := by
  let U := firstImageAmbientChart k a V
  let K := incidenceLineBundle a L 1
  let w := firstImageTensorGenerator k a V v
  let e : (InvertibleSheaf.dual K).obj ≅ (ihom K.obj).obj (𝟙_ (projectiveSpaceProduct a 1).Modules) :=
    eqToIso (InvertibleSheaf.dual_obj K)
  let ev := (ihom.ev K.obj).app (𝟙_ (projectiveSpaceProduct a 1).Modules)
  let r : Γ(projectiveSpaceProduct a 1, U) := ↑hunit.unit⁻¹
  change ev.app U (Scheme.Modules.tmulRight K.obj (e.hom.app U (r • frame 1)) w) = _
  erw [Scheme.Modules.Hom.app_smul, Scheme.Modules.tmulRight_smul, Scheme.Modules.Hom.app_smul]
  change r * sectionCoefficientLinear K U frame w = 1
  rw [← hunit.unit_spec]
  exact Units.inv_mul hunit.unit

/-- The pivot identification only requires a unit pairing with a chosen dual
frame, since the frame can be rescaled to a normalized one. -/
def firstImageIncidencePivotIso_of_unit_pairing (V : A.affineOpens) (v : Γ(L.obj, V))
    (frame : ImageDualFrame k a (L := L) V)
    (hunit : IsUnit (sectionCoefficientLinear (incidenceLineBundle a L 1)
      (firstImageAmbientChart k a V) frame (firstImageTensorGenerator k a V v)))
    (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f i j).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) :=
  firstImageIncidencePivotIso k a V v (normalizeImageDualFrame k a V v frame hunit)
    (normalizeImageDualFrame_pairing k a V v frame hunit) f M hentries

end NormalizedIncidence

end DKInequality.ProjectiveFourfold
