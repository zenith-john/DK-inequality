module

public import DKInequality.FourfoldRowPivot
public import DKInequality.ProjectiveSpaceSmooth
import Mathlib.Tactic.FinCases

/-! Polynomial coordinates on the incidence product charts. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type) [Field k] (m : Nat) (c : Fin (m + 1))

private abbrev incidencePivotCoord := projectiveHomogeneousCoordinate k m c

private abbrev incidenceAway := HomogeneousLocalization.Away (projectiveGrading k m) (incidencePivotCoord k m c).val

private def incidenceAwayRingIsoAt : incidenceAway k m c ≃+* MvPolynomial (Fin m) k :=
  (symmetricProjectiveAwayEquiv k (m + 1) c).trans
    (polynomialProjectiveChartEquiv k c).symm.toRingEquiv

private def incidenceAwayιAt : Spec (CommRingCat.of (incidenceAway k m c)) ⟶ Proj (projectiveGrading k m) :=
  Proj.awayι _ (incidencePivotCoord k m c).val (incidencePivotCoord k m c).property one_pos

private instance : IsOpenImmersion (incidenceAwayιAt k m c) := by
  unfold incidenceAwayιAt
  infer_instance

def incidenceChartFromPolynomialAt :
    Spec (CommRingCat.of (MvPolynomial (Fin m) k)) ⟶ Proj (projectiveGrading k m) :=
  Spec.map (incidenceAwayRingIsoAt k m c).toCommRingCatIso.hom ≫ incidenceAwayιAt k m c

instance : IsOpenImmersion (incidenceChartFromPolynomialAt k m c) := by
  unfold incidenceChartFromPolynomialAt
  infer_instance

theorem incidenceChartFromPolynomialAt_range :
    (incidenceChartFromPolynomialAt k m c).opensRange = (projectiveChartAt k m c).val := by
  change (Spec.map (incidenceAwayRingIsoAt k m c).toCommRingCatIso.hom ≫
    incidenceAwayιAt k m c).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι _ _ _ _

theorem incidenceChartFromPolynomialAt_over :
    incidenceChartFromPolynomialAt k m c ≫ projectiveSpaceMap k m =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin m) k)) := by
  rw [incidenceChartFromPolynomialAt, Category.assoc, incidenceAwayιAt]
  change Spec.map _ ≫ (Proj.awayι _ _ (incidencePivotCoord k m c).property one_pos ≫
    TauCeti.SymmetricAlgebra.projToSpec k (Fin (m + 1) → k)) = _
  rw [TauCeti.SymmetricAlgebra.awayι_projToSpec, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change incidenceAwayRingIsoAt k m c (algebraMap k (incidenceAway k m c) r) = MvPolynomial.C r
  exact ((congrArg (polynomialProjectiveChartEquiv k c).symm
    (symmetricProjectiveAwayEquiv_algebraMap k (m + 1) c r)).trans
      ((polynomialProjectiveChartEquiv k c).symm.commutes r))

theorem incidenceChartFromPolynomialAt_top :
    (⊤ : (Spec (CommRingCat.of (MvPolynomial (Fin m) k))).Opens) ≤
      incidenceChartFromPolynomialAt k m c ⁻¹ᵁ (projectiveChartAt k m c).val := by
  have hr := (incidenceChartFromPolynomialAt k m c).preimage_opensRange
  rw [incidenceChartFromPolynomialAt_range] at hr
  exact hr.ge

private theorem incidenceAwayRingIsoAt_ratio (j : Fin (m + 1)) :
    incidenceAwayRingIsoAt k m c (HomogeneousLocalization.Away.mk (projectiveGrading k m)
      (incidencePivotCoord k m c).property 1 (projectiveHomogeneousCoordinate k m (projectivePivotIndex c j)).val
      (projectiveHomogeneousCoordinate k m (projectivePivotIndex c j)).property) = normalizedProjectiveCoordinates m j := by
  have h := symmetricProjectiveAwayEquiv_ratio k (m + 1) c (projectivePivotIndex c j)
  change symmetricProjectiveAwayEquiv k (m + 1) c _ = polynomialProjectiveRatio k c (projectivePivotIndex c j) at h
  change (polynomialProjectiveChartEquiv k c).symm
    (symmetricProjectiveAwayEquiv k (m + 1) c _) = _
  erw [h]
  apply (polynomialProjectiveChartEquiv k c).injective
  rw [AlgEquiv.apply_symm_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [normalizedProjectiveCoordinates]
  · change polynomialProjectiveRatio k c (projectivePivotIndex c ((0 : Fin (m + 1)).succAbove i)) =
      polynomialProjectiveChartEquiv k c (MvPolynomial.X i)
    rw [projectivePivotIndex_succAbove, polynomialProjectiveChartEquiv_X]

set_option backward.isDefEq.respectTransparency false in
private theorem incidenceAwayAt_appLE (x : incidenceAway k m c)
    (h : (⊤ : (Spec (CommRingCat.of (incidenceAway k m c))).Opens) ≤
      incidenceAwayιAt k m c ⁻¹ᵁ (projectiveChartAt k m c).val) :
    (incidenceAwayιAt k m c).appLE (projectiveChartAt k m c).val ⊤ h
      (Proj.awayToSection _ (incidencePivotCoord k m c).val x) = (Scheme.ΓSpecIso _).inv x := by
  let C := (projectiveChartAt k m c).val
  let e := Proj.basicOpenIsoSpec (projectiveGrading k m) (incidencePivotCoord k m c).val
    (incidencePivotCoord k m c).property one_pos
  have hi : C.ι.appLE C ⊤ C.ι_preimage_self.ge = C.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hn := Scheme.Hom.appLE_comp_appLE e.inv C.ι C ⊤ ⊤ C.ι_preimage_self.ge (by simp)
  have he : e.inv ≫ C.ι = incidenceAwayιAt k m c := rfl
  have hh := (e.inv ≫ C.ι).congr_appLE he C ⊤ (he ▸ h) h
  rw [← hh, ← hn, CommRingCat.comp_apply, hi,
    show e.inv.appLE ⊤ ⊤ (by simp) = e.inv.appTop from Scheme.Hom.appLE_eq_app _]
  have htop : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection _ (incidencePivotCoord k m c).val ≫ C.topIso.inv := by
    change (Proj.basicOpenIsoSpec _ _ (incidencePivotCoord k m c).property one_pos).hom.appTop = _
    rw [Proj.basicOpenIsoSpec_hom]
    exact Proj.basicOpenToSpec_app_top _ _
  have hc := congrArg (fun F ↦ F ((Scheme.ΓSpecIso (CommRingCat.of (incidenceAway k m c))).inv x))
    (Scheme.Hom.comp_appTop e.inv e.hom)
  rw [Iso.inv_hom_id, Scheme.Hom.id_appTop, CommRingCat.comp_apply, htop,
    CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply] at hc
  exact hc.symm

set_option backward.isDefEq.respectTransparency false in
theorem incidenceChartFromPolynomialAt_ratio (j : Fin (m + 1)) :
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) k))).hom
      ((incidenceChartFromPolynomialAt k m c).appLE (projectiveChartAt k m c).val ⊤
        (incidenceChartFromPolynomialAt_top k m c) (projectiveCoordinateRatioAt k m c (projectivePivotIndex c j))) =
      normalizedProjectiveCoordinates m j := by
  let C := (projectiveChartAt k m c).val
  let d := (incidenceAwayRingIsoAt k m c).toCommRingCatIso.hom
  let g := incidenceAwayιAt k m c
  let p := Spec.map d
  have hg : (⊤ : (Spec (CommRingCat.of (incidenceAway k m c))).Opens) ≤ g ⁻¹ᵁ C := by
    have hr : g.opensRange = C := Proj.opensRange_awayι _ _ _ _
    rw [← hr, g.preimage_opensRange]
  let h := Scheme.Hom.appLE_comp_appLE p g C ⊤ ⊤ hg (by simp)
  let x := HomogeneousLocalization.Away.mk (projectiveGrading k m) (incidencePivotCoord k m c).property
    1 (projectiveHomogeneousCoordinate k m (projectivePivotIndex c j)).val (projectiveHomogeneousCoordinate k m (projectivePivotIndex c j)).property
  change (Scheme.ΓSpecIso _).hom ((p ≫ g).appLE C ⊤ _
    (Proj.awayToSection _ (incidencePivotCoord k m c).val x)) = _
  rw [← h, CommRingCat.comp_apply, incidenceAwayAt_appLE k m c x,
    show p.appLE ⊤ ⊤ (by simp) = p.appTop from Scheme.Hom.appLE_eq_app _]
  have hn := congrArg (fun F ↦ F x) (Scheme.ΓSpecIso_inv_naturality d)
  change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) k))).inv (d x) =
    p.appTop ((Scheme.ΓSpecIso (.of (incidenceAway k m c))).inv x) at hn
  rw [← hn, Iso.inv_hom_id_apply]
  exact incidenceAwayRingIsoAt_ratio k m c j

abbrev incidenceOpenAt (k : Type) [Field k] (m : Nat) (c : Fin (m + 1)) := (projectiveChartAt k m c).val.toScheme

def incidenceOpenSpecIsoAt :
    Spec (CommRingCat.of (MvPolynomial (Fin m) k)) ≅ incidenceOpenAt k m c :=
  IsOpenImmersion.isoOfRangeEq (incidenceChartFromPolynomialAt k m c)
    (projectiveChartAt k m c).val.ι
    (congrArg SetLike.coe
      ((incidenceChartFromPolynomialAt_range k m c).trans (Scheme.Opens.opensRange_ι _).symm))

theorem incidenceOpenSpecIsoAt_over :
    (incidenceOpenSpecIsoAt k m c).hom ≫ (projectiveChartAt k m c).val.ι ≫ projectiveSpaceMap k m =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin m) k)) := by
  erw [← Category.assoc, incidenceOpenSpecIsoAt, IsOpenImmersion.isoOfRangeEq_hom_fac]
  exact incidenceChartFromPolynomialAt_over k m c

def incidenceOpenAffineIsoAt : 𝔸((Fin m); Spec (.of k)) ≅ incidenceOpenAt k m c :=
  AffineSpace.SpecIso (Fin m) (.of k) ≪≫ incidenceOpenSpecIsoAt k m c

theorem incidenceOpenAffineIsoAt_over :
    (incidenceOpenAffineIsoAt k m c).hom ≫ (projectiveChartAt k m c).val.ι ≫ projectiveSpaceMap k m =
      (𝔸((Fin m); Spec (.of k)) ↘ Spec (.of k)) := by
  rw [incidenceOpenAffineIsoAt, Iso.trans_hom, Category.assoc,
    incidenceOpenSpecIsoAt_over, ← AffineSpace.SpecIso_inv_over (n := Fin m) (.of k),
    Iso.hom_inv_id_assoc]

variable {A : Scheme.{0}} (a : A ⟶ Spec (.of k))

/-- The product of a base affine open and a standard projective chart. -/
abbrev incidenceProductAt (V : A.affineOpens) :=
  pullback (V.val.ι ≫ a) ((projectiveChartAt k m c).val.ι ≫ projectiveSpaceMap k m)

/-- Over any affine base open the product with a standard projective chart
is a relative affine space. -/
def incidenceProductAffineIsoAt (V : A.affineOpens) :
    𝔸((Fin m); V.val.toScheme) ≅ incidenceProductAt k m c a V := by
  let e := incidenceOpenAffineIsoAt k m c
  let f := V.val.ι ≫ a
  let g := (projectiveChartAt k m c).val.ι ≫ projectiveSpaceMap k m
  have h : IsPullback (AffineSpace.map (Fin m) f ≫ e.hom)
      (𝔸((Fin m); V.val.toScheme) ↘ V.val.toScheme) g f :=
    (AffineSpace.isPullback_map (n := Fin m) f).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa [e, g] using (incidenceOpenAffineIsoAt_over k m c).symm) (by simp)
  exact h.flip.isoPullback

/-- The coordinate ring of the product chart is a polynomial ring over the
coordinate ring of the specified base affine open. -/
def incidenceProductSpecIsoAt (V : A.affineOpens) :
    incidenceProductAt k m c a V ≅ Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(A, V))) := by
  let e := V.property.isoSpec
  let h := AffineSpace.map (Fin m) e.hom
  have : IsIso h := by
    refine ⟨⟨AffineSpace.map (Fin m) e.inv, ?_, ?_⟩⟩ <;>
      simp [h, ← AffineSpace.map_comp]
  exact (incidenceProductAffineIsoAt k m c a V).symm ≪≫ asIso h ≪≫ AffineSpace.SpecIso (Fin m) _

def incidenceProductιAt (V : A.affineOpens) :
    incidenceProductAt k m c a V ⟶ projectiveSpaceProduct a m :=
  pullback.map _ _ _ _ V.val.ι (projectiveChartAt k m c).val.ι (𝟙 _) (by simp) (by simp)

instance (V : A.affineOpens) : IsOpenImmersion (incidenceProductιAt k m c a V) := by
  rw [incidenceProductιAt, pullback_map_eq_pullbackFstFstIso_inv]
  infer_instance

/-- The product chart is precisely the intersection of the inverse
images of the chosen base affine open and the chosen projective coordinate open. -/
theorem incidenceProductιAt_range (V : A.affineOpens) :
    (incidenceProductιAt k m c a V).opensRange =
      incidenceBaseProjection a m ⁻¹ᵁ V.val ⊓
        incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m c).val := by
  apply TopologicalSpace.Opens.ext
  change Set.range (incidenceProductιAt k m c a V) = _
  rw [incidenceProductιAt, Scheme.Pullback.range_map, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  rfl

/-- The affine product chart as an affine open of the incidence ambient scheme. -/
def incidenceAmbientChartAt (V : A.affineOpens) : (projectiveSpaceProduct a m).affineOpens := by
  have : IsAffine (incidenceProductAt k m c a V) :=
    IsAffine.of_isIso (incidenceProductSpecIsoAt k m c a V).hom
  exact ⟨(incidenceProductιAt k m c a V).opensRange, isAffineOpen_opensRange _⟩

theorem incidenceAmbientChartAt_eq (V : A.affineOpens) :
    (incidenceAmbientChartAt k m c a V).val =
      incidenceBaseProjection a m ⁻¹ᵁ V.val ⊓
        incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m c).val :=
  incidenceProductιAt_range k m c a V

/-- The ring of functions on the actual affine open is a polynomial ring over
the chosen base affine open. -/
def incidenceAmbientChartRingIsoAt (V : A.affineOpens) :
    Γ(projectiveSpaceProduct a m, incidenceAmbientChartAt k m c a V) ≃+* MvPolynomial (Fin m) Γ(A, V) := by
  have h : (incidenceProductιAt k m c a V) ''ᵁ ⊤ = (incidenceAmbientChartAt k m c a V).val :=
    Scheme.Hom.image_top_eq_opensRange _
  exact (((projectiveSpaceProduct a m).presheaf.mapIso (eqToIso h).op) ≪≫
      (incidenceProductιAt k m c a V).appIso ⊤ ≪≫
      Scheme.Γ.mapIso (incidenceProductSpecIsoAt k m c a V).symm.op ≪≫ Scheme.ΓSpecIso _)
    |>.commRingCatIsoToRingEquiv

theorem incidenceProductAffineIsoAt_fst (V : A.affineOpens) :
    (incidenceProductAffineIsoAt k m c a V).hom ≫ pullback.fst _ _ =
      (𝔸((Fin m); V.val.toScheme) ↘ V.val.toScheme) := by
  simp [incidenceProductAffineIsoAt]

theorem incidenceProductAffineIsoAt_snd (V : A.affineOpens) :
    (incidenceProductAffineIsoAt k m c a V).hom ≫ pullback.snd _ _ =
      AffineSpace.map (Fin m) (V.val.ι ≫ a) ≫ (incidenceOpenAffineIsoAt k m c).hom := by
  simp [incidenceProductAffineIsoAt]

theorem incidenceProductSpecIsoAt_inv_fst (V : A.affineOpens) :
    (incidenceProductSpecIsoAt k m c a V).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(A, V) →+* MvPolynomial (Fin m) Γ(A, V))) ≫
        V.property.isoSpec.inv := by
  let e := V.property.isoSpec
  let h := AffineSpace.map (Fin m) e.hom
  have : IsIso h := by
    refine ⟨⟨AffineSpace.map (Fin m) e.inv, ?_, ?_⟩⟩ <;> simp [h, ← AffineSpace.map_comp]
  have hi : inv h = AffineSpace.map (Fin m) e.inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    simp [h, ← AffineSpace.map_comp]
  change (((incidenceProductAffineIsoAt k m c a V).symm ≪≫ asIso h ≪≫
      AffineSpace.SpecIso (Fin m) _).inv ≫ pullback.fst _ _) = _
  simp only [Iso.trans_inv, Iso.symm_inv,
    asIso_inv, Category.assoc, incidenceProductAffineIsoAt_fst]
  rw [hi, AffineSpace.map_over, ← Category.assoc, AffineSpace.SpecIso_inv_over]

/-- Polynomial coordinates parametrizing the actual affine open of the
projective product. -/
def incidenceAmbientChartFromSpecAt (V : A.affineOpens) :
    Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(A, V))) ⟶ projectiveSpaceProduct a m :=
  (incidenceProductSpecIsoAt k m c a V).inv ≫ incidenceProductιAt k m c a V

theorem incidenceAmbientChartFromSpecAt_to_base (V : A.affineOpens) :
    incidenceAmbientChartFromSpecAt k m c a V ≫ incidenceBaseProjection a m =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(A, V) →+* MvPolynomial (Fin m) Γ(A, V))) ≫
        V.property.fromSpec := by
  have h : incidenceProductιAt k m c a V ≫ incidenceBaseProjection a m =
      pullback.fst _ _ ≫ V.val.ι := by
    simp [incidenceProductιAt, incidenceBaseProjection]
  rw [incidenceAmbientChartFromSpecAt, Category.assoc, h, ← Category.assoc,
    incidenceProductSpecIsoAt_inv_fst, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart's polynomial-coordinate identification is the pullback along
the polynomial parametrization, followed by the affine global-sections isomorphism. -/
theorem incidenceAmbientChartRingIsoAt_apply (V : A.affineOpens)
    (hU : (⊤ : (Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(A, V)))).Opens) ≤
      incidenceAmbientChartFromSpecAt k m c a V ⁻¹ᵁ (incidenceAmbientChartAt k m c a V).val)
    (s : Γ(projectiveSpaceProduct a m, incidenceAmbientChartAt k m c a V)) :
    incidenceAmbientChartRingIsoAt k m c a V s =
      (Scheme.ΓSpecIso _).hom ((incidenceAmbientChartFromSpecAt k m c a V).appLE
        (incidenceAmbientChartAt k m c a V).val ⊤ hU s) := by
  let j := incidenceProductιAt k m c a V
  let e := incidenceProductSpecIsoAt k m c a V
  let U := (incidenceAmbientChartAt k m c a V).val
  let eqU : j ''ᵁ ⊤ = U := Scheme.Hom.image_top_eq_opensRange _
  let hj : (⊤ : (incidenceProductAt k m c a V).Opens) ≤ j ⁻¹ᵁ U := by
    rw [← eqU, Scheme.Hom.preimage_image_eq]
  change (Scheme.ΓSpecIso _).hom (e.inv.appTop
    ((j.appIso ⊤).hom (((projectiveSpaceProduct a m).presheaf.map (eqToHom eqU).op) s))) = _
  have h₁ : (j.appIso ⊤).hom (((projectiveSpaceProduct a m).presheaf.map (eqToHom eqU).op) s) =
      j.appLE U ⊤ hj s := by
    erw [Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply, Scheme.Hom.map_appLE']
  have h₂ : e.inv.appTop (j.appLE U ⊤ hj s) =
      (incidenceAmbientChartFromSpecAt k m c a V).appLE U ⊤ hU s := by
    rw [← show e.inv.appLE ⊤ ⊤ (by simp) = e.inv.appTop from Scheme.Hom.appLE_eq_app _,
      ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  rw [h₁, h₂]

theorem incidenceAmbientChartAt_le_base (V : A.affineOpens) :
    (incidenceAmbientChartAt k m c a V).val ≤ incidenceBaseProjection a m ⁻¹ᵁ V.val := by
  change (incidenceProductιAt k m c a V).opensRange ≤ _
  rw [incidenceProductιAt_range]
  exact inf_le_left

theorem incidenceAmbientChartAt_le_projective (V : A.affineOpens) :
    (incidenceAmbientChartAt k m c a V).val ≤
      incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m c).val := by
  change (incidenceProductιAt k m c a V).opensRange ≤ _
  rw [incidenceProductιAt_range]
  exact inf_le_right

theorem incidenceAmbientChartFromSpecAt_covers (V : A.affineOpens) :
    (⊤ : (Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(A, V)))).Opens) ≤
      incidenceAmbientChartFromSpecAt k m c a V ⁻¹ᵁ (incidenceAmbientChartAt k m c a V).val := by
  let j := incidenceProductιAt k m c a V
  let e := incidenceProductSpecIsoAt k m c a V
  change ⊤ ≤ (e.inv ≫ j) ⁻¹ᵁ j.opensRange
  rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.preimage_image_eq, TopologicalSpace.Opens.map_top]

set_option backward.isDefEq.respectTransparency false in
/-- Under the chart-ring isomorphism, functions pulled back from the affine
base open are constant polynomials. -/
theorem incidenceAmbientChartRingIsoAt_base (V : A.affineOpens) (r : Γ(A, V)) :
    incidenceAmbientChartRingIsoAt k m c a V ((incidenceBaseProjection a m).appLE
      V.val (incidenceAmbientChartAt k m c a V).val (incidenceAmbientChartAt_le_base k m c a V) r) =
      MvPolynomial.C r := by
  let j := incidenceAmbientChartFromSpecAt k m c a V
  let U := (incidenceAmbientChartAt k m c a V).val
  let b := incidenceBaseProjection a m
  let coeff : Γ(A, V) →+* MvPolynomial (Fin m) Γ(A, V) := MvPolynomial.C
  rw [incidenceAmbientChartRingIsoAt_apply k m c a V (incidenceAmbientChartFromSpecAt_covers k m c a V)]
  have hcomp := congrArg (fun F ↦ F r)
    (Scheme.Hom.appLE_comp_appLE j b V.val U ⊤ (incidenceAmbientChartAt_le_base k m c a V)
      (incidenceAmbientChartFromSpecAt_covers k m c a V))
  rw [CommRingCat.comp_apply] at hcomp
  let g := Spec.map (CommRingCat.ofHom coeff)
  have hg : (⊤ : (Spec (.of (MvPolynomial (Fin m) Γ(A, V)))).Opens) ≤ g ⁻¹ᵁ ⊤ := by simp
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
  have hc := (j ≫ b).congr_appLE (incidenceAmbientChartFromSpecAt_to_base k m c a V) V.val ⊤
    ((incidenceAmbientChartFromSpecAt_covers k m c a V).trans
      ((TopologicalSpace.Opens.map j.base).map (homOfLE (incidenceAmbientChartAt_le_base k m c a V))).le)
    (hg.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hf)).le)
  rw [hcomp, hc, ← he]
  rw [CommRingCat.comp_apply, h, ← show (Spec.map (CommRingCat.ofHom coeff)).appTop =
    (Spec.map (CommRingCat.ofHom coeff)).appLE ⊤ ⊤ (by simp)
      from (Scheme.Hom.appLE_eq_app _).symm]
  have hn := congrArg (fun F ↦ F r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom coeff))
  simp only [CommRingCat.comp_apply] at hn
  exact (congrArg (Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) Γ(A, V)))).hom hn.symm).trans
    (Iso.inv_hom_id_apply _ _)

def incidenceBaseAlgebraMap (V : A.affineOpens) : k →+* Γ(A, V) :=
  (Scheme.Spec.preimage (V.property.fromSpec ≫ a)).unop.hom

theorem incidenceBaseAlgebraMap_spec (V : A.affineOpens) :
    Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap k a V)) = V.property.fromSpec ≫ a := by
  exact Scheme.Spec.map_preimage _

theorem incidenceAmbientChartFromSpecAt_to_projective (V : A.affineOpens) :
    incidenceAmbientChartFromSpecAt k m c a V ≫ incidenceProjectiveProjection a m =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) (incidenceBaseAlgebraMap k a V))) ≫
        incidenceChartFromPolynomialAt k m c := by
  let e := V.property.isoSpec
  let h := AffineSpace.map (Fin m) e.hom
  have : IsIso h := by
    refine ⟨⟨AffineSpace.map (Fin m) e.inv, ?_, ?_⟩⟩ <;> simp [h, ← AffineSpace.map_comp]
  have hi : inv h = AffineSpace.map (Fin m) e.inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    simp [h, ← AffineSpace.map_comp]
  have hp : incidenceProductιAt k m c a V ≫ incidenceProjectiveProjection a m =
      pullback.snd _ _ ≫ (projectiveChartAt k m c).val.ι := by
    simp [incidenceProductιAt, incidenceProjectiveProjection]
  rw [incidenceAmbientChartFromSpecAt, Category.assoc, hp, ← Category.assoc]
  change (((incidenceProductAffineIsoAt k m c a V).symm ≪≫ asIso h ≪≫
      AffineSpace.SpecIso (Fin m) _).inv ≫ pullback.snd _ _) ≫ _ = _
  simp only [Iso.trans_inv, Iso.symm_inv,
    asIso_inv, Category.assoc, incidenceProductAffineIsoAt_snd]
  rw [hi, ← AffineSpace.map_comp_assoc]
  change (AffineSpace.SpecIso (Fin m) _).inv ≫
      AffineSpace.map (Fin m) (V.property.fromSpec ≫ a) ≫
        (incidenceOpenAffineIsoAt k m c).hom ≫ (projectiveChartAt k m c).val.ι = _
  rw [← incidenceBaseAlgebraMap_spec k a V, AffineSpace.map_SpecMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, incidenceOpenAffineIsoAt, Iso.trans_hom,
    incidenceOpenSpecIsoAt]
  erw [Iso.inv_hom_id_assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]

set_option backward.isDefEq.respectTransparency false in
/-- Under the actual product chart-ring isomorphism the pulled-back
projective coordinate ratio is the polynomial indeterminate. -/
theorem incidenceAmbientChartRingIsoAt_ratio (V : A.affineOpens) (i : Fin (m + 1)) :
    incidenceAmbientChartRingIsoAt k m c a V ((incidenceProjectiveProjection a m).appLE
      (projectiveChartAt k m c).val (incidenceAmbientChartAt k m c a V).val
      (incidenceAmbientChartAt_le_projective k m c a V) (projectiveCoordinateRatioAt k m c (projectivePivotIndex c i))) =
      normalizedProjectiveCoordinates m i := by
  let j := incidenceAmbientChartFromSpecAt k m c a V
  let U := (incidenceAmbientChartAt k m c a V).val
  let b := incidenceProjectiveProjection a m
  let C := (projectiveChartAt k m c).val
  let r := projectiveCoordinateRatioAt k m c (projectivePivotIndex c i)
  let d := CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) (incidenceBaseAlgebraMap k a V))
  let g := Spec.map d
  let f := incidenceChartFromPolynomialAt k m c
  rw [incidenceAmbientChartRingIsoAt_apply k m c a V (incidenceAmbientChartFromSpecAt_covers k m c a V)]
  have hcomp := congrArg (fun F ↦ F r)
    (Scheme.Hom.appLE_comp_appLE j b C U ⊤ (incidenceAmbientChartAt_le_projective k m c a V)
      (incidenceAmbientChartFromSpecAt_covers k m c a V))
  rw [CommRingCat.comp_apply] at hcomp
  have hg : (⊤ : (Spec (.of (MvPolynomial (Fin m) Γ(A, V)))).Opens) ≤ g ⁻¹ᵁ ⊤ := by simp
  let hf := incidenceChartFromPolynomialAt_top k m c
  have he := Scheme.Hom.appLE_comp_appLE g f C ⊤ ⊤ hf hg
  have hc := (j ≫ b).congr_appLE (incidenceAmbientChartFromSpecAt_to_projective k m c a V) C ⊤
    ((incidenceAmbientChartFromSpecAt_covers k m c a V).trans
      ((TopologicalSpace.Opens.map j.base).map (homOfLE (incidenceAmbientChartAt_le_projective k m c a V))).le)
    (hg.trans ((TopologicalSpace.Opens.map g.base).map (homOfLE hf)).le)
  rw [hcomp, hc, ← he, CommRingCat.comp_apply,
    show g.appLE ⊤ ⊤ hg = g.appTop from Scheme.Hom.appLE_eq_app _]
  have hr : f.appLE C ⊤ hf r = (Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) k))).inv (normalizedProjectiveCoordinates m i) := by
    let e := Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) k))
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom (f.appLE C ⊤ hf r) = e.hom (e.inv (normalizedProjectiveCoordinates m i))
    exact (incidenceChartFromPolynomialAt_ratio k m c i).trans (Iso.inv_hom_id_apply e _).symm
  rw [hr]
  have hn := congrArg (fun F ↦ F (normalizedProjectiveCoordinates m i))
    (Scheme.ΓSpecIso_inv_naturality d)
  change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) Γ(A, V)))).inv (d (normalizedProjectiveCoordinates m i)) =
    g.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) k))).inv (normalizedProjectiveCoordinates m i)) at hn
  rw [← hn, Iso.inv_hom_id_apply]
  change MvPolynomial.map (incidenceBaseAlgebraMap k a V) (normalizedProjectiveCoordinates m i) =
    normalizedProjectiveCoordinates m i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [normalizedProjectiveCoordinates]
  · simp [normalizedProjectiveCoordinates]

abbrev rowAmbientChartAt (k : Type) [Field k] (c : Fin 3) {A : Scheme}
    (a : A ⟶ Spec (.of k)) (V : A.affineOpens) :=
  incidenceAmbientChartAt k 2 c a V

/-- The actual row-incidence chart on a unit-pivot base open, with the pivot
in the row indexed by `ρ 0` and column `c`. -/
def rowIncidencePivotIsoAtOverBase (k : Type) [Field k] (c : Fin 3) {A : Scheme}
    (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (ρ : Fin 2 ≃ Fin 2) (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (ρ i) (rowPivotColumn c j)).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    { E : ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c a V).val).toScheme ≅
        Spec (CommRingCat.of M.DeterminantalRing) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) M.DeterminantalRing)) ≫
          V.property.fromSpec =
        ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c a V).val).ι ≫
          rowIncidenceToBase a f } :=
  rowIncidenceReindexedAffinePivotIsoOverBase a f V v hv c ρ M hentries (rowAmbientChartAt k c a V)
    (incidenceAmbientChartAt_le_base k 2 c a V) (incidenceAmbientChartAt_le_projective k 2 c a V)
    (incidenceAmbientChartRingIsoAt k 2 c a V) (incidenceAmbientChartRingIsoAt_base k 2 c a V)
    (fun j => (incidenceAmbientChartRingIsoAt_ratio k 2 c a V j).trans
      (normalizedProjectiveCoordinates_two j))

def rowIncidencePivotIsoAt_of_base_frame (k : Type) [Field k] (c : Fin 3) {A : Scheme}
    (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (ρ : Fin 2 ≃ Fin 2) (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (ρ i) (rowPivotColumn c j)).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c a V).val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) :=
  (rowIncidencePivotIsoAtOverBase k c a V v hv ρ f M hentries).val

abbrev firstRowAmbientChart (V : A.affineOpens) := rowAmbientChartAt k 0 a V

/-- The actual first row-incidence chart on a unit-pivot base open. -/
def firstRowIncidencePivotIso_of_base_frame {L : InvertibleSheaf A}
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f i j).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstRowAmbientChart k a V).val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) :=
  rowIncidencePivotIsoAt_of_base_frame k 0 a V v hv (Equiv.refl _) f M
    (by simpa [rowPivotColumn, projectivePivotIndex] using hentries)

end DKInequality.ProjectiveFourfold
