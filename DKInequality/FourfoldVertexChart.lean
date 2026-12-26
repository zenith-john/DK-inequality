module

public import DKInequality.FourfoldRankOne
public import DKInequality.FourfoldCenter
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Affine equations for the actual incidence and center near the rank-zero locus. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {R : Type} [CommRing R]

/-- In the first image chart, the incidence equations are linear in the
homogeneous coordinate ratio, including where all matrix coefficients vanish. -/
@[expose] def imageChartEquation (r : Fin 2 → Fin 3 → R) (j : Fin 3) : MvPolynomial Unit R :=
  C (r 1 j) - C (r 0 j) * X ()

abbrev ImageChartQuotient (r : Fin 2 → Fin 3 → R) :=
  MvPolynomial Unit R ⧸ Ideal.span (Set.range (imageChartEquation r))

variable (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- The actual first image-incidence chart on an affine trivialization is the
polynomial quotient by the three incidence equations, over the given base. -/
def firstImageChartIsoOverBase (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val
    { E : U.toScheme ≅ Spec (CommRingCat.of (ImageChartQuotient r)) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (ImageChartQuotient r))) ≫
          V.property.fromSpec = U.ι ≫ imageIncidenceToBase a f } := by
  intro U
  let W := firstImageAmbientChart k a V
  let K := incidenceLineBundle a L 1
  let w := firstImageTensorGenerator k a V v
  have hw (S : _) (i : S ⟶ W.val) :
      Function.Bijective fun c : Γ(projectiveSpaceProduct a 1, S) ↦
        c • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 W.val)).mp
        (firstImageTensorGenerator_nonvanishing k a V v hv).ge S i
  let frame := normalizedDualFrameOfGenerator K W w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K W w hw
  let e := firstImageAmbientChartRingIso k a V
  have hcoeff (j : Fin 3) :
      e (sectionCoefficient K (imageIncidenceEquation k a f j) W frame) = imageChartEquation r j := by
    dsimp only [imageIncidenceEquation, imageChartEquation]
    rw [sectionCoefficient_sub, map_sub,
      firstImageMonomial_polynomial k a V v frame hnorm _ _ (hr 1 j) 0,
      firstImageMonomial_polynomial k a V v frame hnorm _ _ (hr 0 j) 1]
    erw [mul_one]
    rfl
  exact sectionFamily_affineChartIsoOverBase K (imageIncidenceEquation k a f) W frame e
    (imageChartEquation r) hcoeff (incidenceBaseProjection a 1) V
    (firstImageAmbientChart_le_base k a V) (firstImageAmbientChartRingIso_base k a V) (AlgEquiv.refl)

/-- The three base equations for the center read in a chosen line-bundle frame. -/
def centerCoefficientIdeal (r : Fin 2 → Fin 3 → R) : Ideal R :=
  Ideal.span {r 0 2, r 1 2, r 0 0 + r 1 1}

set_option backward.isDefEq.respectTransparency false in
theorem centerBaseIdeal_eq_coefficientIdeal (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    (centerBaseIdeal f).ideal V = centerCoefficientIdeal r := by
  have hw (S : _) (i : S ⟶ V.val) :
      Function.Bijective fun c : Γ(A, S) ↦ c • L.obj.presheaf.map i.op v := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff v (𝟙 V.val)).mp hv.ge S i
  let frame := normalizedDualFrameOfGenerator L V v hw
  have hnorm := normalizedDualFrameOfGenerator_pairing L V v hw
  have h (i j) : sectionCoefficient L (f i j) V frame = r i j :=
    sectionCoefficient_eq_of_app_one L (f i j) V frame v _ hnorm (hr i j)
  have hsum : sectionCoefficient L (f 0 0 + f 1 1) V frame = r 0 0 + r 1 1 := by
    apply sectionCoefficient_eq_of_app_one L _ V frame v _ hnorm
    rw [Scheme.Modules.Hom.add_app]
    change (f 0 0).app V (1 : Γ(A, V)) + (f 1 1).app V (1 : Γ(A, V)) = _
    rw [hr 0 0, hr 1 1, add_smul]
  rw [centerBaseIdeal, Scheme.IdealSheafData.ideal_sup, Scheme.IdealSheafData.ideal_sup]
  change (sectionZeroIdeal L (f 0 2)).ideal V ⊔ (sectionZeroIdeal L (f 1 2)).ideal V ⊔
    (sectionZeroIdeal L (f 0 0 + f 1 1)).ideal V = _
  rw [sectionZeroIdeal_ideal_eq_span_coefficient L _ V frame,
    sectionZeroIdeal_ideal_eq_span_coefficient L _ V frame,
    sectionZeroIdeal_ideal_eq_span_coefficient L _ V frame, h, h, hsum]
  simp only [centerCoefficientIdeal, ← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

section Universal

open Scheme.IdealSheafData

variable {P S : Type} [CommRing P] [CommRing S]

/-- In affine coordinates a quotient square along extension of ideals is
Cartesian as a square of schemes. -/
theorem isPullback_Spec_quotientMap (φ : P →+* S) (J : Ideal P) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map φ))))
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (J.map φ) φ Ideal.le_comap_map)))
      (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) := by
  have hsurj (I : Ideal P) : Function.Surjective (Ideal.Quotient.mk I) :=
    Ideal.Quotient.mk_surjective
  let _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    IsClosedImmersion.spec_of_surjective _ (hsurj J)
  let _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map φ)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  apply isPullback_of_isClosedImmersion
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      Ideal.quotientMap_comp_mk]
  · rw [Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map, comap_ofIdealTop_map_ΓSpecIso_inv]
    simp only [CommRingCat.hom_ofHom, Ideal.mk_ker]

abbrev UniversalMatrixRing (k : Type) [CommRing k] := MvPolynomial (Fin 2 × Fin 3) k

/-- The classifying map for a matrix of scalar functions on an affine base. -/
@[expose] def matrixCoefficientMap {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) : UniversalMatrixRing k →+* R :=
  eval₂Hom α fun q ↦ r q.1 q.2

abbrev universalMatrix (k : Type) [CommRing k] (i : Fin 2) (j : Fin 3) :
    UniversalMatrixRing k := X (i, j)

@[simp] theorem matrixCoefficientMap_entry {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) (i : Fin 2) (j : Fin 3) :
    matrixCoefficientMap α r (universalMatrix k i j) = r i j :=
  eval₂Hom_X' _ _ _

@[simp] theorem matrixCoefficientMap_C {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) (c : k) : matrixCoefficientMap α r (C c) = α c :=
  eval₂Hom_C _ _ _

theorem universalImageChartIdeal_map {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) :
    (Ideal.span (Set.range (imageChartEquation (universalMatrix k)))).map
        (MvPolynomial.map (σ := Unit) (matrixCoefficientMap α r)) =
      Ideal.span (Set.range (imageChartEquation r)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg (Ideal.span ∘ Set.range) (funext fun j ↦ by
    simp [imageChartEquation, matrixCoefficientMap])

theorem universalCenterIdeal_map {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) :
    (centerCoefficientIdeal (universalMatrix k)).map (matrixCoefficientMap α r) =
      centerCoefficientIdeal r := by
  simp [centerCoefficientIdeal, Ideal.map_span, matrixCoefficientMap]

theorem isPullback_Spec_polynomialMap {P S : Type} [CommRing P] [CommRing S]
    (φ : P →+* S) (n : Type) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial n S)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := n) φ)))
      (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : P →+* MvPolynomial n P))) := by
  let h := AffineSpace.isPullback_map (n := n) (Spec.map (CommRingCat.ofHom φ))
  have hover (B : CommRingCat) :
      (𝔸(n; Spec B) ↘ Spec B) = (AffineSpace.SpecIso n B).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : B →+* MvPolynomial n B)) :=
    (Iso.hom_inv_id_assoc (AffineSpace.SpecIso n B) _).symm.trans
      (congrArg ((AffineSpace.SpecIso n B).hom ≫ ·) (AffineSpace.SpecIso_inv_over (n := n) B))
  exact h.flip.of_iso (AffineSpace.SpecIso n _)
    (Iso.refl _) (AffineSpace.SpecIso n _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hover (.of S))
    (by simp [AffineSpace.map_SpecMap])
    (by simp)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hover (.of P))

/-- Polynomial substitution on the first image-incidence chart. -/
def imageChartCoefficientMap {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) :
    ImageChartQuotient (universalMatrix k) →+* ImageChartQuotient r :=
  Ideal.quotientMap _ (MvPolynomial.map (σ := Unit) (matrixCoefficientMap α r))
    ((Ideal.le_comap_map).trans_eq (congrArg (Ideal.comap _) (universalImageChartIdeal_map α r)))

set_option backward.isDefEq.respectTransparency false in
/-- The first affine incidence chart is obtained from the universal chart
by base change along the classifying morphism of the scalar matrix. -/
theorem imageChart_isPullback {k R : Type} [CommRing k] [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (ImageChartQuotient r))))
      (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (UniversalMatrixRing k) (ImageChartQuotient (universalMatrix k))))) := by
  let φ := MvPolynomial.map (σ := Unit) (matrixCoefficientMap α r)
  let J := Ideal.span (Set.range (imageChartEquation (universalMatrix k)))
  let I := Ideal.span (Set.range (imageChartEquation r))
  have h (K : Ideal (MvPolynomial Unit R)) (hI : K = J.map φ) :
      IsPullback
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)))
        (Spec.map (CommRingCat.ofHom (Ideal.quotientMap K φ
          ((Ideal.le_comap_map).trans_eq (congrArg (Ideal.comap φ) hI.symm)))))
        (Spec.map (CommRingCat.ofHom φ))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) := by
    subst K
    exact isPullback_Spec_quotientMap φ J
  have hs := (h I (universalImageChartIdeal_map α r).symm).paste_horiz
    (isPullback_Spec_polynomialMap (matrixCoefficientMap α r) Unit)
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  exact hs

/-- The center ideal in the polynomial quotient defining the first image chart. -/
@[expose] def centerImageChartIdeal (r : Fin 2 → Fin 3 → R) : Ideal (ImageChartQuotient r) :=
  (centerCoefficientIdeal r).map (algebraMap R (ImageChartQuotient r))

theorem imageChartCoefficientMap_algebraMap {k R : Type} [CommRing k] [CommRing R]
    (α : k →+* R) (r : Fin 2 → Fin 3 → R) (p : UniversalMatrixRing k) :
    imageChartCoefficientMap α r (algebraMap _ (ImageChartQuotient (universalMatrix k)) p) =
      algebraMap R (ImageChartQuotient r) (matrixCoefficientMap α r p) := by
  change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ (C p)) = Ideal.Quotient.mk _ (C _)
  rw [Ideal.quotientMap_mk, map_C]

theorem universalCenterImageChartIdeal_map {k R : Type} [CommRing k] [CommRing R]
    (α : k →+* R) (r : Fin 2 → Fin 3 → R) :
    (centerImageChartIdeal (universalMatrix k)).map (imageChartCoefficientMap α r) =
      centerImageChartIdeal r := by
  unfold centerImageChartIdeal
  rw [← universalCenterIdeal_map α r, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext (imageChartCoefficientMap_algebraMap α r)

def centerImageChartCoefficientMap {k R : Type} [CommRing k] [CommRing R]
    (α : k →+* R) (r : Fin 2 → Fin 3 → R) :
    (ImageChartQuotient (universalMatrix k) ⧸ centerImageChartIdeal (universalMatrix k)) →+*
      (ImageChartQuotient r ⧸ centerImageChartIdeal r) :=
  Ideal.quotientMap _ (imageChartCoefficientMap α r)
    ((Ideal.le_comap_map).trans_eq (congrArg (Ideal.comap _) (universalCenterImageChartIdeal_map α r)))

set_option backward.isDefEq.respectTransparency false in
/-- The center in the base-changed image chart is the scheme-theoretic
inverse image of the universal center. -/
theorem centerImageChart_isPullback {k R : Type} [CommRing k] [CommRing R]
    (α : k →+* R) (r : Fin 2 → Fin 3 → R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient r ⧸ centerImageChartIdeal r)
        (Ideal.Quotient.mk (centerImageChartIdeal r))))
      (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient r ⧸ centerImageChartIdeal r)
        (centerImageChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (S := ImageChartQuotient (universalMatrix k) ⧸ centerImageChartIdeal (universalMatrix k))
        (Ideal.Quotient.mk (centerImageChartIdeal (universalMatrix k))))) := by
  let φ := imageChartCoefficientMap α r
  let J := centerImageChartIdeal (universalMatrix k)
  let I := centerImageChartIdeal r
  have h (K : Ideal (ImageChartQuotient r)) (hI : K = J.map φ) :
      IsPullback
        (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient r ⧸ K) (Ideal.Quotient.mk K)))
        (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient r ⧸ K) (Ideal.quotientMap K φ
          ((Ideal.le_comap_map).trans_eq (congrArg (Ideal.comap φ) hI.symm)))))
        (Spec.map (CommRingCat.ofHom φ))
        (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient (universalMatrix k) ⧸ J)
          (Ideal.Quotient.mk J))) := by
    subst K
    exact isPullback_Spec_quotientMap φ J
  exact h I (universalCenterImageChartIdeal_map α r).symm

section LocalModel

variable (k : Type) [CommRing k]

abbrev UniversalImageRing := ImageChartQuotient (universalMatrix k)

private def modelEntry (i : Fin 2) (j : Fin 3) : DKInequality.LocalFourfold.ImageChartRing k :=
  ![![X 0, X 1, X 2], ![X 3 * X 0, X 3 * X 1, X 3 * X 2]] i j

private def universalImageToLocal : UniversalImageRing k →+*
    DKInequality.LocalFourfold.ImageChartRing k :=
  Ideal.Quotient.lift _ (eval₂Hom (matrixCoefficientMap (algebraMap k _) (modelEntry k)) (fun _ ↦ X 3))
    (by
      have h : Ideal.span (Set.range (imageChartEquation (universalMatrix k))) ≤ RingHom.ker
          (eval₂Hom (matrixCoefficientMap (algebraMap k _) (modelEntry k)) (fun _ ↦ X 3)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change eval₂Hom _ _ (imageChartEquation (universalMatrix k) j) = 0
        fin_cases j <;> simp [imageChartEquation, matrixCoefficientMap, modelEntry, mul_comm]
      exact fun _ hp ↦ h hp)

private def localImageToUniversal : DKInequality.LocalFourfold.ImageChartRing k →+*
    UniversalImageRing k :=
  eval₂Hom (algebraMap k _)
    ![algebraMap _ _ (X (0, 0) : UniversalMatrixRing k),
      algebraMap _ _ (X (0, 1) : UniversalMatrixRing k),
      algebraMap _ _ (X (0, 2) : UniversalMatrixRing k),
      Ideal.Quotient.mk _ (X ())]

private theorem universalImageToLocal_mk (p : MvPolynomial Unit (UniversalMatrixRing k)) :
    universalImageToLocal k (Ideal.Quotient.mk _ p) =
      eval₂Hom (matrixCoefficientMap (algebraMap k _) (modelEntry k)) (fun _ ↦ X 3) p :=
  Ideal.Quotient.lift_mk _ _ _

private theorem modelEntry_relation (j : Fin 3) :
    algebraMap _ (UniversalImageRing k) (X (1, j) : UniversalMatrixRing k) =
      algebraMap _ (UniversalImageRing k) (X (0, j) : UniversalMatrixRing k) *
        Ideal.Quotient.mk _ (X ()) := by
  have h := (Ideal.Quotient.eq_zero_iff_mem
    (I := Ideal.span (Set.range (imageChartEquation (universalMatrix k))))).mpr
      (Ideal.subset_span (Set.mem_range_self j))
  rw [imageChartEquation, map_sub, map_mul, sub_eq_zero] at h
  exact h

set_option maxHeartbeats 600000 in
/-- The first universal image chart is the polynomial model used in the
local center and blowup construction. -/
def universalImageChartEquivLocal : UniversalImageRing k ≃+* DKInequality.LocalFourfold.ImageChartRing k :=
  RingEquiv.ofRingHom (universalImageToLocal k) (localImageToUniversal k)
    (by
      apply ringHom_ext
      · intro r
        change universalImageToLocal k (localImageToUniversal k (C r)) = C r
        rw [localImageToUniversal, eval₂Hom_C]
        change universalImageToLocal k (Ideal.Quotient.mk _ (C (C r))) = _
        rw [universalImageToLocal_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_C]
        rfl
      · intro i
        change universalImageToLocal k (localImageToUniversal k (X i)) = X i
        rw [localImageToUniversal, eval₂Hom_X']
        fin_cases i <;>
          change universalImageToLocal k (Ideal.Quotient.mk _ _) = _
        all_goals simp [universalImageToLocal_mk, matrixCoefficientMap, modelEntry])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply ringHom_ext
      · have hC :
            ((localImageToUniversal k).comp (universalImageToLocal k)).comp
              ((Ideal.Quotient.mk _).comp C) = (Ideal.Quotient.mk _).comp C := by
          apply ringHom_ext
          · intro r
            change localImageToUniversal k (universalImageToLocal k (Ideal.Quotient.mk _ (C (C r)))) =
              Ideal.Quotient.mk _ (C (C r))
            rw [universalImageToLocal_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_C]
            exact eval₂Hom_C _ _ _
          · rintro ⟨i, j⟩
            change localImageToUniversal k (universalImageToLocal k (Ideal.Quotient.mk _ (C (X (i, j))))) =
              algebraMap _ (UniversalImageRing k) (X (i, j) : UniversalMatrixRing k)
            rw [universalImageToLocal_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_X']
            fin_cases i
            · fin_cases j
              · exact eval₂Hom_X' _ _ 0
              · exact eval₂Hom_X' _ _ 1
              · exact eval₂Hom_X' _ _ 2
            · change localImageToUniversal k (modelEntry k 1 j) =
                algebraMap _ (UniversalImageRing k) (X (1, j) : UniversalMatrixRing k)
              rw [modelEntry_relation k j]
              fin_cases j
              all_goals
                erw [map_mul]
                simp only [localImageToUniversal, eval₂Hom_X']
                exact mul_comm _ _
        exact RingHom.congr_fun hC
      · intro i
        obtain rfl : i = () := Subsingleton.elim _ _
        change localImageToUniversal k (universalImageToLocal k (Ideal.Quotient.mk _ (X ()))) =
          Ideal.Quotient.mk _ (X ())
        rw [universalImageToLocal_mk, eval₂Hom_X', localImageToUniversal, eval₂Hom_X']
        rfl)

/-- The universal image chart equivalence respects the ground field. -/
theorem universalImageChartEquivLocal_scalar (t : k) :
    universalImageChartEquivLocal k (algebraMap k (UniversalImageRing k) t) =
      algebraMap k (DKInequality.LocalFourfold.ImageChartRing k) t := by
  change universalImageToLocal k (Ideal.Quotient.mk _ (C (C t))) = _
  rw [universalImageToLocal_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_C]

/-- The first matrix coordinate on the universal image chart is nonzero. -/
theorem universalImageChart_entry_ne_zero [Nontrivial k] :
    algebraMap _ (UniversalImageRing k) (universalMatrix k 0 0) ≠ 0 := by
  intro h
  have he := congrArg (universalImageChartEquivLocal k) h
  rw [map_zero] at he
  change universalImageToLocal k (Ideal.Quotient.mk _ (C (universalMatrix k 0 0))) = 0 at he
  rw [universalImageToLocal_mk, eval₂Hom_C, matrixCoefficientMap_entry] at he
  apply MvPolynomial.X_ne_zero (R := k) (0 : Fin 4)
  exact he

/-- In the local polynomial coordinates the universal center has exactly the
two equations used in the blowup model. -/
theorem universalCenterImageChartIdeal_map_local :
    (centerImageChartIdeal (universalMatrix k)).map (universalImageChartEquivLocal k).toRingHom =
      DKInequality.LocalFourfold.centerIdealS k := by
  have hm (i : Fin 2) (j : Fin 3) :
      (universalImageChartEquivLocal k).toRingHom
        (algebraMap _ (UniversalImageRing k) (universalMatrix k i j)) =
      modelEntry k i j := by
    change universalImageToLocal k (Ideal.Quotient.mk _ (C (X (i, j)))) = _
    rw [universalImageToLocal_mk, eval₂Hom_C, matrixCoefficientMap, eval₂Hom_X']
  rw [centerImageChartIdeal, Ideal.map_map, centerCoefficientIdeal, Ideal.map_span,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp only [RingHom.comp_apply, map_add, hm]
  change Ideal.span ({X 2, X 3 * X 2, X 0 + X 3 * X 1} :
    Set (DKInequality.LocalFourfold.ImageChartRing k)) =
    Ideal.span {X 2, X 0 + X 3 * X 1}
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  · apply Ideal.span_mono
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    exact hp.imp id Or.inr

end LocalModel

end Universal

theorem firstImageCenterIdeal_on_chart (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    let e := (firstImageChartIsoOverBase k a f V v hv r hr).val
    let U := (imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val
    (centerIdeal a f).comap (e.inv ≫ U.ι) =
      Scheme.IdealSheafData.ofIdealTop ((centerCoefficientIdeal r).map
        ((Scheme.ΓSpecIso (CommRingCat.of (ImageChartQuotient r))).inv.hom.comp
          (algebraMap Γ(A, V) (ImageChartQuotient r)))) := by
  intro e U
  let b := Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (ImageChartQuotient r)))
  have h : e.inv ≫ U.ι ≫ imageIncidenceToBase a f = b ≫ V.property.fromSpec := by
    have h' := (firstImageChartIsoOverBase k a f V v hv r hr).property
    change e.hom ≫ b ≫ V.property.fromSpec = _ at h'
    rw [← h', Iso.inv_hom_id_assoc]
  rw [centerIdeal, ← Scheme.IdealSheafData.comap_comp, Category.assoc, h]
  erw [Scheme.IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop _ V.property
      (CommRingCat.ofHom (algebraMap Γ(A, V) (ImageChartQuotient r))),
    centerBaseIdeal_eq_coefficientIdeal f V v hv r hr, Ideal.map_map]
  rfl

/-- The actual image-incidence chart is the base change of the universal
first chart under the affine matrix-coefficient map. -/
def firstImageChartUniversalIso (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val).toScheme ≅
      pullback
        (Spec.map (CommRingCat.ofHom
          (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))
        (Spec.map (CommRingCat.ofHom
          (algebraMap (UniversalMatrixRing k) (ImageChartQuotient (universalMatrix k))))) :=
  (firstImageChartIsoOverBase k a f V v hv r hr).val ≪≫
    (imageChart_isPullback (incidenceBaseAlgebraMap k a V) r).isoPullback

theorem firstImageChartUniversalIso_projections (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    let e := (firstImageChartIsoOverBase k a f V v hv r hr).val
    let E := firstImageChartUniversalIso k a f V v hv r hr
    let φ := incidenceBaseAlgebraMap k a V
    E.hom ≫ pullback.fst _ _ =
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (ImageChartQuotient r))) ∧
    E.hom ≫ pullback.snd _ _ = e.hom ≫ Spec.map (CommRingCat.ofHom (imageChartCoefficientMap φ r)) := by
  intro e E φ
  unfold E firstImageChartUniversalIso
  simp only [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst,
    IsPullback.isoPullback_hom_snd]
  exact ⟨rfl, rfl⟩

theorem firstImageChartUniversalIso_over_base (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    (firstImageChartUniversalIso k a f V v hv r hr).hom ≫ pullback.fst _ _ ≫ V.property.fromSpec =
      ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ (firstImageAmbientChart k a V).val).ι ≫
        imageIncidenceToBase a f := by
  rw [← Category.assoc, (firstImageChartUniversalIso_projections k a f V v hv r hr).1, Category.assoc]
  exact (firstImageChartIsoOverBase k a f V v hv r hr).property

end DKInequality.ProjectiveFourfold
