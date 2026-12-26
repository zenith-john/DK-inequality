module

public import DKInequality.FourfoldVertexChart
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! The first row-incidence chart without a unit-pivot restriction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {R : Type} [CommRing R]

@[expose] def rowChartEquation (r : Fin 2 → Fin 3 → R) (q : Fin 2 × Fin 3 × Fin 3) :
    MvPolynomial (Fin 2) R :=
  C (r q.1 q.2.1) * firstRowCoordinates q.2.2 -
    C (r q.1 q.2.2) * firstRowCoordinates q.2.1

abbrev RowChartQuotient (r : Fin 2 → Fin 3 → R) :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span (Set.range (rowChartEquation r))

variable (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- The first affine chart of the row incidence scheme as a polynomial quotient
over an affine trivialization of the matrix line bundle. -/
def firstRowChartIsoOverBase (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k 0 a V).val
    { E : U.toScheme ≅ Spec (CommRingCat.of (RowChartQuotient r)) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (RowChartQuotient r))) ≫
          V.property.fromSpec = U.ι ≫ rowIncidenceToBase a f } := by
  intro U₀
  let U := rowAmbientChartAt k 0 a V
  let b := incidenceBaseProjection a 2
  let p := incidenceProjectiveProjection a 2
  let W := projectiveChartAt k 2 0
  let g := projectiveHomogeneousCoordinate k 2 0
  let Q := projectiveOOne k 2
  let t : Γ(Q.obj, W) := Proj.twistingSheaf.chartGenerator 1 g.val g.property W.val le_rfl
  let K := incidenceLineBundle a L 2
  let L' := (InvertibleSheaf.pullback b).obj L
  let Q' := (InvertibleSheaf.pullback p).obj Q
  let hV := incidenceAmbientChartAt_le_base k 2 0 a V
  let hP := incidenceAmbientChartAt_le_projective k 2 0 a V
  let x := b.pullbackSectionsLE L.obj V.val U.val hV v
  let y := p.pullbackSectionsLE Q.obj W.val U.val hP t
  let w : Γ(K.obj, U) :=
    (InvertibleSheaf.tensorProductObjIso L' Q').inv.app U (Scheme.Modules.tmulRight L'.obj y x)
  have ht : Q.obj.nonvanishingLocus t = W.val :=
    Proj.twistingSheaf.nonvanishingLocus_chartGenerator 1 g.property W.val le_rfl
  have hx := nonvanishingLocus_pullback_affine_frame b L V U hV v hv
  have hy := nonvanishingLocus_pullback_affine_frame p Q W U hP t ht
  have hs : K.obj.nonvanishingLocus w = U.val := by
    have h := nonvanishingLocus_tensorSectionOn (L := L') (M := Q') x y
    change _ = _ ⊓ _ at h
    rw [hx, hy, inf_idem] at h
    exact h
  have hw (S : _) (i : S ⟶ U.val) :
      Function.Bijective fun c : Γ(projectiveSpaceProduct a 2, S) ↦
        c • K.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 U.val)).mp hs.ge S i
  let frame := normalizedDualFrameOfGenerator K U w hw
  have hnorm := normalizedDualFrameOfGenerator_pairing K U w hw
  let e := incidenceAmbientChartRingIsoAt k 2 0 a V
  have hm (i : Fin 2) (j l : Fin 3) :
      e (sectionCoefficient K (incidenceMonomial a 2 (f i j) l) U frame) =
        C (r i j) * firstRowCoordinates l := by
    have h := incidenceMonomial_coefficient_onChart k a 2 0 (f i j) l V.val U hV hP v
      (r i j) (hr i j) frame hnorm
    have hratio := incidenceAmbientChartRingIsoAt_ratio k 2 0 a V l
    have hzero : projectivePivotIndex (0 : Fin 3) l = l := by simp [projectivePivotIndex]
    rw [hzero, normalizedProjectiveCoordinates_two] at hratio
    erw [h, map_mul, incidenceAmbientChartRingIsoAt_base, hratio]
  have hcoeff (q : Fin 2 × Fin 3 × Fin 3) :
      e (sectionCoefficient K (rowIncidenceEquation a f q) U frame) = rowChartEquation r q := by
    rw [rowIncidenceEquation, sectionCoefficient_sub, map_sub, hm, hm]
    rfl
  let P (I : (projectiveSpaceProduct a 2).IdealSheafData) :=
    { E : (I.subschemeι ⁻¹ᵁ U.val).toScheme ≅ Spec (CommRingCat.of (RowChartQuotient r)) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (RowChartQuotient r))) ≫
          V.property.fromSpec = (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι ≫ b }
  change P (rowIncidenceIdeal a f)
  rw [rowIncidenceIdeal_eq_iSup]
  exact sectionFamily_affineChartIsoOverBase K (rowIncidenceEquation a f) U frame e
    (rowChartEquation r) hcoeff b V hV (incidenceAmbientChartRingIsoAt_base k 2 0 a V) (AlgEquiv.refl)

theorem universalRowChartIdeal_map {K S : Type} [CommRing K] [CommRing S] (α : K →+* S)
    (r : Fin 2 → Fin 3 → S) :
    (Ideal.span (Set.range (rowChartEquation (universalMatrix K)))).map
        (MvPolynomial.map (σ := Fin 2) (matrixCoefficientMap α r)) =
      Ideal.span (Set.range (rowChartEquation r)) := by
  have hcoords (i : Fin 3) :
      MvPolynomial.map (matrixCoefficientMap α r) (firstRowCoordinates i) = firstRowCoordinates i := by
    fin_cases i <;> simp [firstRowCoordinates]
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg (Ideal.span ∘ Set.range) (funext fun q ↦ by
    simp [rowChartEquation, hcoords])

def rowChartCoefficientMap {K S : Type} [CommRing K] [CommRing S] (α : K →+* S)
    (r : Fin 2 → Fin 3 → S) :
    RowChartQuotient (universalMatrix K) →+* RowChartQuotient r :=
  Ideal.quotientMap _ (MvPolynomial.map (σ := Fin 2) (matrixCoefficientMap α r))
    ((Ideal.le_comap_map).trans_eq (congrArg (Ideal.comap _) (universalRowChartIdeal_map α r)))

set_option backward.isDefEq.respectTransparency false in
theorem rowChart_isPullback {K S : Type} [CommRing K] [CommRing S] (α : K →+* S)
    (r : Fin 2 → Fin 3 → S) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S (RowChartQuotient r))))
      (Spec.map (CommRingCat.ofHom (rowChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (UniversalMatrixRing K) (RowChartQuotient (universalMatrix K))))) := by
  let φ := MvPolynomial.map (σ := Fin 2) (matrixCoefficientMap α r)
  let J := Ideal.span (Set.range (rowChartEquation (universalMatrix K)))
  let I := Ideal.span (Set.range (rowChartEquation r))
  have h (D : Ideal (MvPolynomial (Fin 2) S)) (hI : D = J.map φ) :
      IsPullback
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)))
        (Spec.map (CommRingCat.ofHom (Ideal.quotientMap D φ
          ((Ideal.le_comap_map).trans_eq (congrArg (Ideal.comap φ) hI.symm)))))
        (Spec.map (CommRingCat.ofHom φ))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) := by
    subst D
    exact isPullback_Spec_quotientMap φ J
  have hs := (h I (universalRowChartIdeal_map α r).symm).paste_horiz
    (isPullback_Spec_polynomialMap (matrixCoefficientMap α r) (Fin 2))
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  exact hs

/-- The actual first row-incidence chart is the base change of the
corresponding universal chart along the affine matrix-coefficient map. -/
def firstRowChartUniversalIso (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    ((rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k 0 a V).val).toScheme ≅
      pullback
        (Spec.map (CommRingCat.ofHom
          (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))
        (Spec.map (CommRingCat.ofHom
          (algebraMap (UniversalMatrixRing k) (RowChartQuotient (universalMatrix k))))) :=
  (firstRowChartIsoOverBase k a f V v hv r hr).val ≪≫
    (rowChart_isPullback (incidenceBaseAlgebraMap k a V) r).isoPullback

end DKInequality.ProjectiveFourfold
