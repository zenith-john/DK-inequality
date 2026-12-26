module

public import DKInequality.DerivedAffineSupport
public import DKInequality.FourfoldCenter
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Noetherian

/-! The blowup of the `s = 1` incidence chart along the center of the local example. -/

open AlgebraicGeometry CategoryTheory MvPolynomial

@[expose] public section
noncomputable section

namespace DKInequality.LocalFourfold

variable (k : Type) [Field k]

theorem smoothSpec_of_polynomialEquiv {A : Type} [CommRing A] [Algebra k A]
    {n : ℕ} (e : A ≃ₐ[k] MvPolynomial (Fin n) k) :
    SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  have h := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k (Fin n)
  rw [Nat.card_fin] at h
  have : Algebra.IsStandardSmoothOfRelativeDimension n k A := .of_algEquiv n e.symm
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr inferInstance)

/-- Each image-line incidence chart is smooth of dimension four. -/
theorem imageChart_smooth :
    SmoothOfRelativeDimension 4 (Spec.map (CommRingCat.ofHom (algebraMap k (ImageChartRing k)))) :=
  smoothSpec_of_polynomialEquiv k (AlgEquiv.refl)

/-- The center in the first incidence chart is smooth of dimension two. -/
theorem centerChartS_smooth :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap k (ImageChartRing k ⧸ centerIdealS k)))) :=
  smoothSpec_of_polynomialEquiv k (centerChartEquivS k)

/-- The center in the second incidence chart is smooth of dimension two. -/
theorem centerChartT_smooth :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap k (ImageChartRing k ⧸ centerIdealT k)))) :=
  smoothSpec_of_polynomialEquiv k (centerChartEquivT k)

theorem centerIdealS_le_vertex_pullback :
    centerIdealS k ≤ (vertexIdeal k).map (coneToImageChart k).toRingHom := by
  rw [centerIdealS, image_chart_vertex_ideal, Ideal.span_le]
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · exact Ideal.subset_span (by simp)
  · exact Ideal.add_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- The ideal sheaf of the specified center on the actual affine incidence chart. -/
def centerSheafS : (Spec (.of (ImageChartRing k))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((centerIdealS k).map (Scheme.ΓSpecIso (.of (ImageChartRing k))).inv.hom)

/-- The open chart of the local example obtained by blowing up the center on `s = 1`. -/
abbrev imageChartBlowupS : Scheme := (centerSheafS k).blowup

/-- The blowup morphism of the image-line chart is proper. -/
theorem imageChartBlowupS_proper : IsProper (centerSheafS k).blowupToBase := by
  have : IsNoetherianRing (ImageChartRing k) := inferInstance
  infer_instance

/-- The pulled-back center defines an effective Cartier divisor on the blowup. -/
theorem imageChartBlowupS_exceptional_cartier :
    ((centerSheafS k).comap (centerSheafS k).blowupToBase).IsEffectiveCartier :=
  (centerSheafS k).isEffectiveCartier_comap_blowupToBase

/-- The first chart blowup is a modification. Its target open contains the generic point,
and the preimage is dense by effectivity of the exceptional Cartier divisor. -/
theorem imageChartBlowupS_modification : TauCeti.AlgebraicGeometry.IsModification
    (centerSheafS k).blowupToBase := by
  let J := centerSheafS k
  let U := J.support.compl
  let p := J.blowupToBase
  have : IsProper p := imageChartBlowupS_proper k
  have : IsNoetherian (imageChartBlowupS k) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p
  refine ⟨⟨U, ?_, ?_, inferInstance⟩⟩
  · apply U.isOpen.dense
    let η : PrimeSpectrum (ImageChartRing k) := ⟨⊥, inferInstance⟩
    refine ⟨η, ?_⟩
    change η ∉ ((centerSheafS k).support : Set (Spec (.of (ImageChartRing k))))
    rw [centerSheafS, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
    change η ∉ PrimeSpectrum.zeroLocus _
    rw [PrimeSpectrum.mem_zeroLocus]
    intro hη
    have hX : MvPolynomial.X 2 ∈ centerIdealS k := by
      rw [centerIdealS]
      exact Ideal.subset_span (by simp)
    have hz : (MvPolynomial.X 2 : ImageChartRing k) ∈ (⊥ : Ideal (ImageChartRing k)) :=
      hη (Ideal.mem_map_of_mem _ hX)
    exact MvPolynomial.X_ne_zero 2 (Ideal.mem_bot.mp hz)
  · have himm :=
      (imageChartBlowupS_exceptional_cartier k).isSchemeTheoreticallyDominant_support_compl_ι
    rw [Scheme.IdealSheafData.compl_support_comap] at himm
    have : IsSchemeTheoreticallyDominant (p ⁻¹ᵁ U).ι := himm
    simpa only [DenseRange, Scheme.Opens.range_ι] using (p ⁻¹ᵁ U).ι.denseRange

/-- The contraction of this blowup chart to the affine matrix cone. -/
def imageChartBlowupSToCone : imageChartBlowupS k ⟶ cone k :=
  (centerSheafS k).blowupToBase ≫ imageChartToCone k

/-- The structure map of the determinantal cone over the ground field. -/
def coneToGroundField : cone k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (ConeRing k)))

/-- Every exceptional object on the concrete blowup chart has its cohomology stalks
in one closed fiber of the map to the determinantal cone. -/
theorem imageChartBlowupS_exceptional_fiber [HasDerivedCategory (imageChartBlowupS k).Modules]
    {Q : CoherentDerived (imageChartBlowupS k)}
    (hQ : let _ := schemeGroundFieldLinear (imageChartBlowupSToCone k ≫ coneToGroundField k)
      IsExceptional k Q) :
    ∃ y : cone k, IsClosed ({y} : Set (cone k)) ∧
      ∀ (n : ℤ) (x : imageChartBlowupS k),
        let M := (DerivedCategory.homologyFunctor (imageChartBlowupS k).Modules n).obj Q.obj
        Nontrivial (M.presheaf.stalk x) → imageChartBlowupSToCone k x = y := by
  have : IsAffine (cone k) := by unfold cone; infer_instance
  exact exceptional_coherentDerived_has_affine_fiber
    (imageChartBlowupSToCone k) (coneToGroundField k) hQ

end DKInequality.LocalFourfold
