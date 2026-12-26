module

public import DKInequality.SymmetricProjAffinePullback
public import DKInequality.ThreefoldTargetCoordinates
public import DKInequality.ThreefoldGraphEmbedding
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Equations of the center on affine charts of the ambient threefold target. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Polynomial
open scoped nonZeroDivisors

public section
noncomputable section

namespace DKInequality

universe u

private def specIdealOrderIso (R : CommRingCat.{u}) : Ideal R ≃o (Spec R).IdealSheafData :=
  ((Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.idealComapOrderIso.symm).trans
    (Scheme.IdealSheafData.equivOfIsAffine (X := Spec R)).symm.toOrderIso

private theorem specIdealOrderIso_apply (R : CommRingCat.{u}) (I : Ideal R) :
    specIdealOrderIso R I = Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom) := rfl

private theorem idealSheaf_eq_of_polynomial_reduction {R T : Type u} [CommRing R] [CommRing T]
    (φ : R →+* T) (hφ : Function.Surjective φ) {t : R} (ht : RingHom.ker φ = Ideal.span {t})
    (I : (Spec (.of R[X])).IdealSheafData)
    (hI : specIdealOrderIso (.of R[X]) (Ideal.span {C t}) ≤ I)
    (hI' : I.comap (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) =
      specIdealOrderIso (.of T[X]) (Ideal.span {Polynomial.X})) :
    I = specIdealOrderIso (.of R[X]) (Ideal.span {C t, Polynomial.X}) := by
  obtain ⟨J, rfl⟩ := (specIdealOrderIso (.of R[X])).surjective I
  let ψ := Polynomial.mapRingHom φ
  have hψ : Function.Surjective ψ := Polynomial.map_surjective φ hφ
  have hker : RingHom.ker ψ = Ideal.span {C t} := by
    dsimp only [ψ]
    rw [Polynomial.ker_mapRingHom, ht, Ideal.map_span, Set.image_singleton]
  have hle : RingHom.ker ψ ≤ J := hker.symm ▸ (specIdealOrderIso (.of R[X])).le_iff_le.mp hI
  have hJ' : J.map ψ = Ideal.span {Polynomial.X} := by
    apply (specIdealOrderIso (.of T[X])).injective
    rw [← hI', specIdealOrderIso_apply, specIdealOrderIso_apply,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    rfl
  congr 1
  calc
    J = (J.map ψ).comap ψ := by
      rw [Ideal.comap_map_of_surjective ψ hψ, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hle]
    _ = RingHom.ker ((evalRingHom (0 : T)).comp ψ) := by
      rw [← RingHom.comap_ker, hJ', ker_evalRingHom, map_zero, sub_zero]
    _ = _ := ker_polynomial_reduce_eval_zero φ ht

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

local notation "B" => threefoldBlownUpBase o
local notation "E" => threefoldExceptional o
local notation "i" => threefoldExceptionalι o

variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

set_option quotPrecheck false
local notation "V" => (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ :
  FiniteLocallyFreeSheaf B)
local notation "Q" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V))
local notation "Q₀" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj
  (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o)))
local notation "F" => ((QuasicoherentSheaf.pullback i).obj Q)
local notation "F₀" => ((QuasicoherentSheaf.pullback i).obj Q₀)

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial chart of the ambient target defined by the basis `v`. -/
@[expose] def threefoldTargetPolynomialChartι (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)) (j : Fin 2) :
    let R := Γ(B, U.toOpens)
    Spec (.of R[X]) ⟶ threefoldTarget o m a b hV :=
  projectiveLine.polynomialChartι _ j ≫ (symmetricBasisProjIso Q U v).inv ≫
    (threefoldTargetAlgebra o m a b hV).obj.relativeProjCover.f U

set_option backward.isDefEq.respectTransparency false in
instance (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)) (j : Fin 2) :
    IsOpenImmersion (threefoldTargetPolynomialChartι o m a b hV U v j) := by
  unfold threefoldTargetPolynomialChartι
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem threefoldTargetPolynomialChartι_over (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)) (j : Fin 2) :
    threefoldTargetPolynomialChartι o m a b hV U v j ≫ threefoldTargetProjection o m a b hV =
      Spec.map (CommRingCat.ofHom (C : Γ(B, U.toOpens) →+* (Γ(B, U.toOpens))[X])) ≫
        U.property.fromSpec := by
  let R := Γ(B, U.toOpens)
  let A := threefoldTargetAlgebra o m a b hV
  let d := symmetricBasisProjIso Q U v
  have hd : d.hom ≫ (projectiveLine R ↘ Spec (.of R)) = Proj.toSpecCoeff
      (A.obj.gradedSectionsGrading U.toOpens) := by
    change ((symmetricSectionsProjIso Q U.property).hom ≫
      (Proj.symmetricAlgebraMapIso R v.equivFun.symm).hom) ≫ (projectiveLine R ↘ Spec (.of R)) = _
    rw [Category.assoc, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    erw [Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over Q U.property
  change (projectiveLine.polynomialChartι R j ≫ d.inv ≫ A.obj.relativeProjCover.f U) ≫
    A.obj.relativeProjToBase = _
  simp only [Category.assoc, CommMon.relativeProjCover_f_relativeProjToBase, ← hd,
    Iso.inv_hom_id_assoc, projectiveLine.polynomialChartι_over_assoc, Polynomial.algebraMap_eq]

set_option backward.isDefEq.respectTransparency false in
/-- The two polynomial charts cover the projective bundle over the affine base chart. -/
theorem threefoldTargetPolynomialCharts_cover (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (y : threefoldTarget o m a b hV) (hy : threefoldTargetProjection o m a b hV y ∈ U.toOpens) :
    ∃ l : Fin 2, y ∈ Set.range (threefoldTargetPolynomialChartι o m a b hV U v l) := by
  let R := Γ(B, U.toOpens)
  let A := (threefoldTargetAlgebra o m a b hV).obj
  let d := symmetricBasisProjIso Q U v
  have hy' : y ∈ (A.relativeProjCover.f U).opensRange :=
    (A.relativeProjToBase_preimage U).le hy
  obtain ⟨z, rfl⟩ := (show y ∈ Set.range (A.relativeProjCover.f U) from hy')
  have hz : d.hom z ∈ Set.range (projectiveLine.polynomialChartι R 0) ∪
      Set.range (projectiveLine.polynomialChartι R 1) := by
    rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]
    exact Set.mem_univ _
  have hd : d.inv (d.hom z) = z := by
    change (d.hom ≫ d.inv) z = z
    rw [Iso.hom_inv_id]
    rfl
  obtain (⟨x, hx⟩ | ⟨x, hx⟩) := hz
  · refine ⟨0, x, ?_⟩
    change A.relativeProjCover.f U (d.inv (projectiveLine.polynomialChartι R 0 x)) =
      A.relativeProjCover.f U z
    rw [hx, hd]
  · refine ⟨1, x, ?_⟩
    change A.relativeProjCover.f U (d.inv (projectiveLine.polynomialChartι R 1 x)) =
      A.relativeProjCover.f U z
    rw [hx, hd]

set_option backward.isDefEq.respectTransparency false in
theorem threefoldTargetExceptionalPolynomialChartι_comp (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (i) U).toOpens)
      Γ((F).obj, (affinePreimageChart (i) U).toOpens))
    (hw : ∀ j, w j = pullbackQuasicoherentSection (i) Q (v j)) (j : Fin 2) :
    threefoldTargetExceptionalPolynomialChartι o m a b hV (affinePreimageChart (i) U) w j ≫
        threefoldTargetExceptionalι o m a b hV =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ((i).app U.toOpens).hom)) ≫
        threefoldTargetPolynomialChartι o m a b hV U v j := by
  rw [threefoldTargetExceptionalι_eq_comparison]
  simp only [threefoldTargetExceptionalPolynomialChartι, threefoldTargetPolynomialChartι, Category.assoc]
  exact symmetricBasisProjIso_affinePullback_polynomialChart (i) Q U v w hw j

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- On an ambient affine chart with adapted bases, `C` is defined by `(t,X)`,
where `t` is the specified Cartier equation of the exceptional divisor. -/
theorem threefoldTargetCenterIdeal_secondChart (U : (B).AffineZariskiSite)
    (t : Γ(B, U.toOpens)) (ht : (threefoldExceptionalIdeal o).ideal ⟨U.toOpens, U.property⟩ = Ideal.span {t})
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w₀ : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (i) U).toOpens)
      Γ((F₀).obj, (affinePreimageChart (i) U).toOpens))
    (w : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (i) U).toOpens)
      Γ((F).obj, (affinePreimageChart (i) U).toOpens))
    (hw : ∀ j, w j = pullbackQuasicoherentSection (i) Q (v j))
    (hw₀ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      (affinePreimageChart (i) U).toOpens (w₀ 0) = w 0)
    (hw₁ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      (affinePreimageChart (i) U).toOpens (w₀ 1) = 0) :
    let R := Γ(B, U.toOpens)
    (threefoldTargetCenterIdeal o m a b hV).comap (threefoldTargetPolynomialChartι o m a b hV U v 1) =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map
        (Scheme.ΓSpecIso (.of R[X])).inv.hom) := by
  intro R
  let θ := threefoldTargetPolynomialChartι o m a b hV U v 1
  let U' := affinePreimageChart (i) U
  let θE := threefoldTargetExceptionalPolynomialChartι o m a b hV U' w 1
  let φ := ((i).app U.toOpens).hom
  let j := threefoldTargetExceptionalι o m a b hV
  let I := threefoldTargetCenterIdeal o m a b hV
  have hφ : Function.Surjective φ := (threefoldExceptionalIdeal o).subschemeι_app_surjective ⟨U.toOpens, U.property⟩
  have hker : RingHom.ker φ = Ideal.span {t} :=
    ((threefoldExceptionalIdeal o).ker_subschemeι_app ⟨U.toOpens, U.property⟩).trans ht
  change I.comap θ = specIdealOrderIso (.of R[X]) (Ideal.span {C t, Polynomial.X})
  apply idealSheaf_eq_of_polynomial_reduction φ hφ hker
  · have hJ : j.ker.comap θ = specIdealOrderIso (.of R[X]) (Ideal.span {C t}) := by
      rw [threefoldTargetExceptional_ker, ← Scheme.IdealSheafData.comap_comp]
      erw [threefoldTargetPolynomialChartι_over o m a b hV U v 1,
        Scheme.IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop _ U.property]
      rw [ht, Ideal.map_span, Set.image_singleton, specIdealOrderIso_apply]
      rfl
    rw [← hJ]
    exact Scheme.IdealSheafData.comap_mono θ (threefoldTargetExceptional_ker_le_centerIdeal o m a b hV)
  · have hθ : θE ≫ j = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫ θ :=
      threefoldTargetExceptionalPolynomialChartι_comp o m a b hV U v w hw 1
    rw [← Scheme.IdealSheafData.comap_comp, ← hθ, Scheme.IdealSheafData.comap_comp,
      threefoldTargetCenterIdeal_comap_exceptional]
    exact threefoldTargetCenterExceptionalIdeal_secondChart o m a b hV U' w₀ w hw₀ hw₁

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The adapted second chart contains the target center over its base chart. -/
theorem threefoldTargetCenter_mem_secondChart (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w₀ : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (i) U).toOpens)
      Γ((F₀).obj, (affinePreimageChart (i) U).toOpens))
    (w : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (i) U).toOpens)
      Γ((F).obj, (affinePreimageChart (i) U).toOpens))
    (hw : ∀ j, w j = pullbackQuasicoherentSection (i) Q (v j))
    (hw₀ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      (affinePreimageChart (i) U).toOpens (w₀ 0) = w 0)
    (hw₁ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      (affinePreimageChart (i) U).toOpens (w₀ 1) = 0)
    (y : threefoldTargetCenter o m a b hV)
    (hU : (i) (threefoldTargetCenterProjection o m a b hV y) ∈ U.toOpens) :
    threefoldTargetCenterι o m a b hV y ∈ (threefoldTargetPolynomialChartι o m a b hV U v 1).opensRange := by
  let U' := affinePreimageChart (i) U
  let T := Γ(E, U'.toOpens)
  let A := ((gradedSymmetricAlgebra E).obj F).obj
  let D := ((gradedSymmetricAlgebra E).obj (threefoldTargetCenterQuotient o m a b hV)).obj
  let θ := threefoldTargetPolynomialChartι o m a b hV U v 1
  let n := Proj.toSpecCoeff (D.gradedSectionsGrading U'.toOpens)
  let zeroSection := Spec.map (CommRingCat.ofHom (evalRingHom (0 : T)))
  let ψ := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ((i).app U.toOpens).hom))
  have hy : y ∈ (D.relativeProjCover.f U').opensRange :=
    (D.relativeProjToBase_preimage U').le hU
  obtain ⟨z, hz⟩ := (show y ∈ Set.range (D.relativeProjCover.f U') from hy)
  have hC : D.relativeProjCover.f U' ≫ threefoldTargetCenterι o m a b hV = n ≫ zeroSection ≫ ψ ≫ θ := by
    obtain ⟨_, h⟩ := threefoldTargetCenterExceptionalι_chart o m a b hV U' w₀ w hw₀ hw₁
    have h' := congrArg (· ≫ threefoldTargetExceptionalι o m a b hV) h.w
    simp only [Category.assoc] at h'
    refine h'.trans ?_
    rw [projectiveLine.infinitySection_def]
    have hc' := threefoldTargetExceptionalPolynomialChartι_comp o m a b hV U v w hw 1
    dsimp only [threefoldTargetExceptionalPolynomialChartι] at hc'
    simp only [Category.assoc] at hc' ⊢
    rw [hc']
  refine ⟨(n ≫ zeroSection ≫ ψ) z, ?_⟩
  change θ ((n ≫ zeroSection ≫ ψ) z) = threefoldTargetCenterι o m a b hV y
  calc
    _ = (n ≫ zeroSection ≫ ψ ≫ θ) z := by simp only [Scheme.Hom.comp_apply]
    _ = (D.relativeProjCover.f U' ≫ threefoldTargetCenterι o m a b hV) z :=
      congrArg (fun (g : D.relativeProjCover.X U' ⟶ threefoldTarget o m a b hV) ↦ g z) hC.symm
    _ = _ := by rw [Scheme.Hom.comp_apply, hz]

set_option backward.isDefEq.respectTransparency false in
/-- When the adapted second chart contains the center with equation `(t,X)`,
the first chart lies in the complement of the center. -/
theorem threefoldTargetCenterIdeal_firstChart (U : (B).AffineZariskiSite) (t : Γ(B, U.toOpens))
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (hJ : (threefoldTargetCenterIdeal o m a b hV).comap (threefoldTargetPolynomialChartι o m a b hV U v 1) =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, X} : Set (Γ(B, U.toOpens))[X])).map
        (Scheme.ΓSpecIso (.of (Γ(B, U.toOpens))[X])).inv.hom))
    (hmem : ∀ y : threefoldTargetCenter o m a b hV,
      (i) (threefoldTargetCenterProjection o m a b hV y) ∈ U.toOpens →
      threefoldTargetCenterι o m a b hV y ∈ (threefoldTargetPolynomialChartι o m a b hV U v 1).opensRange) :
    (threefoldTargetCenterIdeal o m a b hV).comap (threefoldTargetPolynomialChartι o m a b hV U v 0) = ⊤ := by
  let R := Γ(B, U.toOpens)
  let A := (threefoldTargetAlgebra o m a b hV).obj
  let α := (symmetricBasisProjIso Q U v).inv ≫ A.relativeProjCover.f U
  let θ₀ := threefoldTargetPolynomialChartι o m a b hV U v 0
  let θ₁ := threefoldTargetPolynomialChartι o m a b hV U v 1
  let j := threefoldTargetCenterι o m a b hV
  let π := threefoldTargetProjection o m a b hV
  let J := threefoldTargetCenterIdeal o m a b hV
  have hJ' : (J.support : Set _) = Set.range j :=
    threefoldTargetCenterIdeal_support o m a b hV
  apply (Scheme.IdealSheafData.comap_eq_top_iff J θ₀).mpr
  apply le_antisymm le_top
  intro x _
  change θ₀ x ∉ (J.support : Set _)
  intro hx
  obtain ⟨y, hy⟩ := hJ'.le hx
  have hyU : i (threefoldTargetCenterProjection o m a b hV y) ∈ U.toOpens := by
    change (threefoldTargetCenterProjection o m a b hV ≫ i) y ∈ U.toOpens
    rw [← threefoldTargetCenterι_over o m a b hV, Scheme.Hom.comp_apply]
    change π (j y) ∈ U.toOpens
    rw [hy, ← Scheme.Hom.comp_apply, threefoldTargetPolynomialChartι_over o m a b hV U v 0,
      Scheme.Hom.comp_apply]
    exact U.property.range_fromSpec.le ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := (show j y ∈ Set.range θ₁ from hmem y hyU)
  have hzJ : z ∈ (J.comap θ₁).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change θ₁ z ∈ J.support
    rwa [hz, hy]
  have hX : (X : R[X]) ∈ z.asIdeal := by
    change z ∈ ((J.comap θ₁).support : Set _) at hzJ
    rw [hJ, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus,
      PrimeSpectrum.mem_zeroLocus] at hzJ
    exact hzJ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
  have hai : Function.Injective α := α.isOpenEmbedding.injective
  have heq : α (projectiveLine.polynomialChartι R 1 z) = α (projectiveLine.polynomialChartι R 0 x) :=
    hz.trans hy
  have hr : projectiveLine.polynomialChartι R 1 z ∈ Set.range (projectiveLine.polynomialChartι R 0) :=
    ⟨x, (hai heq).symm⟩
  exact ((projectiveLine.polynomialChartι_mem_range_iff R 1 z).mp hr) hX

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The ambient polynomial charts with center equation `(t,X)` contain every
point of the actual center. -/
theorem threefoldTargetCenter_exists_ambientChart_equation
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (y : threefoldTargetCenter o m a b hV) :
    ∃ (U : (B).AffineZariskiSite) (t : Γ(B, U.toOpens))
      (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens)),
      t ∈ Γ(B, U.toOpens)⁰ ∧ (threefoldExceptionalIdeal o).ideal ⟨U.toOpens, U.property⟩ = Ideal.span {t} ∧
      let R := Γ(B, U.toOpens)
      let θ := threefoldTargetPolynomialChartι o m a b hV U v 1
      threefoldTargetCenterι o m a b hV y ∈ θ.opensRange ∧
      (threefoldTargetCenterIdeal o m a b hV).comap θ =
        Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map
          (Scheme.ΓSpecIso (.of R[X])).inv.hom) := by
  let e := threefoldTargetCenterProjection o m a b hV y
  obtain ⟨U, hU, c, hc⟩ :=
    threefoldElementaryKernel_exists_CartierChart o (threefoldExceptionalTwist o m) a b hab ((i) e)
  let U₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
  let U' := affinePreimageChart (i) U₀
  obtain ⟨v₀, v, w₀, w, _, _, _, hw, hw₀, hw₁⟩ :=
    threefoldResidualDualInclusion_exists_bases o m a b hV U c hc
  refine ⟨U₀, c.t, v, c.regular, hc, ?_,
    threefoldTargetCenterIdeal_secondChart o m a b hV U₀ c.t hc v w₀ w hw hw₀ hw₁⟩
  exact threefoldTargetCenter_mem_secondChart o m a b hV U₀ v w₀ w hw hw₀ hw₁ y hU

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Over a chart with the actual ideal `(t,X)`, the blowup is the
affine Rees blowup used in the elementary-transformation graph model. -/
theorem elementaryCenterBlowup_chart {Y : Scheme.{u}} (J : Y.IdealSheafData) {R : Type u} [CommRing R] (t : R)
    (θ : Spec (.of R[X]) ⟶ Y) [IsOpenImmersion θ]
    (hθ : J.comap θ =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map
        (Scheme.ΓSpecIso (.of R[X])).inv.hom)) :
    ∃ ℓ : Proj (reesAlgebra.grade (elementaryCenter t)) ⟶ J.blowup,
      IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (elementaryCenter t))) ℓ θ
        J.blowupToBase := by
  let U := θ.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange θ
  have hle : Set.range θ ⊆ U := le_rfl
  obtain ⟨φ, hφ⟩ := hU.exists_SpecMap_comp_fromSpec_eq θ hle
  have ho : IsOpenImmersion (Spec.map φ) := by
    have h : IsOpenImmersion (Spec.map φ ≫ hU.fromSpec) := hφ.symm ▸ inferInstance
    exact IsOpenImmersion.of_comp _ hU.fromSpec
  have htop : (Spec.map φ).opensRange = ⊤ := by
    apply top_unique
    intro x _
    have hx : hU.fromSpec x ∈ U := by
      change hU.fromSpec x ∈ (U : Set (Y))
      rw [← hU.range_fromSpec]
      exact Set.mem_range_self x
    obtain ⟨z, hz⟩ := hx
    refine ⟨z, hU.fromSpec.isOpenEmbedding.injective ?_⟩
    exact ((congrArg (fun f ↦ f z) hφ)).trans hz
  have hIso : IsIso (Spec.map φ) := isIso_of_isOpenImmersion_of_opensRange_eq_top _ htop
  let _ : Algebra Γ(Y, U) R[X] := φ.hom.toAlgebra
  have hFlat : Flat (Spec.map φ) := inferInstance
  have : Module.Flat Γ(Y, U) R[X] :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp hFlat
  let L := J.ideal ⟨U, hU⟩
  have heq : L.map (algebraMap Γ(Y, U) R[X]) = elementaryCenter t := by
    apply (specIdealOrderIso (.of R[X])).injective
    have h := Scheme.IdealSheafData.comap_SpecMap_fromSpec_eq_ofIdealTop J hU φ
    rw [hφ] at h
    rw [specIdealOrderIso_apply, specIdealOrderIso_apply]
    refine h.symm.trans (hθ.trans ?_)
    congr 2
    exact congrArg Ideal.span (Set.pair_comm _ _)
  have h₁ := TauCeti.AlgebraicGeometry.isPullback_affineBlowup_of_flat L R[X]
  have h₂ := J.isPullback_blowupChart_fromSpec hU
  have h₃ := h₁.paste_horiz h₂.flip
  have hφ' : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) R[X])) ≫
      hU.fromSpec = θ := hφ
  erw [hφ'] at h₃
  have hex : ∃ ℓ : Proj (reesAlgebra.grade (L.map (algebraMap Γ(Y, U) R[X]))) ⟶
      J.blowup, IsPullback (Proj.toSpecCoeff (reesAlgebra.grade
        (L.map (algebraMap Γ(Y, U) R[X])))) ℓ θ J.blowupToBase :=
    ⟨_, h₃.flip⟩
  rw [heq] at hex
  exact hex

set_option backward.isDefEq.respectTransparency false in
/-- The local graph closure of `[X:t]` is the affine restriction of the actual
target-center blowup, with its projection to the ambient target chart. -/
theorem elementaryCenterBlowup_graphChart {Y : Scheme.{u}} (J : Y.IdealSheafData) {R : Type u} [CommRing R] (t : R) (ht : t ∈ R⁰)
    (θ : Spec (.of R[X]) ⟶ Y) [IsOpenImmersion θ]
    (hθ : J.comap θ =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map
        (Scheme.ΓSpecIso (.of R[X])).inv.hom)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U := elementaryGraphInvertibleOpen t
    let g := elementaryGraphOnInvertibleOpenOverBase t
    let h := elementaryGraphOnInvertibleOpenOverBase_over t
    ∃ ℓ : graphClosure f q U g h ⟶ J.blowup,
      IsPullback (graphClosureFst f q U g h) ℓ θ J.blowupToBase := by
  intro f q U g h
  obtain ⟨ρ, hρ⟩ := elementaryCenterBlowup_chart J t θ hθ
  obtain ⟨e, he, _⟩ := elementaryGraph_blownUpGraphClosure t ht
  refine ⟨e.inv ≫ ρ, hρ.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ (by simp) (by simp) (by simp)⟩
  simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
  rw [← he, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem threefoldTargetCenterBlowup_chart {R : Type u} [CommRing R] (t : R)
    (θ : Spec (.of R[X]) ⟶ threefoldTarget o m a b hV) [IsOpenImmersion θ]
    (hθ : (threefoldTargetCenterIdeal o m a b hV).comap θ =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map
        (Scheme.ΓSpecIso (.of R[X])).inv.hom)) :
    ∃ ℓ : Proj (reesAlgebra.grade (elementaryCenter t)) ⟶ (threefoldTargetCenterIdeal o m a b hV).blowup,
      IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (elementaryCenter t))) ℓ θ
        (threefoldTargetCenterIdeal o m a b hV).blowupToBase :=
  elementaryCenterBlowup_chart (threefoldTargetCenterIdeal o m a b hV) t θ hθ

set_option backward.isDefEq.respectTransparency false in
theorem threefoldTargetCenterBlowup_graphChart {R : Type u} [CommRing R] (t : R) (ht : t ∈ R⁰)
    (θ : Spec (.of R[X]) ⟶ threefoldTarget o m a b hV) [IsOpenImmersion θ]
    (hθ : (threefoldTargetCenterIdeal o m a b hV).comap θ =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map
        (Scheme.ΓSpecIso (.of R[X])).inv.hom)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U := elementaryGraphInvertibleOpen t
    let g := elementaryGraphOnInvertibleOpenOverBase t
    let h := elementaryGraphOnInvertibleOpenOverBase_over t
    ∃ ℓ : graphClosure f q U g h ⟶ (threefoldTargetCenterIdeal o m a b hV).blowup,
      IsPullback (graphClosureFst f q U g h) ℓ θ (threefoldTargetCenterIdeal o m a b hV).blowupToBase :=
  elementaryCenterBlowup_graphChart (threefoldTargetCenterIdeal o m a b hV) t ht θ hθ

end DKInequality
