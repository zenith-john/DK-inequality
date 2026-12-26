module

public import TauCeti.RingTheory.Ideal.AffineBlowup
public import TauCeti.RingTheory.Node.Flat
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Compactification.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The two nontrivial affine charts of the elementary-transformation graph. -/

open Polynomial TauCeti TauCeti.Localization
open scoped nonZeroDivisors

public section

namespace DKInequality

noncomputable section

universe u

variable {R : Type u} [CommRing R]

/-- In the chart `y = 1` the center has ideal `(x,t)` in `R[x]`. -/
@[expose] def elementaryCenter (t : R) : Ideal R[X] := Ideal.span {X, C t}

theorem mem_elementaryCenter_X (t : R) : X ∈ elementaryCenter t :=
  Ideal.subset_span (by simp)

theorem mem_elementaryCenter_C (t : R) : C t ∈ elementaryCenter t :=
  Ideal.subset_span (by simp)

private theorem elementaryCenter_map_le {B : Type*} [CommRing B] [Algebra R[X] B]
    {t : R} {a : B}
    (hx : a ∣ algebraMap R[X] B X) (ht : a ∣ algebraMap R[X] B (C t)) :
    (elementaryCenter t).map (algebraMap R[X] B) ≤ Ideal.span {a} := by
  rw [elementaryCenter, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨p, hp, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact Ideal.mem_span_singleton.mpr hx
  · exact Ideal.mem_span_singleton.mpr ht

private def chartRatio (I : Ideal R[X]) (a : R[X]) {b : R[X]} (hb : b ∈ I) :
    I.affineBlowup a (Localization.Away a) := ⟨divBy b a, Ideal.divBy_mem_affineBlowup hb⟩

private theorem chartRatio_spec (I : Ideal R[X]) (a : R[X]) {b : R[X]} (hb : b ∈ I) :
    algebraMap R[X] (I.affineBlowup a (Localization.Away a)) a * chartRatio I a hb =
      algebraMap R[X] (I.affineBlowup a (Localization.Away a)) b := by
  simpa only [chartRatio, AlgHom.id_apply] using
    Ideal.algebraMap_mul_algHom_divBy (AlgHom.id R[X] _) hb

private theorem mvPolynomial_C_isLeftRegular (t : R) (ht : t ∈ R⁰) :
    IsLeftRegular (MvPolynomial.C t : MvPolynomial Unit R) := by
  intro p q hpq
  ext n
  apply (isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr ht.1)
  simpa only [MvPolynomial.coeff_C_mul] using
    congrArg (fun z : MvPolynomial Unit R => z.coeff n) hpq

private def sameRingEquiv (I : Ideal R[X]) (a : R[X])
    {B : Type*} [CommRing B] [Algebra R[X] B]
    (f : I.affineBlowup a (Localization.Away a) →ₐ[R[X]] B)
    (g : B →ₐ[R[X]] I.affineBlowup a (Localization.Away a))
    (h : f.comp g = AlgHom.id R[X] B) :
    I.affineBlowup a (Localization.Away a) ≃ₐ[R[X]] B :=
  AlgEquiv.ofAlgHom f g h
    (Ideal.affineBlowup_algHom_ext Ideal.isRegular_algebraMap_affineBlowup.left)

private def elementaryGraphTChartData (t : R) (ht : t ∈ R⁰) :
    { e : (elementaryCenter t).affineBlowup (C t) (Localization.Away (C t)) ≃ₐ[R] R[X] //
      e (algebraMap R[X] _ X) = C t * X ∧
      e (chartRatio (elementaryCenter t) (C t) (mem_elementaryCenter_X t)) = X } := by
  let A := (elementaryCenter t).affineBlowup (C t) (Localization.Away (C t))
  let B := MvPolynomial Unit R
  let u : A := chartRatio (elementaryCenter t) (C t) (mem_elementaryCenter_X t)
  let U : B := MvPolynomial.X ()
  let S : R[X] →ₐ[R] B := aeval (MvPolynomial.C t * U)
  letI : Algebra R[X] B := S.toRingHom.toAlgebra
  letI : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => (S.commutes r).symm
  have hC : algebraMap R[X] B (C t) = MvPolynomial.C t := by
    change S (C t) = _
    exact aeval_C _ _
  have hreg : IsLeftRegular (algebraMap R[X] B (C t)) := by
    rw [hC]
    exact mvPolynomial_C_isLeftRegular t ht
  have hX : algebraMap R[X] B X = MvPolynomial.C t * U := by
    change S X = _
    simp [S]
  let f : A →ₐ[R[X]] B := Ideal.affineBlowupLift _ _ _
    (elementaryCenter_map_le (by rw [hC, hX]; exact dvd_mul_right _ _) dvd_rfl) hreg
  have hu : f u = U := by
    apply hreg
    change algebraMap R[X] B (C t) * f u = algebraMap R[X] B (C t) * U
    rw [hC, ← hX]
    simpa only [u, chartRatio, hC] using
      Ideal.algebraMap_mul_algHom_divBy f (mem_elementaryCenter_X t)
  let g₀ : B →ₐ[R] A := MvPolynomial.aeval (fun _ => u)
  have hgC : g₀ (MvPolynomial.C t) = algebraMap R A t := MvPolynomial.aeval_C _ _
  have hgU : g₀ U = u := MvPolynomial.aeval_X _ _
  have hg₀ : g₀.comp S = IsScalarTower.toAlgHom R R[X] A := by
    apply Polynomial.algHom_ext
    change g₀ (S X) = algebraMap R[X] A X
    rw [show S X = MvPolynomial.C t * U from aeval_X _, map_mul, hgC, hgU]
    exact chartRatio_spec _ (C t) (mem_elementaryCenter_X t)
  let g : B →ₐ[R[X]] A :=
    { g₀.toRingHom with commutes' := fun p => AlgHom.congr_fun hg₀ p }
  have hfg : f.comp g = AlgHom.id R[X] B := by
    have h : (f.comp g).restrictScalars R = (AlgHom.id R[X] B).restrictScalars R := by
      apply MvPolynomial.algHom_ext
      rintro ⟨⟩
      change f (g₀ U) = U
      rw [hgU, hu]
    exact AlgHom.ext fun p => AlgHom.congr_fun h p
  let e := MvPolynomial.uniqueAlgEquiv R Unit
  refine ⟨((sameRingEquiv _ _ f g hfg).restrictScalars R).trans e, ?_, ?_⟩
  · change e (f (algebraMap R[X] A X)) = C t * X
    rw [f.commutes, hX, map_mul]
    exact congrArg₂ (· * ·) (MvPolynomial.eval₂_C ..) (MvPolynomial.eval₂_X ..)
  · change e (f u) = X
    rw [hu]
    exact MvPolynomial.eval₂_X ..

/-- The chart over `t` has coordinate ring `R[u]`. -/
def elementaryGraphTChart (t : R) (ht : t ∈ R⁰) :
    (elementaryCenter t).affineBlowup (C t) (Localization.Away (C t)) ≃ₐ[R] R[X] :=
  (elementaryGraphTChartData t ht).val

/-- The structural homomorphism on the chart over `t` sends `x` to `tu`. -/
theorem elementaryGraphTChart_base_X (t : R) (ht : t ∈ R⁰) :
    elementaryGraphTChart t ht (algebraMap R[X] _ X) = C t * X :=
  (elementaryGraphTChartData t ht).property.1

open reesAlgebra in
/-- On the chart over `t`, the homogeneous ratio `xT/tT` is its polynomial variable. -/
theorem elementaryGraphTChart_ratio (t : R) (ht : t ∈ R⁰) :
    elementaryGraphTChart t ht
      (awayEquivAffineBlowup (Localization.Away (C t)) (mem_elementaryCenter_C t)
        (HomogeneousLocalization.Away.mk (grade (elementaryCenter t))
          (monomialDegreeOne_mem_grade (mem_elementaryCenter_C t)) 1
          (monomialDegreeOne (mem_elementaryCenter_X t))
          (by simpa using monomialDegreeOne_mem_grade (mem_elementaryCenter_X t)))) = X := by
  rw [awayEquivAffineBlowup_apply_mk_monomialDegreeOne]
  exact (elementaryGraphTChartData t ht).property.2

private def elementaryGraphXChartData (t : R) (ht : t ∈ R⁰) :
    { e : (elementaryCenter t).affineBlowup (X : R[X]) (Localization.Away (X : R[X])) ≃ₐ[R]
        NodeAlgebra R t // e (algebraMap R[X] _ X) = NodeAlgebra.coord t 0 ∧
      e (chartRatio (elementaryCenter t) X (mem_elementaryCenter_C t)) = NodeAlgebra.coord t 1 } := by
  let A := (elementaryCenter t).affineBlowup X (Localization.Away (X : R[X]))
  let B := NodeAlgebra R t
  let v : A := chartRatio (elementaryCenter t) X (mem_elementaryCenter_C t)
  let x₀ : B := NodeAlgebra.coord t 0
  let v₀ : B := NodeAlgebra.coord t 1
  let S : R[X] →ₐ[R] B := aeval x₀
  letI : Algebra R[X] B := S.toRingHom.toAlgebra
  letI : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => (S.commutes r).symm
  have hC : algebraMap R[X] B (C t) = algebraMap R B t := aeval_C _ _
  have hX : algebraMap R[X] B X = x₀ := aeval_X _
  have hreg : IsLeftRegular (algebraMap R[X] B X) := by
    rw [hX]
    exact isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr
      (NodeAlgebra.coord_mem_nonZeroDivisors ht (0 : Fin 2)).1
  have hrel : x₀ * v₀ = algebraMap R B t := NodeAlgebra.coord_zero_mul_coord_one t
  let f : A →ₐ[R[X]] B := Ideal.affineBlowupLift _ _ _
    (elementaryCenter_map_le dvd_rfl (by rw [hX, hC, ← hrel]; exact dvd_mul_right _ _)) hreg
  have hv : f v = v₀ := by
    apply hreg
    change algebraMap R[X] B X * f v = algebraMap R[X] B X * v₀
    rw [hX, hrel]
    simpa only [v, chartRatio, hC, hX] using
      Ideal.algebraMap_mul_algHom_divBy f (mem_elementaryCenter_C t)
  let x : A := algebraMap R[X] A X
  have hxv : x * v = algebraMap R A t :=
    chartRatio_spec _ X (mem_elementaryCenter_C t)
  let g₀ : B →ₐ[R] A := NodeAlgebra.lift t x v hxv
  have hgx : g₀ x₀ = x := NodeAlgebra.lift_coord_zero t x v hxv
  have hgv : g₀ v₀ = v := NodeAlgebra.lift_coord_one t x v hxv
  have hg₀ : g₀.comp S = IsScalarTower.toAlgHom R R[X] A := by
    apply Polynomial.algHom_ext
    change g₀ (S X) = x
    rw [show S X = x₀ from aeval_X _, hgx]
  let g : B →ₐ[R[X]] A :=
    { g₀.toRingHom with commutes' := fun p => AlgHom.congr_fun hg₀ p }
  have hfg : f.comp g = AlgHom.id R[X] B := by
    have h : (f.comp g).restrictScalars R = (AlgHom.id R[X] B).restrictScalars R := by
      apply NodeAlgebra.hom_ext
      · change f (g₀ x₀) = x₀
        rw [hgx, show f x = algebraMap R[X] B X from f.commutes X, hX]
      · change f (g₀ v₀) = v₀
        rw [hgv, hv]
    exact AlgHom.ext fun p => AlgHom.congr_fun h p
  refine ⟨(sameRingEquiv _ _ f g hfg).restrictScalars R, ?_, hv⟩
  change f (algebraMap R[X] A X) = x₀
  rw [f.commutes, hX]

/-- The chart over `x` has coordinate ring `R[x,v]/(xv-t)`.
TauCeti's nodal algebra provides this quotient and its two coordinate functions. -/
def elementaryGraphXChart (t : R) (ht : t ∈ R⁰) :
    (elementaryCenter t).affineBlowup (X : R[X]) (Localization.Away (X : R[X])) ≃ₐ[R]
      NodeAlgebra R t :=
  (elementaryGraphXChartData t ht).val

/-- The structural homomorphism on the chart over `x` sends `x` to the first coordinate. -/
theorem elementaryGraphXChart_base_X (t : R) (ht : t ∈ R⁰) :
    elementaryGraphXChart t ht (algebraMap R[X] _ X) = NodeAlgebra.coord t 0 :=
  (elementaryGraphXChartData t ht).property.1

open reesAlgebra in
/-- On the chart over `x`, the homogeneous ratio `tT/xT` is the second nodal coordinate. -/
theorem elementaryGraphXChart_ratio (t : R) (ht : t ∈ R⁰) :
    elementaryGraphXChart t ht
      (awayEquivAffineBlowup (Localization.Away (X : R[X])) (mem_elementaryCenter_X t)
        (HomogeneousLocalization.Away.mk (grade (elementaryCenter t))
          (monomialDegreeOne_mem_grade (mem_elementaryCenter_X t)) 1
          (monomialDegreeOne (mem_elementaryCenter_C t))
          (by simpa using monomialDegreeOne_mem_grade (mem_elementaryCenter_C t)))) =
      NodeAlgebra.coord t 1 := by
  rw [awayEquivAffineBlowup_apply_mk_monomialDegreeOne]
  exact (elementaryGraphXChartData t ht).property.2

section SchemeCharts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry reesAlgebra

/-- The chart over `t` as an open subscheme of the blowup. -/
@[expose] def elementaryGraphTChartι (t : R) (ht : t ∈ R⁰) :
    Spec (.of R[X]) ⟶ Proj (grade (elementaryCenter t)) :=
  Spec.map (elementaryGraphTChart t ht).toRingEquiv.toCommRingCatIso.hom ≫
    affineBlowupι _ (mem_elementaryCenter_C t)

instance (t : R) (ht : t ∈ R⁰) : IsOpenImmersion (elementaryGraphTChartι t ht) := by
  unfold elementaryGraphTChartι
  infer_instance

/-- The chart over `x` as an open subscheme of the blowup. -/
@[expose] def elementaryGraphXChartι (t : R) (ht : t ∈ R⁰) :
    Spec (.of (NodeAlgebra R t)) ⟶ Proj (grade (elementaryCenter t)) :=
  Spec.map (elementaryGraphXChart t ht).toRingEquiv.toCommRingCatIso.hom ≫
    affineBlowupι _ (mem_elementaryCenter_X t)

instance (t : R) (ht : t ∈ R⁰) : IsOpenImmersion (elementaryGraphXChartι t ht) := by
  unfold elementaryGraphXChartι
  infer_instance

/-- The two graph charts cover the blowup of the affine source chart. -/
theorem elementaryGraphCharts_cover (t : R) (ht : t ∈ R⁰) :
    (elementaryGraphXChartι t ht).opensRange ⊔ (elementaryGraphTChartι t ht).opensRange = ⊤ := by
  let s : Fin 2 → R[X] := ![X, C t]
  have hrange : Set.range s = {X, C t} := by
    ext p
    simp [s, or_comm]
  have hs : Ideal.span (Set.range s) = elementaryCenter t := by
    rw [hrange, elementaryCenter]
  have hcover := iSup_opensRange_affineBlowupι hs
  apply top_unique
  rw [← hcover, iSup_le_iff]
  intro i
  fin_cases i
  · change (affineBlowupι (Localization.Away (X : R[X])) (mem_elementaryCenter_X t)).opensRange ≤ _
    simpa only [elementaryGraphXChartι, elementaryGraphTChartι,
      Scheme.Hom.opensRange_comp_of_isIso] using
      (le_sup_left : (elementaryGraphXChartι t ht).opensRange ≤ _)
  · change (affineBlowupι (Localization.Away (C t)) (mem_elementaryCenter_C t)).opensRange ≤ _
    simpa only [elementaryGraphXChartι, elementaryGraphTChartι,
      Scheme.Hom.opensRange_comp_of_isIso] using
      (le_sup_right : (elementaryGraphTChartι t ht).opensRange ≤ _)

/-- In the `t`-chart, the overlap with the `x`-chart is the locus where `u = x/t`
is invertible. -/
theorem elementaryGraphTChart_overlap (t : R) (ht : t ∈ R⁰) :
    elementaryGraphTChartι t ht ⁻¹ᵁ (elementaryGraphXChartι t ht).opensRange =
      PrimeSpectrum.basicOpen (X : R[X]) := by
  unfold elementaryGraphTChartι elementaryGraphXChartι
  rw [Scheme.Hom.opensRange_comp_of_isIso,
    opensRange_affineBlowupι, Scheme.Hom.comp_preimage, affineBlowupι_preimage_basicOpen,
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (elementaryGraphTChartData t ht).property.2

/-- In the `x`-chart, the overlap with the `t`-chart is the locus where `v = t/x`
is invertible. -/
theorem elementaryGraphXChart_overlap (t : R) (ht : t ∈ R⁰) :
    elementaryGraphXChartι t ht ⁻¹ᵁ (elementaryGraphTChartι t ht).opensRange =
      PrimeSpectrum.basicOpen (NodeAlgebra.coord t 1) := by
  unfold elementaryGraphTChartι elementaryGraphXChartι
  rw [Scheme.Hom.opensRange_comp_of_isIso,
    opensRange_affineBlowupι, Scheme.Hom.comp_preimage, affineBlowupι_preimage_basicOpen,
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (elementaryGraphXChartData t ht).property.2

/-- The `t`-chart projection to the affine source sends `x` to `tu`. -/
@[reassoc]
theorem elementaryGraphTChartι_toSpecCoeff (t : R) (ht : t ∈ R⁰) :
    elementaryGraphTChartι t ht ≫ Proj.toSpecCoeff (grade (elementaryCenter t)) =
      Spec.map (CommRingCat.ofHom (aeval (C t * X) : R[X] →ₐ[R] R[X]).toRingHom) := by
  rw [elementaryGraphTChartι, toSpecCoeff_reesAlgebra, Category.assoc,
    affineBlowupι_toSpecZero, ← Spec.map_comp]
  congr 1
  have h : (elementaryGraphTChart t ht).toAlgHom.comp (IsScalarTower.toAlgHom R R[X] _) =
      aeval (C t * X) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, aeval_X]
      exact elementaryGraphTChart_base_X t ht)
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

/-- The `x`-chart projection to the affine source sends `x` to the first coordinate
of the equation `xv=t`. -/
@[reassoc]
theorem elementaryGraphXChartι_toSpecCoeff (t : R) (ht : t ∈ R⁰) :
    elementaryGraphXChartι t ht ≫ Proj.toSpecCoeff (grade (elementaryCenter t)) =
      Spec.map (CommRingCat.ofHom (aeval (NodeAlgebra.coord t 0) :
        R[X] →ₐ[R] NodeAlgebra R t).toRingHom) := by
  rw [elementaryGraphXChartι, toSpecCoeff_reesAlgebra, Category.assoc,
    affineBlowupι_toSpecZero, ← Spec.map_comp]
  congr 1
  have h : (elementaryGraphXChart t ht).toAlgHom.comp (IsScalarTower.toAlgHom R R[X] _) =
      aeval (NodeAlgebra.coord t 0) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, aeval_X]
      exact elementaryGraphXChart_base_X t ht)
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

/-- Structure morphism of the affine-source blowup over the original divisor's base. -/
def elementaryGraphToBase (t : R) : Proj (grade (elementaryCenter t)) ⟶ Spec (.of R) :=
  Proj.toSpecCoeff (grade (elementaryCenter t)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R R[X]))

private def elementaryGraphOpenCover (t : R) (ht : t ∈ R⁰) :
    (Proj (grade (elementaryCenter t))).OpenCover :=
  .mkOfCovers Bool
    (fun b => if b then Spec (.of R[X]) else Spec (.of (NodeAlgebra R t)))
    (fun | true => elementaryGraphTChartι t ht | false => elementaryGraphXChartι t ht)
    (fun z => by
      have hz : z ∈ (elementaryGraphXChartι t ht).opensRange ⊔
          (elementaryGraphTChartι t ht).opensRange := by rw [elementaryGraphCharts_cover]; trivial
      rcases TopologicalSpace.Opens.mem_sup.mp hz with hx | ht'
      · exact ⟨false, hx⟩
      · exact ⟨true, ht'⟩)
    (fun | true => inferInstanceAs (IsOpenImmersion (elementaryGraphTChartι t ht))
         | false => inferInstanceAs (IsOpenImmersion (elementaryGraphXChartι t ht)))

private theorem flat_aeval_comp_spec_scalar {B : Type u} [CommRing B] [Algebra R B]
    [Module.Flat R B] (b : B) :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R R[X]) ≫
      CommRingCat.ofHom (Polynomial.aeval (R := R) b).toRingHom)) := by
  apply Flat.SpecMap_iff.mpr
  change ((Polynomial.aeval (R := R) b).toRingHom.comp (algebraMap R R[X])).Flat
  rw [show (Polynomial.aeval (R := R) b).toRingHom.comp (algebraMap R R[X]) =
      algebraMap R B from RingHom.ext (Polynomial.aeval b).commutes]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- The local graph blowup is flat over the base where `t` is a Cartier equation. -/
theorem elementaryGraphToBase_flat (t : R) (ht : t ∈ R⁰) : Flat (elementaryGraphToBase t) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  refine IsZariskiLocalAtSource.of_openCover (elementaryGraphOpenCover t ht) ?_
  rintro (_ | _)
  · change Flat (elementaryGraphXChartι t ht ≫ elementaryGraphToBase t)
    rw [elementaryGraphToBase, elementaryGraphXChartι_toSpecCoeff_assoc, ← Spec.map_comp]
    exact flat_aeval_comp_spec_scalar (NodeAlgebra.coord t 0)
  · change Flat (elementaryGraphTChartι t ht ≫ elementaryGraphToBase t)
    rw [elementaryGraphToBase, elementaryGraphTChartι_toSpecCoeff_assoc, ← Spec.map_comp]
    exact flat_aeval_comp_spec_scalar (C t * X)

/-- Inverting `t` in the base gives a scheme-theoretically dense open of the
affine-source blowup. -/
theorem elementaryGraph_invertibleLocus_dense (t : R) (ht : t ∈ R⁰) :
    IsSchemeTheoreticallyDominant (pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t))))
      (elementaryGraphToBase t)) := by
  have : Flat (elementaryGraphToBase t) := elementaryGraphToBase_flat t ht
  have := Compactification.isSchemeTheoreticallyDominant_localizationAway
    (R := .of R) t (isRegular_iff_mem_nonZeroDivisors.mpr ht)
  infer_instance

/-- The inclusion of the open over `D(t)` in the affine source is
scheme-theoretically dominant. -/
theorem elementaryGraph_invertibleOpen_dense (t : R) (ht : t ∈ R⁰) :
    IsSchemeTheoreticallyDominant
      (Proj.toSpecCoeff (grade (elementaryCenter t)) ⁻¹ᵁ PrimeSpectrum.basicOpen (C t)).ι := by
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen t
  have : IsSchemeTheoreticallyDominant U.ι := by
    change IsSchemeTheoreticallyDominant
      (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen t))
    rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) t]
    have := Compactification.isSchemeTheoreticallyDominant_localizationAway
      (R := .of R) t (isRegular_iff_mem_nonZeroDivisors.mpr ht)
    infer_instance
  have : QuasiCompact U.ι := by
    change QuasiCompact (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen t))
    rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) t]
    infer_instance
  have : Flat (elementaryGraphToBase t) := elementaryGraphToBase_flat t ht
  have hd := IsSchemeTheoreticallyDominant.of_isPullback
    (isPullback_morphismRestrict (elementaryGraphToBase t) U)
  rwa [elementaryGraphToBase, Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen] at hd

/-- Over the open where `t` is invertible, the affine-source blowup is an
isomorphism to the corresponding open of the affine source. -/
theorem elementaryGraph_isIso_restrict (t : R) :
    IsIso (Proj.toSpecCoeff (grade (elementaryCenter t)) ∣_ PrimeSpectrum.basicOpen (C t)) := by
  rw [toSpecCoeff_reesAlgebra]
  apply isIso_morphismRestrict_toSpecZero_reesAlgebra_of_disjoint_zeroLocus
  change Disjoint ((PrimeSpectrum.basicOpen (C t) : TopologicalSpace.Opens (PrimeSpectrum R[X])) :
    Set (PrimeSpectrum R[X])) (PrimeSpectrum.zeroLocus (elementaryCenter t : Set R[X]))
  exact Set.disjoint_left.mpr fun _ hp hzero => hp (hzero (mem_elementaryCenter_C t))

end SchemeCharts

end
end DKInequality
