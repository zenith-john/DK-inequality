module

public import DKInequality.FourfoldRegularPair
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.RingTheory.Smooth.Regular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Smoothness of blowups via smooth plane coordinates near the center. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {X Y : Scheme} {R : Type} [CommRing R]

/-- Locally the center is the fiber of a smooth map to the plane. -/
@[expose] def PlaneModelAt (s : X ⟶ Spec (.of ℂ)) (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ (T : Scheme) (j : T ⟶ X) (g : T ⟶ Spec (.of ℂ[X][X])),
    IsOpenImmersion j ∧ x ∈ Set.range j ∧ Smooth g ∧
    j ≫ s = g ≫ Spec.algebraMap ℂ ℂ[X][X] ∧ I.comap j = (planeOrigin ℂ).ker.comap g

theorem PlaneModelAt.comap {s : X ⟶ Spec (.of ℂ)} {I : X.IdealSheafData}
    (l : Y ⟶ X) [Smooth l] (y : Y) (h : PlaneModelAt s I (l y)) :
    PlaneModelAt (l ≫ s) (I.comap l) y := by
  obtain ⟨T, j, g, hj, hy, hg, hs, hI⟩ := h
  refine ⟨_, pullback.fst l j, pullback.snd l j ≫ g, inferInstance, ?_, inferInstance, ?_, ?_⟩
  · rw [Scheme.Pullback.range_fst]
    exact hy
  · rw [← Category.assoc, pullback.condition, Category.assoc, hs, Category.assoc]
  · rw [← comap_comp, pullback.condition, comap_comp, hI, comap_comp]

theorem PlaneModelAt.openChart {s : X ⟶ Spec (.of ℂ)} {I : X.IdealSheafData}
    (l : Y ⟶ X) [IsOpenImmersion l] (y : Y) (h : PlaneModelAt (l ≫ s) (I.comap l) y) :
    PlaneModelAt s I (l y) := by
  obtain ⟨T, j, g, hj, ⟨z, hz⟩, hg, hs, hI⟩ := h
  exact ⟨T, j ≫ l, g, inferInstance, ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩, hg,
    by rw [Category.assoc, hs], by rw [comap_comp, hI]⟩

theorem IndependentPair.planeModelAt [Algebra ℚ R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    {a b : R} (h : IndependentPair a b) (x : PrimeSpectrum R)
    (hx : x ∈ (flagSpecIdeal (Ideal.span {a, b})).support) :
    PlaneModelAt (Spec.algebraMap ℂ R) (flagSpecIdeal (Ideal.span {a, b})) x := by
  let φ : ℂ[X][X] →ₐ[ℂ] R := planePairMap a b
  let _ : Algebra ℂ[X][X] R := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ ℂ[X][X] R := IsScalarTower.of_algebraMap_eq fun z ↦ (φ.commutes z).symm
  have : Algebra.FiniteType ℂ[X][X] R := .of_restrictScalars_finiteType ℂ _ _
  have : Algebra.FinitePresentation ℂ[X][X] R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsRegularRing R := TauCeti.IsRegularRing.of_smooth (R := ℂ)
  have := h.formallySmooth_quotient
  have hq : Ideal.span {a, b} ≤ x.asIdeal := by
    change x ∈ ((flagSpecIdeal (Ideal.span {a, b})).support : Set (Spec (.of R))) at hx
    rw [flagSpecIdeal, coe_support_ofIdealTop, Spec_zeroLocus] at hx
    change x ∈ PrimeSpectrum.zeroLocus _ at hx
    rw [PrimeSpectrum.mem_zeroLocus] at hx
    exact fun _ hm ↦ hx (Ideal.mem_map_of_mem _ hm)
  have : Algebra.IsSmoothAt ℂ[X][X] x.asIdeal :=
    planePairMap_isSmoothAt (k := ℂ) a b h.weaklyRegular x.asIdeal hq
  obtain ⟨T, j, hj, hy, hg⟩ := exists_smooth_open_of_isSmoothAt (A := ℂ[X][X]) x
  let g := Spec.algebraMap ℂ[X][X] R
  have he : g ≫ Spec.algebraMap ℂ ℂ[X][X] = Spec.algebraMap ℂ R := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact (IsScalarTower.algebraMap_apply ℂ ℂ[X][X] R z).symm
  have hI : flagSpecIdeal (Ideal.span {a, b}) = (planeOrigin ℂ).ker.comap g := by
    rw [planeOrigin_ker, flagSpecIdeal]
    dsimp only [g, Spec.algebraMap]
    rw [comap_ofIdealTop_map_ΓSpecIso_inv]
    congr 2
    change Ideal.span {a, b} = (elementaryCenter (Polynomial.X : ℂ[X])).map φ.toRingHom
    rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, planePairMap_X, planePairMap_C_X]
  exact ⟨_, j, j ≫ g, hj, hy, hg, by rw [Category.assoc, he], by rw [hI, comap_comp]⟩

/-- Smoothness on the affine plane charts and on the complement of the center. -/
theorem smooth_blowup_of_planeModel (s : X ⟶ Spec (.of ℂ)) [Smooth s] (J : X.IdealSheafData)
    (h : ∀ x ∈ J.support, PlaneModelAt s J x) : Smooth (J.blowupToBase ≫ s) := by
  let B := J.blowup
  let q := J.blowupToBase
  let D := J.support.compl
  have hl (x : B) : ∃ (T : Scheme) (j : T ⟶ B),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ Smooth (j ≫ q ≫ s) := by
    by_cases hx : q x ∈ J.support
    · obtain ⟨T, j, g, hj, hz, hg, hover, hcomap⟩ := h (q x) hx
      let a := J.blowupMap j
      refine ⟨_, a, inferInstanceAs (IsOpenImmersion (J.blowupMap j)), ?_, ?_⟩
      · change x ∈ a.opensRange
        rw [J.opensRange_blowupMap j]
        change q x ∈ Set.range j
        exact hz
      · rw [← Category.assoc, J.blowupMap_blowupToBase j, Category.assoc, hover]
        have he : J.comap j = (planeOrigin ℂ).ker.comap g := hcomap
        rw [he]
        exact planeOriginIdealBlowup_smooth_of_smooth g
    · refine ⟨(q ⁻¹ᵁ D).toScheme, (q ⁻¹ᵁ D).ι, inferInstance, ?_, ?_⟩
      · exact ⟨⟨x, hx⟩, rfl⟩
      · have : IsIso (q ∣_ D) := inferInstanceAs (IsIso (J.blowupToBase ∣_ J.support.compl))
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
        infer_instance
  choose T j hj hx hsm using hl
  let 𝒰 : B.OpenCover := .mkOfCovers B T j (fun x ↦ ⟨x, by
    have := hj x
    exact hx x⟩) hj
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  change Smooth (q ≫ s)
  exact IsZariskiLocalAtSource.of_openCover 𝒰 hsm

end DKInequality.ProjectiveFourfold
