module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Localization.Algebra

/-! Affine localization on the complement of an effective Cartier divisor. -/

open AlgebraicGeometry CategoryTheory Opposite Polynomial

public section
noncomputable section

namespace DKInequality

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData)

set_option quotPrecheck false
local notation "D" => (I.support.compl : X.Opens)
local notation "j" => Scheme.Opens.ι D

/-- On a chart where the divisor has equation `t`, its complement is `D(t)`. -/
theorem cartierComplement_image_preimage (U : X.affineOpens) (t : Γ(X, U.val))
    (ht : I.ideal U = Ideal.span {t}) : j ''ᵁ j ⁻¹ᵁ U.val = X.basicOpen t := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  ext x
  change (x ∉ I.support ∧ x ∈ U.val) ↔ x ∈ X.basicOpen t
  constructor
  · rintro ⟨hx, hU⟩
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, ht, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton] at hx
    exact Classical.not_not.mp hx
  · intro hx
    have hU := X.basicOpen_le t hx
    refine ⟨fun h ↦ ?_, hU⟩
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, ht, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton] at h
    exact h hx

set_option backward.isDefEq.respectTransparency false in
/-- The complement of an effective Cartier divisor is affine over its ambient scheme. -/
theorem isAffineHom_cartierComplement (hI : I.IsEffectiveCartier) : IsAffineHom j := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff] at hI
  choose U hU t _ hIeq using hI
  have hcover : (⨆ x, (U x).val) = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsAffineHom) (fun x ↦ (U x).val) hcover).mpr ?_
  intro x
  have : IsAffine ((U x).val).toScheme := (U x).property
  have hV : IsAffineOpen (j ⁻¹ᵁ (U x).val) := by
    apply (j).isAffineOpen_iff_of_isOpenImmersion.mp
    rw [cartierComplement_image_preimage I (U x) (t x) (hIeq x)]
    exact (U x).property.basicOpen (t x)
  let : IsAffine (j ⁻¹ᵁ (U x).val).toScheme := hV
  change IsAffineHom (j ∣_ (U x).val)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The actual map on sections of a Cartier complement chart is localization away from
the equation of the divisor. -/
theorem isLocalization_cartierComplement (U : X.affineOpens) (t : Γ(X, U.val))
    (ht : I.ideal U = Ideal.span {t}) :
    letI := ((j).app U.val).hom.toAlgebra
    IsLocalization.Away t Γ(Scheme.Opens.toScheme D, j ⁻¹ᵁ U.val) := by
  let V := j ⁻¹ᵁ U.val
  let W := X.basicOpen t
  let eW := cartierComplement_image_preimage I U t ht
  let res := X.presheaf.map (homOfLE (X.basicOpen_le t)).op
  let : Algebra Γ(X, U.val) Γ(X, W) := res.hom.toAlgebra
  let : Algebra Γ(X, U.val) Γ(Scheme.Opens.toScheme D, V) := ((j).app U.val).hom.toAlgebra
  have : IsLocalization.Away t Γ(X, W) := U.property.isLocalization_basicOpen t
  let e := (X.presheaf.mapIso (eqToIso eW).op) ≪≫ (j).appIso V
  have h : res ≫ e.hom = (j).app U.val := by
    change res ≫ (X.presheaf.map (eqToHom eW).op ≫ ((j).appIso V).hom) = _
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.map_appLE,
      Scheme.Hom.appLE_eq_app]
  refine IsLocalization.isLocalization_of_algEquiv (Submonoid.powers t)
    { e.commRingCatIsoToRingEquiv with commutes' := fun r ↦ ?_ }
  exact ConcreteCategory.congr_hom h r

set_option backward.isDefEq.respectTransparency false in
theorem isLocalization_polynomialCartierComplement (U : X.affineOpens) (t : Γ(X, U.val))
    (ht : I.ideal U = Ideal.span {t}) :
    letI := (Polynomial.mapRingHom ((j).app U.val).hom).toAlgebra
    IsLocalization.Away (C t) (Γ(Scheme.Opens.toScheme D, j ⁻¹ᵁ U.val))[X] := by
  let R := Γ(X, U.val)
  let T := Γ(Scheme.Opens.toScheme D, j ⁻¹ᵁ U.val)
  let : Algebra R T := ((j).app U.val).hom.toAlgebra
  have : IsLocalization.Away t T := isLocalization_cartierComplement I U t ht
  let : Algebra R[X] T[X] := (mapRingHom (algebraMap R T)).toAlgebra
  have h := Polynomial.isLocalization (Submonoid.powers t) T
  rwa [Submonoid.map_powers] at h

@[expose] def polynomialCartierComplement (U : X.affineOpens) (t : Γ(X, U.val))
    (_ : I.ideal U = Ideal.span {t}) :
    Spec (.of (Γ(Scheme.Opens.toScheme D, j ⁻¹ᵁ U.val))[X]) ⟶ Spec (.of (Γ(X, U.val))[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ((j).app U.val).hom))

set_option backward.isDefEq.respectTransparency false in
instance (U : X.affineOpens) (t : Γ(X, U.val)) (ht : I.ideal U = Ideal.span {t}) :
    IsOpenImmersion (polynomialCartierComplement I U t ht) := by
  let : Algebra _ _ := (Polynomial.mapRingHom ((j).app U.val).hom).toAlgebra
  have := isLocalization_polynomialCartierComplement I U t ht
  exact IsOpenImmersion.of_isLocalization (C t)

set_option backward.isDefEq.respectTransparency false in
theorem polynomialCartierComplement_opensRange (U : X.affineOpens) (t : Γ(X, U.val))
    (ht : I.ideal U = Ideal.span {t}) :
    (polynomialCartierComplement I U t ht).opensRange =
      PrimeSpectrum.basicOpen (C t) := by
  let φ := Polynomial.mapRingHom ((j).app U.val).hom
  let : Algebra _ _ := φ.toAlgebra
  have := isLocalization_polynomialCartierComplement I U t ht
  rw [SetLike.ext'_iff]
  exact PrimeSpectrum.localization_away_comap_range _ (C t)

end DKInequality
