module

public import DKInequality.BlowupNormalCone
public import DKInequality.PolynomialProjectiveLine
public import DKInequality.ThreefoldPointParameters
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange

/-! The exceptional fiber of the blowup of the rational point on the surface. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

public section
namespace DKInequality

noncomputable section
universe u

namespace Blowup

/-- The ideal pulled back to a local spectrum is the ideal of the stalk. -/
theorem comap_fromSpecStalk {X : Scheme.{u}} (J : X.IdealSheafData) (x : X) :
    J.comap (X.fromSpecStalk x) =
      Scheme.IdealSheafData.ofIdealTop ((J.stalkIdeal x).map
        (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv.hom) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  change IsAffineOpen U at hU
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  change J.comap (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec) = _
  rw [J.comap_SpecMap_fromSpec_eq_ofIdealTop, J.stalkIdeal_eq_map ⟨U, hU⟩ x hxU]

/-- The map from the spectrum of a scheme's stalk is flat. -/
theorem flat_fromSpecStalk {X : Scheme.{u}} (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  change IsAffineOpen U at hU
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  change Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  let R := X.presheaf.stalk x
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have := IsLocalization.flat R (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat Γ(X, U) R›)
  infer_instance

/-- Localizing the base at a stalk commutes with the blowup. -/
theorem exists_isPullback_stalk {X : Scheme.{u}} (J : X.IdealSheafData) (x : X) :
    ∃ f : Proj (reesAlgebra.grade (J.stalkIdeal x)) ⟶ J.blowup,
      IsPullback f (Proj.toSpecCoeff (reesAlgebra.grade (J.stalkIdeal x)))
        J.blowupToBase (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := X.presheaf.stalk x
  let I := J.ideal ⟨U, hU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have := IsLocalization.flat R (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have hg : CommRingCat.ofHom (algebraMap Γ(X, U) R) = X.presheaf.germ U x hxU := rfl
  have hI : I.map (algebraMap Γ(X, U) R) = J.stalkIdeal x :=
    (J.stalkIdeal_eq_map ⟨U, hU⟩ x hxU).symm
  have h := (isPullback_affineBlowup_of_flat I R).paste_horiz
    (J.isPullback_blowupChart_fromSpec hU).flip
  have hbase : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) R)) ≫ hU.fromSpec =
      X.fromSpecStalk x := by rw [hg, ← hU.fromSpecStalk_eq_fromSpecStalk hxU]; rfl
  rw [hbase] at h
  rw [← hI]
  exact ⟨_, h⟩

end Blowup

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s)

local notation "Rₒ" => S.presheaf.stalk (threefoldCenterPoint o)
local notation "mₒ" => IsLocalRing.maximalIdeal Rₒ

/-- The polynomial model for the exceptional curve, in the coordinates of a
regular system of parameters at the point. -/
abbrev threefoldExceptionalPolynomial : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (Rₒ ⧸ mₒ))

/-- The polynomial model identifies the actual exceptional curve, and the
isomorphism respects its projection to the given rational point. -/
theorem threefoldExceptionalPolynomial_iso [SmoothOfRelativeDimension 2 s] :
    ∃ e : threefoldExceptionalPolynomial o ≅ threefoldExceptional o,
      e.hom ≫ (threefoldExceptionalFiberIso o).hom ≫ pullback.snd _ _ =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) (Rₒ ⧸ mₒ)) ≫
          Spec.map (threefoldCenterPointResidueFieldEquiv o).symm.toCommRingCatIso.hom := by
  obtain ⟨a, b, hab, hreg⟩ := threefoldCenterPoint_exists_regularPair o
  have hm : Ideal.ofList [a, b] = mₒ := by
    rw [← hab]
    unfold Ideal.ofList
    congr 1
    ext z
    simp
  obtain ⟨f, hf⟩ := Blowup.exists_isPullback_stalk (threefoldPointIdeal o) (threefoldCenterPoint o)
  have hStalk : (threefoldPointIdeal o).stalkIdeal (threefoldCenterPoint o) = mₒ :=
    threefoldCenterPoint_stalkIdeal o
  revert f hf
  rw [hStalk]
  intro f hf
  let p := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) (Rₒ ⧸ mₒ))
  have h := (regularCenterFiber_isPullback mₒ hreg.toIsWeaklyRegular hm).paste_horiz hf
  let c : CommRingCat.of (Rₒ ⧸ mₒ) ≅ CommRingCat.of k :=
    (threefoldCenterPointResidueFieldEquiv o).toCommRingCatIso
  let i := Scheme.Spec.mapIso c.symm.op
  have hquot : i.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk mₒ)) ≫
      S.fromSpecStalk (threefoldCenterPoint o) = o.left := by
    change Spec.map c.hom ≫ _ = _
    rw [← Spec.map_comp_assoc, ← Scheme.Spec_stalkClosedPointTo_fromSpecStalk o.left]
    have he : CommRingCat.ofHom (Ideal.Quotient.mk mₒ) ≫ c.hom =
        Scheme.stalkClosedPointTo o.left := by
      apply CommRingCat.hom_ext
      ext a
      change threefoldCenterPointResidueFieldEquiv o (Ideal.Quotient.mk mₒ a) =
        Scheme.stalkClosedPointTo o.left a
      exact threefoldCenterPointResidueFieldEquiv_mk o a
    rw [he]
    rfl
  have hbase : i.hom ≫ o.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk mₒ)) ≫
      S.fromSpecStalk (threefoldCenterPoint o) := by
    rw [← hquot, Iso.hom_inv_id_assoc]
  have h' : IsPullback (regularCenterFiberι mₒ hreg.toIsWeaklyRegular hm ≫ f) (p ≫ i.hom)
      (threefoldBaseBlowupMap o) o.left := by
    refine h.of_iso (Iso.refl _) (Iso.refl _) i (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [p]
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id] using hbase.symm
  refine ⟨h'.isoPullback ≪≫ (threefoldExceptionalFiberIso o).symm, ?_⟩
  change (h'.isoPullback.hom ≫ (threefoldExceptionalFiberIso o).inv) ≫
    (threefoldExceptionalFiberIso o).hom ≫ pullback.snd _ _ = p ≫ i.hom
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact h'.isoPullback_hom_snd

/-- On a smooth surface the exceptional divisor over the chosen rational point
is a projective line over the ground field. -/
theorem threefoldExceptional_projectiveLine [SmoothOfRelativeDimension 2 s] :
    ∃ e : projectiveLine k ≅ threefoldExceptional o,
      e.hom ≫ (threefoldExceptionalFiberIso o).hom ≫ pullback.snd _ _ =
        TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k) := by
  obtain ⟨e, he⟩ := threefoldExceptionalPolynomial_iso o
  let c : (Rₒ ⧸ mₒ) ≃+* k := threefoldCenterPointResidueFieldEquiv o
  let q := polynomialProjectiveSpaceCoefficientIso 2 c
  let p := polynomialProjectiveLineIso k
  refine ⟨p.symm ≪≫ q ≪≫ e, ?_⟩
  have hq := polynomialProjectiveSpaceCoefficientIso_over 2 c
  have hp := polynomialProjectiveSpaceIso_over k 2
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [he, ← Category.assoc q.hom, hq]
  let ci : CommRingCat.of (Rₒ ⧸ mₒ) ≅ CommRingCat.of k := c.toCommRingCatIso
  change p.inv ≫ (_ ≫ Spec.map ci.hom) ≫ Spec.map ci.inv = _
  rw [Category.assoc (Proj.toSpecCoeff _) (Spec.map ci.hom) (Spec.map ci.inv),
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id, ← hp]
  exact p.inv_hom_id_assoc _

end
end DKInequality
