module

public import DKInequality.FourfoldRoofSmooth
public import DKInequality.ThreefoldSource
public import DKInequality.ThreefoldExceptionalFiber
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Base change of the exceptional divisor over its center. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A T : Scheme}

abbrev centerMap (I : A.IdealSheafData) (g : T ⟶ A) :=
  (I.comap g).subschemeMap I g (I.le_map_comap g)

/-- Projection of the exceptional divisor to the entire center. -/
abbrev exceptionalProjection (I : A.IdealSheafData) :=
  centerMap I I.blowupToBase

theorem exceptionalProjection_cartesian (I : A.IdealSheafData) (g : T ⟶ A) [Flat g] :
    ∃ m, IsPullback m (exceptionalProjection (I.comap g))
      (exceptionalProjection I) (centerMap I g) := by
  let J := I.comap g
  let i := (J.comap J.blowupToBase).subschemeι
  let t := I.blowupMap g
  let v := exceptionalProjection J
  let c := centerMap I g
  have hp : IsPullback (i ≫ t) v I.blowupToBase (c ≫ I.subschemeι) := by
    have h := (flag_subscheme_pullback J J.blowupToBase).paste_horiz
      (I.isPullback_blowupMap_of_flat g).flip
    rw [(flag_subscheme_pullback I g).w] at h
    exact h
  have hb := flag_subscheme_pullback I I.blowupToBase
  obtain ⟨m, hm, hv⟩ := hb.exists_lift (i ≫ t) (v ≫ c) (by rw [hp.w, Category.assoc])
  exact ⟨m, IsPullback.of_right (by rw [hm]; exact hp) hv hb⟩

theorem exceptionalProjection_property_of_flat (P : MorphismProperty Scheme)
    [P.IsStableUnderBaseChange] (I : A.IdealSheafData) (g : T ⟶ A) [Flat g]
    (h : P (exceptionalProjection I)) : P (exceptionalProjection (I.comap g)) := by
  obtain ⟨_, hp⟩ := exceptionalProjection_cartesian I g
  exact MorphismProperty.of_isPullback hp h

private theorem plane_smooth_two :
    SmoothOfRelativeDimension 2 (Spec.algebraMap ℂ ℂ[X][X]) := by
  have h := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ (Fin 2)
  rw [Nat.card_fin] at h
  have : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ ℂ[X][X] :=
    .of_algEquiv 2 (planePolynomialEquiv ℂ)
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr inferInstance)

theorem plane_origin_center_iso :
    IsIso ((planeOrigin ℂ).ker.subschemeι ≫ Spec.algebraMap ℂ ℂ[X][X]) := by
  let o : ThreefoldRationalPoint (Spec.algebraMap ℂ ℂ[X][X]) :=
    Over.homMk (planeOrigin ℂ) (planeOrigin_section ℂ)
  let e := threefoldPointSubschemeIso o
  have hi : (threefoldPointIdeal o).subschemeι ≫ Spec.algebraMap ℂ ℂ[X][X] = e.inv := by
    rw [← cancel_epi e.hom, ← Category.assoc, threefoldPointSubschemeIso_hom,
      Iso.hom_inv_id]
    exact Over.w o
  change IsIso (o.left.ker.subschemeι ≫ _)
  rw [← threefoldPointIdeal_eq_ker o, hi]
  infer_instance

/-- The exceptional projection of the affine plane origin is the
projective line projection up to isomorphism on source and target. -/
theorem plane_exceptional_property (P : MorphismProperty Scheme) [P.RespectsIso]
    (h : P (TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ))) :
    P (exceptionalProjection (planeOrigin ℂ).ker) := by
  let s := Spec.algebraMap ℂ ℂ[X][X]
  let o : ThreefoldRationalPoint s := Over.homMk (planeOrigin ℂ) (planeOrigin_section ℂ)
  have : SmoothOfRelativeDimension 2 s := plane_smooth_two
  let I := threefoldPointIdeal o
  let e := threefoldPointSubschemeIso o
  let b := I.blowupToBase
  have hi : I.subschemeι = e.inv ≫ o.left := by
    rw [← threefoldPointSubschemeIso_hom o]
    exact (e.inv_hom_id_assoc _).symm
  have hp : IsPullback (I.comap b).subschemeι (exceptionalProjection I ≫ e.inv) b o.left := by
    have hpb := flag_subscheme_pullback I b
    refine hpb.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [exceptionalProjection, centerMap, b]
    · simp
    · simpa using hi
  obtain ⟨u, hu⟩ := threefoldExceptional_projectiveLine o
  have hp' : P (pullback.snd b o.left) := by
    rw [← P.cancel_left_of_respectsIso (u.hom ≫ (threefoldExceptionalFiberIso o).hom),
      Category.assoc, hu]
    exact h
  change P (exceptionalProjection o.left.ker)
  rw [← threefoldPointIdeal_eq_ker o]
  change P (exceptionalProjection I)
  rw [← P.cancel_right_of_respectsIso _ e.inv, ← hp.isoPullback_hom_snd,
    P.cancel_left_of_respectsIso]
  exact hp'

end DKInequality.ProjectiveFourfold
