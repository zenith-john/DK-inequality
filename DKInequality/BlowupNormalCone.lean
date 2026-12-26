module

public import TauCeti.RingTheory.ReesAlgebra.Grading
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Regular.AssociatedGraded
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The Rees algebra restricted to its center is the associated graded algebra. -/

open Polynomial DirectSum
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

public section

namespace DKInequality

noncomputable section

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- A monomial in the degree-`n` part of the Rees algebra. -/
def reesMonomial (n : ℕ) (r : ↥(I ^ n)) : reesAlgebra.grade I n :=
  ⟨⟨monomial n r, reesAlgebra.monomial_mem.mpr r.property⟩,
    reesAlgebra.monomial_mem_grade r.property⟩

private def reesGradeCoeff (n : ℕ) : reesAlgebra.grade I n →ₗ[R] ↥(I ^ n) where
  toFun p := ⟨(p.val.val : R[X]).coeff n, p.val.property n⟩
  map_add' _ _ := Subtype.ext (coeff_add _ _ _)
  map_smul' r _ := Subtype.ext (AddMonoidAlgebra.coeff_smul_apply r _ _)

private theorem reesGradeCoeff_monomial (n : ℕ) (r : ↥(I ^ n)) :
    reesGradeCoeff I n (reesMonomial I n r) = r :=
  Subtype.ext (coeff_monomial_same _ _)

/-- In degree `n`, the quotient map sends `r T^n` to the class of `r`
modulo the next power of the ideal. -/
def reesToAssociatedGraded : reesAlgebra I →ₐ[R] I.AssociatedGraded := by
  let F (n : ℕ) := (Ideal.AssociatedGraded.mk I n).comp (reesGradeCoeff I n)
  refine (DirectSum.toAlgebra R _ F ?_ ?_).comp
    (DirectSum.decomposeAlgEquiv (reesAlgebra.grade I)).toAlgHom
  · have h : reesGradeCoeff I 0 ⟨1, SetLike.one_mem_graded (reesAlgebra.grade I)⟩ =
        ⟨1, I.mem_pow_zero 1⟩ := Subtype.ext AddMonoidAlgebra.coeff_one_zero
    change Ideal.AssociatedGraded.mk I 0 (reesGradeCoeff I 0 ⟨1, _⟩) = 1
    rw [h, Ideal.AssociatedGraded.mk_zero_one]
  · intro m n f g
    simp only [F, LinearMap.comp_apply, Ideal.AssociatedGraded.mk_mul_mk]
    congr 1
    apply Subtype.ext
    change (((f.val.val : R[X]) * (g.val.val : R[X])).coeff (m + n)) =
      (f.val.val : R[X]).coeff m * (g.val.val : R[X]).coeff n
    have hf := reesAlgebra.mem_grade_iff_monomial_coeff.mp f.property
    have hg := reesAlgebra.mem_grade_iff_monomial_coeff.mp g.property
    conv_lhs => rw [← hf, ← hg, monomial_mul_monomial, coeff_monomial_same]

private theorem reesToAssociatedGraded_on_grade (n : ℕ) (p : reesAlgebra.grade I n) :
    reesToAssociatedGraded I p.val = Ideal.AssociatedGraded.mk I n (reesGradeCoeff I n p) := by
  unfold reesToAssociatedGraded
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, DirectSum.decomposeAlgEquiv_apply,
    DirectSum.decompose_coe, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (A := fun i ↦ ↥(reesAlgebra.grade I i)) _ _ _ n p

theorem reesToAssociatedGraded_monomial (n : ℕ) (r : ↥(I ^ n)) :
    reesToAssociatedGraded I (reesMonomial I n r).val = Ideal.AssociatedGraded.mk I n r := by
  rw [reesToAssociatedGraded_on_grade, reesGradeCoeff_monomial]

theorem reesToAssociatedGraded_surjective : Function.Surjective (reesToAssociatedGraded I) := by
  intro p
  induction p using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n q =>
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨(reesMonomial I n r).val,
      (reesToAssociatedGraded_monomial I n r).trans (Ideal.AssociatedGraded.mk_apply n r)⟩
  | add f g hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', map_add _ _ _⟩

theorem reesToAssociatedGraded_component (p : reesAlgebra I) (n : ℕ) :
    reesToAssociatedGraded I p n =
      (Submodule.Quotient.mk ⟨(p.val : R[X]).coeff n, p.property n⟩ : I.GradedPiece n) := by
  induction p using DirectSum.Decomposition.inductionOn (reesAlgebra.grade I) with
  | zero =>
    rw [map_zero, DirectSum.zero_apply]
    exact (map_zero (Submodule.mkQ _)).symm
  | @homogeneous m p =>
    rw [reesToAssociatedGraded_on_grade, Ideal.AssociatedGraded.mk_apply]
    by_cases h : n = m
    · subst n
      rw [DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      have hp : (⟨(p.val.val : R[X]).coeff n, p.val.property n⟩ : ↥(I ^ n)) = 0 :=
        Subtype.ext (reesAlgebra.coeff_eq_zero_of_mem_grade p.property h)
      rw [hp]
      exact (map_zero (Submodule.mkQ _)).symm
  | add p q hp hq =>
    rw [map_add, DFinsupp.add_apply, hp, hq]
    exact (map_add (Submodule.mkQ _) _ _).symm

private theorem reesMonomial_mem_map (n : ℕ) {c : R} (hc : c ∈ I ^ (n + 1)) :
    ∀ h : c ∈ I ^ n,
      (reesMonomial I n ⟨c, h⟩).val ∈ I.map (algebraMap R (reesAlgebra I)) := by
  rw [pow_succ'] at hc
  refine Submodule.smul_induction_on' (p := fun c _ => ∀ h : c ∈ I ^ n,
    (reesMonomial I n ⟨c, h⟩).val ∈ I.map (algebraMap R (reesAlgebra I))) hc ?_ ?_
  · intro a ha b hb hab
    have he : (reesMonomial I n ⟨a • b, hab⟩).val =
        algebraMap R (reesAlgebra I) a * (reesMonomial I n ⟨b, hb⟩).val := by
      apply Subtype.ext
      exact (C_mul_monomial (a := a) (b := b) (n := n)).symm
    rw [he]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
  · intro a ha b hb ihA ihB hab
    have hpow : I * I ^ n ≤ I ^ n := Ideal.mul_le_right
    have he : (reesMonomial I n ⟨a + b, hab⟩).val =
        (reesMonomial I n ⟨a, hpow ha⟩).val + (reesMonomial I n ⟨b, hpow hb⟩).val := by
      apply Subtype.ext
      exact map_add (monomial n) a b
    rw [he]
    exact Ideal.add_mem _ (ihA _) (ihB _)

theorem reesToAssociatedGraded_ker :
    RingHom.ker (reesToAssociatedGraded I).toRingHom =
      I.map (algebraMap R (reesAlgebra I)) := by
  apply le_antisymm
  · intro p hp
    have hp' : reesToAssociatedGraded I p = 0 := hp
    have hcoeff (n : ℕ) : (p.val : R[X]).coeff n ∈ I ^ (n + 1) := by
      apply (Ideal.gradedPiece_mk_eq_zero_iff (I := I) ⟨_, p.property n⟩).mp
      rw [← reesToAssociatedGraded_component, hp', DirectSum.zero_apply]
    have hsum : (∑ n ∈ p.val.support, (reesMonomial I n ⟨_, p.property n⟩).val) ∈
        I.map (algebraMap R (reesAlgebra I)) :=
      Ideal.sum_mem _ (fun n _ => reesMonomial_mem_map I n (hcoeff n) (p.property n))
    exact reesAlgebra.as_sum_support p ▸ hsum
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change reesToAssociatedGraded I (algebraMap R (reesAlgebra I) r) = 0
    rw [AlgHom.commutes]
    exact (Ideal.AssociatedGraded.algebraMap_eq_zero_iff r).mpr hr

/-- Restriction of the Rees algebra to the closed subscheme defined by `I`. -/
def reesCenterQuotientEquiv :
    (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))) ≃ₐ[R ⧸ I] I.AssociatedGraded :=
  AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    { __ := (Ideal.quotEquivOfEq (reesToAssociatedGraded_ker I).symm).trans
        (RingHom.quotientKerEquivOfSurjective (reesToAssociatedGraded_surjective I))
      commutes' r := (reesToAssociatedGraded I).commutes r }

@[simp]
theorem reesCenterQuotientEquiv_mk (p : reesAlgebra I) :
    reesCenterQuotientEquiv I (Ideal.Quotient.mk _ p) = reesToAssociatedGraded I p := by
  unfold reesCenterQuotientEquiv
  rfl

/-- The associated graded algebra is the base change of the Rees algebra along
the coefficient quotient. -/
theorem reesToAssociatedGraded_isBaseChange :
    IsBaseChange (R ⧸ I) (reesToAssociatedGraded I).toLinearMap := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (reesAlgebra I) I
  refine IsBaseChange.of_equiv (e.symm.trans (reesCenterQuotientEquiv I)).toLinearEquiv ?_
  intro p
  change reesCenterQuotientEquiv I (e.symm (1 ⊗ₜ[R] p)) = reesToAssociatedGraded I p
  rw [← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  exact (congrArg (reesCenterQuotientEquiv I) (e.symm_apply_apply _)).trans
    (reesCenterQuotientEquiv_mk I p)

section RegularSequence

variable {rs : List R} (h : RingTheory.Sequence.IsWeaklyRegular R rs)
  (hI : Ideal.ofList rs = I)

/-- Polynomial coordinates for the normal cone of a center cut out by a
weakly regular sequence. -/
def reesToNormalPolynomial :
    reesAlgebra.grade I →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I) where
  toRingHom := (h.associatedGradedEquiv hI).symm.toRingEquiv.toRingHom.comp
    (reesToAssociatedGraded I).toRingHom
  map_mem {n p} hp := by
    change ((h.associatedGradedEquiv hI).symm (reesToAssociatedGraded I p)).IsHomogeneous n
    rw [reesToAssociatedGraded_on_grade I n ⟨p, hp⟩]
    exact h.isHomogeneous_associatedGradedEquiv_symm_mk hI n _

theorem reesToNormalPolynomial_commutes (r : R) :
    reesToNormalPolynomial I h hI (algebraMap R (reesAlgebra I) r) =
      algebraMap R (MvPolynomial (Fin rs.length) (R ⧸ I)) r := by
  change (h.associatedGradedEquiv hI).symm
    (reesToAssociatedGraded I (algebraMap R (reesAlgebra I) r)) = _
  rw [AlgHom.commutes, ← Ideal.AssociatedGraded.algebraMap_quotient_mk r,
    AlgEquiv.commutes]
  exact (IsScalarTower.algebraMap_apply R (R ⧸ I) (MvPolynomial (Fin rs.length) (R ⧸ I)) r).symm

theorem reesToNormalPolynomial_isBaseChange :
    IsBaseChange (R ⧸ I)
      (AlgHom.mk (reesToNormalPolynomial I h hI).toRingHom
        (reesToNormalPolynomial_commutes I h hI)).toLinearMap := by
  let e := (reesToAssociatedGraded_isBaseChange I).equiv
  refine IsBaseChange.of_equiv (e.trans (h.associatedGradedEquiv hI).symm.toLinearEquiv) ?_
  intro p
  change (h.associatedGradedEquiv hI).symm (e (1 ⊗ₜ[R] p)) =
    (h.associatedGradedEquiv hI).symm (reesToAssociatedGraded I p)
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

private theorem reesToNormalPolynomial_irrelevant :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I)) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).map (reesToNormalPolynomial I h hI) :=
  HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (reesAlgebra.grade I)
    (reesToNormalPolynomial I h hI) (reesToNormalPolynomial_commutes I h hI)
    (reesToNormalPolynomial_isBaseChange I h hI)

/-- The inclusion of the fiber over the center into the Rees blowup. -/
def regularCenterFiberι :
    Proj (MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I)) ⟶
      Proj (reesAlgebra.grade I) :=
  Proj.map (reesToNormalPolynomial I h hI) (reesToNormalPolynomial_irrelevant I h hI)

theorem regularCenterFiber_isPullback :
    IsPullback (regularCenterFiberι I h hI)
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I)))
      (Proj.toSpecCoeff (reesAlgebra.grade I))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  Proj.isPullback_map_of_isBaseChange (reesAlgebra.grade I)
    (reesToNormalPolynomial I h hI) (reesToNormalPolynomial_commutes I h hI)
    (reesToNormalPolynomial_isBaseChange I h hI)

/-- The exceptional fiber of the affine blowup of a weakly regular center is
the projective spectrum of the polynomial algebra on its parameters. -/
def regularCenterFiberIso :
    Proj (MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I)) ≅
      pullback (Proj.toSpecCoeff (reesAlgebra.grade I))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  (regularCenterFiber_isPullback I h hI).isoPullback

theorem regularCenterFiberIso_over_center :
    (regularCenterFiberIso I h hI).hom ≫ pullback.snd _ _ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I)) :=
  (regularCenterFiber_isPullback I h hI).isoPullback_hom_snd

/-- The intrinsic twisting sheaf of the Rees blowup restricts to the usual
twisting sheaf of the polynomial fiber. -/
def regularCenterFiberTwistingSheafIso (j : ℤ) :
    (Scheme.Modules.pullback (regularCenterFiberι I h hI)).obj
      (Proj.twistingSheaf (reesAlgebra.grade I) j) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin rs.length) (R ⧸ I)) j := by
  have hs : Ideal.span (Set.range fun i : Fin rs.length => rs[(i : ℕ)]) = I :=
    (Ideal.ofList_eq_span_range_getElem rs).symm.trans hI
  have hmem (i : Fin rs.length) : rs[(i : ℕ)] ∈ I := by
    rw [← hs]
    exact Ideal.subset_span (Set.mem_range_self i)
  unfold regularCenterFiberι
  refine Proj.pullbackTwistingSheafIso _ _ (fun i : Fin rs.length =>
    reesAlgebra.monomialDegreeOne (hmem i))
    (fun _ => reesAlgebra.monomialDegreeOne_mem_grade _) ?_ j
  exact Proj.iSup_basicOpen_eq_top _ _ (reesAlgebra.irrelevant_eq_span_monomialDegreeOne hs).le

end RegularSequence

end
end DKInequality
