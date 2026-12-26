module

public import DKInequality.ThreefoldVeryAmpleSegre
public import DKInequality.FourfoldProjective
import all DKInequality.AbelianPolarizations
import all DKInequality.PolynomialProjectiveLine

/-! Very ampleness of the external cubic polarization on the actual abelian threefold. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

attribute [local instance] MvPolynomial.gradedAlgebra

namespace VeryAmple

/-- A change of projective coordinates preserves the class of the hyperplane. -/
theorem hyper_of_basis {ι : Type} {n : ℕ} (b : Module.Basis ι ℂ (Fin (n+1) → ℂ)) :
    LineBundleClass.pullback (polynomialProjectiveBasisIso ℂ b).hom
        (LineBundleClass.mk (projectiveOOne ℂ n)) = LineBundleClass.mk (hyper ι) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj]
  obtain ⟨hf, hh⟩ := polynomialProjectiveBasisIso_hom_eq ℂ b
  rw [hh]
  exact ⟨Proj.pullbackTwistingSheafIso (polynomialBasisGradedHom ℂ b) hf
    (SymmetricAlgebra.ι ℂ (Fin (n+1) → ℂ))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ _ id (by simp)) 1⟩

private theorem cubic_hyper :
    LineBundleClass.pullback cubicEmbedding (LineBundleClass.mk (projectiveOOne ℂ 2)) =
      LineBundleClass.mk cubicHyperplane := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj]
  exact ⟨Proj.pullbackTwistingSheafIso cubicPresentation
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ cubicPresentation_surjective)
    (SymmetricAlgebra.ι ℂ (Fin 3 → ℂ))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ _ id (by simp)) 1⟩

/-- The cubic polarization of the elliptic curve is induced by its plane embedding. -/
theorem elliptic : Embedded baseEllipticCurve baseEllipticHyperplane (Fin 3) := by
  let e : baseEllipticCurve.toScheme ⟶ baseWeierstrassCurve.projModel :=
    (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom
  have he : IsIso e :=
    inferInstanceAs (IsIso (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom)
  let d := polynomialProjectiveSpaceIso ℂ 3
  have hc : IsClosedImmersion cubicEmbedding := by
    exact Proj.isClosedImmersion_map _ _ cubicPresentation_surjective
  refine ⟨e ≫ cubicEmbedding ≫ d.inv, inferInstance, ?_, ?_⟩
  · have hd : d.hom ≫ projectiveSpaceMap ℂ 2 = base (Fin 3) :=
      polynomialProjectiveSpaceIso_over ℂ 3
    rw [Category.assoc, Category.assoc, ← hd, Iso.inv_hom_id_assoc]
    change e ≫ cubicEmbedding ≫ TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 3 → ℂ) = _
    rw [cubicEmbedding_over]
    have hw := Over.w (eqToHom baseWeierstrassCurve.toAbelianVariety_toOver)
    rw [Over.eqToHom_left] at hw
    exact hw
  · have hd : LineBundleClass.pullback d.hom (LineBundleClass.mk (projectiveOOne ℂ 2)) =
        LineBundleClass.mk (hyper (Fin 3)) :=
      hyper_of_basis (n := 2) (Pi.basisFun ℂ (Fin 3))
    rw [← hd, LineBundleClass.pullback_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← LineBundleClass.pullback_comp, cubic_hyper, LineBundleClass.pullback_mk]
    rfl

/-- Reindex the finite coordinate family by a standard basis. -/
theorem Embedded.projective {A : AbelianVariety ℂ} {L : InvertibleSheaf A.toScheme}
    {ι : Type} [Fintype ι] (h : Embedded A L ι)
    (n : ℕ) (hn : Fintype.card ι = n + 1) :
    ∃ f : A.toScheme ⟶ Proj (projectiveGrading ℂ n), IsClosedImmersion f ∧
      f ≫ projectiveSpaceMap ℂ n = A.toOver.hom ∧
      LineBundleClass.pullback f (LineBundleClass.mk (projectiveOOne ℂ n)) =
        LineBundleClass.mk L := by
  obtain ⟨i, hi, his, hil⟩ := h
  let b := (Pi.basisFun ℂ (Fin (n+1))).reindex (Fintype.equivFinOfCardEq hn).symm
  let d := polynomialProjectiveBasisIso ℂ b
  refine ⟨i ≫ d.hom, inferInstance, ?_, ?_⟩
  · have hd : d.hom ≫ projectiveSpaceMap ℂ n = base ι :=
      polynomialProjectiveBasisIso_over ℂ b
    rw [Category.assoc, hd, his]
  · rw [← LineBundleClass.pullback_comp, hyper_of_basis b, hil]

end VeryAmple

theorem threefoldHyperplane_segre :
    VeryAmple.Embedded threefoldAbelianBase threefoldHyperplane ((Fin 3 × Fin 3) × Fin 3) :=
  (VeryAmple.elliptic.prod VeryAmple.elliptic).prod VeryAmple.elliptic

/-- The exterior cubic polarization on E³ realizes a closed immersion into ℙ²⁶
over ℂ with the prescribed hyperplane class. -/
theorem threefoldHyperplane_veryAmple :
    ∃ f : threefoldAbelianBase.toScheme ⟶ Proj (projectiveGrading ℂ 26), IsClosedImmersion f ∧
      f ≫ projectiveSpaceMap ℂ 26 = threefoldAbelianBase.toOver.hom ∧
      LineBundleClass.pullback f (LineBundleClass.mk (projectiveOOne ℂ 26)) =
        LineBundleClass.mk threefoldHyperplane :=
  threefoldHyperplane_segre.projective 26 (by simp)

end DKInequality
