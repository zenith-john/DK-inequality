module

public import DKInequality.FourfoldPermutationSubscheme
public import DKInequality.FourfoldIsolatedVertex
import all DKInequality.FourfoldEllipticPencil
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The explicit product matrix has an actual vertex. -/

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

private theorem horizontalCubic_natDegree (c : ℂ) : (horizontalCubic c).natDegree = 3 := by
  have hdeg : (X + C (c ^ 2) : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  rw [horizontalCubic, sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  exact hdeg.trans_lt (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Each horizontal zero scheme on the elliptic factor has a point. -/
theorem ellipticHorizontalZeroScheme_nonempty (c : ℂ) :
    Nonempty (sectionZeroIdeal _ (ellipticHorizontalSection c)).subscheme := by
  have : Nontrivial (AdjoinRoot (horizontalCubic c)) :=
    (AdjoinRoot.nontrivial_iff_of_monic (horizontalCubic_monic c)).mpr (by
      rw [degree_eq_natDegree (horizontalCubic_monic c).ne_zero, horizontalCubic_natDegree]
      decide)
  let R := baseWeierstrassCurve.toProjective.ChartRing 2 ⧸ horizontalChartIdeal c
  have : Nontrivial R := ⟨⟨horizontalChartQuotientEquiv c 0, horizontalChartQuotientEquiv c 1,
    fun h ↦ zero_ne_one ((horizontalChartQuotientEquiv c).injective h)⟩⟩
  let I := sectionZeroIdeal _ (cubicHorizontalSection c)
  let e : baseEllipticCurve.toScheme ⟶ baseWeierstrassCurve.projModel :=
    (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom
  have : IsIso e := inferInstanceAs (IsIso (eqToIso
    baseWeierstrassCurve.toAbelianVariety_toScheme).hom)
  let d := asIso (pullback.snd e I.subschemeι)
  change Nonempty (sectionZeroIdeal ((InvertibleSheaf.pullback e).obj cubicHyperplane)
    (pullbackLineSection e (cubicHorizontalSection c))).subscheme
  rw [← sectionZeroIdeal_comap]
  let s := I.comapIso e ≪≫ d ≪≫ cubicHorizontalZeroSchemeIso c
  have h : Nonempty (PrimeSpectrum R) := inferInstance
  exact h.map s.inv

set_option backward.isDefEq.respectTransparency false in
private theorem exists_prod_point (A B : AbelianVariety ℂ) (x : A.toScheme) (y : B.toScheme) :
    ∃ z : (A.prod B).toScheme, prodSectionFst A B z = x ∧ prodSectionSnd A B z = y := by
  obtain ⟨z, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := A.toOver.hom) (g := B.toOver.hom) x y (Subsingleton.elim _ _)
  let e := eqToIso (AbelianVariety.prod_toScheme A B)
  have hz : e.hom (e.inv z) = z := by simp
  refine ⟨e.inv z, ?_, ?_⟩
  · change pullback.fst A.toOver.hom B.toOver.hom (e.hom (e.inv z)) = x
    rw [hz, hx]
  · change pullback.snd A.toOver.hom B.toOver.hom (e.hom (e.inv z)) = y
    rw [hz, hy]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sixfold_point
    (p : Fin 2 × Fin 3 → baseEllipticCurve.toScheme) :
    ∃ z : fourfoldAbelianBase.toScheme, ∀ i, abelianProductFactor i z = p i := by
  let E := baseEllipticCurve
  let E₂ := E.prod E
  have h (i : Fin 2) := exists_prod_point E E (p (i, 0)) (p (i, 1))
  choose t ht ht' using h
  have hu (i : Fin 2) := exists_prod_point E₂ E (t i) (p (i, 2))
  choose u hu hu' using hu
  obtain ⟨z, hz, hz'⟩ := exists_prod_point threefoldAbelianBase threefoldAbelianBase (u 0) (u 1)
  refine ⟨z, ?_⟩
  have htwo : (1 : Fin 2).succ = (2 : Fin 3) := by decide
  simp only [Prod.forall, Fin.forall_fin_succ, Fin.isValue, Fin.forall_fin_zero, and_true,
    abelianProductFactor, Fin.succ_zero_eq_one, htwo, Fin.reduceEq, ite_true, ite_false,
    Scheme.Hom.comp_apply]
  have hleft := (congrArg (prodSectionFst E₂ E) hz).trans (hu 0)
  have hright := (congrArg (prodSectionFst E₂ E) hz').trans (hu 1)
  exact ⟨⟨(congrArg (prodSectionFst E E) hleft).trans (ht 0),
      (congrArg (prodSectionSnd E E) hleft).trans (ht' 0),
      (congrArg (prodSectionSnd E₂ E) hz).trans (hu' 0)⟩,
    (congrArg (prodSectionFst E E) hright).trans (ht 1),
    (congrArg (prodSectionSnd E E) hright).trans (ht' 1),
    (congrArg (prodSectionSnd E₂ E) hz').trans (hu' 1)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite reduced vertex scheme on the abelian sixfold is nonempty. -/
theorem abelianHorizontalProductVertex_nonempty :
    Nonempty (vertexIdeal abelianHorizontalProductMatrix).subscheme := by
  have hex (p : Fin 2 × Fin 3) :
      ∃ x : baseEllipticCurve.toScheme,
        x ∈ (sectionZeroIdeal _ (ellipticHorizontalMatrix p.1 p.2)).support := by
    let I := sectionZeroIdeal _ (ellipticHorizontalMatrix p.1 p.2)
    have h : Nonempty I.subscheme := by
      change Nonempty (sectionZeroIdeal _ (ellipticHorizontalSection
        ((finProdFinEquiv (p.1, p.2)).val : ℂ))).subscheme
      exact ellipticHorizontalZeroScheme_nonempty _
    obtain ⟨x⟩ := h
    refine ⟨I.subschemeι x, ?_⟩
    change I.subschemeι x ∈ (I.support : Set baseEllipticCurve.toScheme)
    rw [← I.range_subschemeι]
    exact Set.mem_range_self x
  choose p hp using hex
  obtain ⟨z, hz⟩ := exists_sixfold_point p
  have h := (mem_support_abelianHorizontalProductVertex_iff z).mpr
    ⟨Equiv.refl _, fun j ↦ by simpa only [Equiv.refl_apply, hz] using hp j⟩
  change z ∈ ((vertexIdeal abelianHorizontalProductMatrix).support : Set fourfoldAbelianBase.toScheme) at h
  rw [← Scheme.IdealSheafData.range_subschemeι] at h
  exact h.nonempty

/-- The actual blowup chart near every vertex of the explicit matrix is étale
over the manuscript's local model. -/
theorem abelianHorizontalProductVertex_exists_etale_firstImageBlowup
    (z : (vertexIdeal abelianHorizontalProductMatrix).subscheme) :
    ∃ V : fourfoldAbelianBase.toScheme.affineOpens,
      (vertexIdeal abelianHorizontalProductMatrix).subschemeι z ∈ V.val ∧
      ∃ g : (firstImageBlowupOpen ℂ fourfoldAbelianBase.toOver.hom abelianHorizontalProductMatrix V).toScheme ⟶
        LocalFourfold.imageChartBlowupS ℂ,
        Etale g := by
  have : IsFinite ((vertexIdeal abelianHorizontalProductMatrix).subschemeι ≫
      fourfoldAbelianBase.toOver.hom) := abelianHorizontalProductVertex_finite
  have : IsReduced (vertexIdeal abelianHorizontalProductMatrix).subscheme :=
    abelianHorizontalProductVertex_reduced
  exact exists_etale_firstImageBlowup_near_reduced_vertex fourfoldAbelianBase.toOver.hom
    abelianHorizontalProductMatrix z

end DKInequality.ProjectiveFourfold
