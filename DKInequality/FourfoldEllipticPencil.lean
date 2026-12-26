module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import DKInequality.FourfoldProductVertex
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import DKInequality.FourfoldImageDualFrame
import DKInequality.SectionTensorCoefficients
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The affine equations of the horizontal sections of the chosen cubic. -/

open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

/-- Substituting (y=c) into the affine Weierstrass equation gives this polynomial. -/
def horizontalCubic (c : ℂ) : ℂ[X] := X ^ 3 - X - C (c ^ 2)

/-- Horizontal sections away from the discriminant are separable. -/
theorem horizontalCubic_separable (c : ℂ) (h : 4 - 27 * c ^ 4 ≠ 0) :
    (horizontalCubic c).Separable := by
  let d : ℂ[X] := 3 * X ^ 2 - 1
  have hd : derivative (horizontalCubic c) = d := by
    simp [horizontalCubic, d, derivative_pow, map_ofNat]
  rw [separable_def, hd]
  let a : ℂ[X] := -6 * X + 9 * C (c ^ 2)
  let z : ℂ := 4 - 27 * c ^ 4
  have hb : (3 * a) * horizontalCubic c + (-a * X - 4) * d = C z := by
    have hc : C (c ^ 4) = (C (c ^ 2) : ℂ[X]) ^ 2 := by
      rw [← map_pow, ← pow_mul]
    simp only [z, map_sub, map_mul, map_ofNat, hc]
    unfold horizontalCubic a d
    ring
  refine ⟨C z⁻¹ * (3 * a), C z⁻¹ * (-a * X - 4), ?_⟩
  calc
    _ = C z⁻¹ * ((3 * a) * horizontalCubic c + (-a * X - 4) * d) := by ring
    _ = 1 := by rw [hb, ← map_mul, inv_mul_cancel₀ h, map_one]

/-- The six heights (0,1,ldots,5) all avoid the discriminant. -/
theorem horizontalCubic_fin_separable (i : Fin 6) : (horizontalCubic (i.val : ℂ)).Separable := by
  apply horizontalCubic_separable
  fin_cases i <;> norm_num

/-- Every affine horizontal fiber has a monic cubic equation. -/
theorem horizontalCubic_monic (c : ℂ) : (horizontalCubic c).Monic := by
  have hdeg : degree (X + C (c ^ 2) : ℂ[X]) ≤ 1 :=
    (degree_add_le _ _).trans (max_le (by simp) ((degree_C_le).trans (by norm_num)))
  rw [horizontalCubic, sub_sub]
  exact monic_X_pow_sub (hdeg.trans_lt (by norm_num))

/-- The six affine coordinate rings for the horizontal slices are finite
over the ground field and reduced. -/
theorem horizontalCubic_fin_quotient_finite_reduced (i : Fin 6) :
    Module.Finite ℂ (AdjoinRoot (horizontalCubic (i.val : ℂ))) ∧
      IsReduced (AdjoinRoot (horizontalCubic (i.val : ℂ))) := by
  refine ⟨(horizontalCubic_monic _).finite_adjoinRoot, ?_⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp (horizontalCubic_fin_separable i).squarefree.isRadical)

private abbrev Cubic := baseWeierstrassCurve.toProjective

private def horizontalForm (c : ℂ) : Cubic.grading 1 :=
  ⟨Cubic.coord 1, Cubic.coord_mem_grading 1⟩ -
    c • (⟨Cubic.coord 2, Cubic.coord_mem_grading 2⟩ : Cubic.grading 1)

def cubicHorizontalSection (c : ℂ) : LineSection cubicHyperplane :=
  cubicHyperplane.obj.unitHomEquivTop.symm
    (Proj.toTwistingSheaf Cubic.grading (rfl : (1 : ℤ) = 1) ⊤ (horizontalForm c))

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal pencil (Y-cZ) on the elliptic factor, as actual
sections of the hyperplane bundle used by the abelian base. -/
def ellipticHorizontalSection (c : ℂ) : LineSection baseEllipticHyperplane :=
  pullbackLineSection (eqToHom baseWeierstrassCurve.toAbelianVariety_toScheme)
    (cubicHorizontalSection c)

set_option backward.isDefEq.respectTransparency false in
private theorem cubicHorizontalSection_open (c : ℂ) :
    lineSectionOpen (cubicHorizontalSection c) =
      Proj.basicOpen Cubic.grading (horizontalForm c : Cubic.CoordinateRing) := by
  have he : (cubicHorizontalSection c).app ⊤ (1 : Γ(baseWeierstrassCurve.projModel, ⊤)) =
      Proj.toTwistingSheaf Cubic.grading (rfl : (1 : ℤ) = 1) ⊤ (horizontalForm c) :=
    (Scheme.Modules.unitHomEquivTop_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [lineSectionOpen, he]
  exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    Cubic.coord Cubic.coord_mem_grading
    (Proj.iSup_basicOpen_eq_top _ _ Cubic.irrelevant_le_span_range_coord) 1 (horizontalForm c)

set_option backward.isDefEq.respectTransparency false in
def cubicZChart : baseWeierstrassCurve.projModel.affineOpens :=
  ⟨Proj.basicOpen Cubic.grading (Cubic.coord 2),
    Proj.isAffineOpen_basicOpen _ _ (Cubic.coord_mem_grading 2) one_pos⟩

/-- The regular function (Y − cZ)/Z on the standard affine chart. -/
def cubicHorizontalCoefficient (c : ℂ) : Γ(baseWeierstrassCurve.projModel, cubicZChart) :=
  Proj.awayToSection Cubic.grading (Cubic.coord 2)
    (HomogeneousLocalization.Away.mk Cubic.grading (Cubic.coord_mem_grading 2) 1 (horizontalForm c)
      (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal zero scheme on the standard affine chart is cut out by
its dehomogenized coordinate. -/
theorem cubicHorizontalSection_ideal_zChart (c : ℂ) :
    (sectionZeroIdeal _ (cubicHorizontalSection c)).ideal cubicZChart =
      Ideal.span {cubicHorizontalCoefficient c} := by
  let V := cubicZChart
  let w : Γ(cubicHyperplane.obj, V) := Proj.twistingSheaf.chartGenerator 1 (Cubic.coord 2)
    (Cubic.coord_mem_grading 2) V.val le_rfl
  have : TauCeti.SheafOfModules.IsInvertible (R := baseWeierstrassCurve.projModel.ringCatSheaf)
      (Proj.twistingSheaf Cubic.grading 1) := cubicHyperplane.property
  have hw : cubicHyperplane.obj.nonvanishingLocus w = V.val :=
    Proj.twistingSheaf.nonvanishingLocus_chartGenerator 1 (Cubic.coord_mem_grading 2) V.val le_rfl
  have hgen (U : baseWeierstrassCurve.projModel.Opens) (i : U ⟶ V.val) :
      Function.Bijective fun r : Γ(baseWeierstrassCurve.projModel, U) ↦
        r • cubicHyperplane.obj.presheaf.map i.op w := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff w (𝟙 V.val)).mp hw.ge U i
  let frame := normalizedDualFrameOfGenerator cubicHyperplane V w hgen
  rw [sectionZeroIdeal_ideal_eq_span_coefficient _ _ V frame]
  congr 2
  apply sectionCoefficient_eq_of_app_one cubicHyperplane _ V frame w _
    (normalizedDualFrameOfGenerator_pairing cubicHyperplane V w hgen)
  have htop : (cubicHorizontalSection c).app ⊤ (1 : Γ(baseWeierstrassCurve.projModel, ⊤)) =
      Proj.toTwistingSheaf Cubic.grading (rfl : (1 : ℤ) = 1) ⊤ (horizontalForm c) :=
    (Scheme.Modules.unitHomEquivTop_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [← LineSection.restrict_app_one, htop]
  erw [Proj.res_toTwistingSheaf]
  exact Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 (horizontalForm c)
    (Cubic.coord_mem_grading 2)

/-- The coordinate ring is the pinned affine chart presentation. -/
def cubicZChartSectionsEquiv :
    Γ(baseWeierstrassCurve.projModel, cubicZChart) ≃+*
      baseWeierstrassCurve.toProjective.ChartRing 2 :=
  ((Proj.basicOpenIsoAway Cubic.grading _ (Cubic.coord_mem_grading 2) one_pos).symm.commRingCatIsoToRingEquiv).trans
    (Cubic.awayEquivChartRing 2)

set_option backward.isDefEq.respectTransparency false in
/-- The actual dehomogenized generator corresponds to the class of Y − cZ
in the chart quotient, where Z equals one. -/
theorem cubicZChartSectionsEquiv_horizontalCoefficient (c : ℂ) :
    cubicZChartSectionsEquiv (cubicHorizontalCoefficient c) =
      Ideal.Quotient.mk _ (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2) := by
  let p : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2
  have hp : Ideal.Quotient.mk _ p = (horizontalForm c : Cubic.CoordinateRing) := by
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {Cubic.polynomial})
    change q p = _
    change q p = Cubic.coord 1 - c • Cubic.coord 2
    have hc : q (MvPolynomial.C c) = algebraMap ℂ Cubic.CoordinateRing c :=
      q.commutes c
    simp only [p, map_sub, map_mul, hc]
    exact congrArg (Cubic.coord 1 - ·) (Algebra.smul_def c (Cubic.coord 2)).symm
  let e := Proj.basicOpenIsoAway Cubic.grading _ (Cubic.coord_mem_grading 2) one_pos
  change Cubic.awayEquivChartRing 2 (e.inv (Proj.awayToSection Cubic.grading (Cubic.coord 2)
    (HomogeneousLocalization.Away.mk Cubic.grading (Cubic.coord_mem_grading 2) 1
      (horizontalForm c) (by simp)))) = Ideal.Quotient.mk _ p
  have he : e.hom = Proj.awayToSection Cubic.grading (Cubic.coord 2) :=
    Proj.basicOpenIsoAway_hom Cubic.grading _ (Cubic.coord_mem_grading 2) one_pos
  rw [← he, CategoryTheory.Iso.hom_inv_id_apply]
  have hp' : Ideal.Quotient.mk _ p ∈ Cubic.grading (1 • 1) := by
    rw [hp]
    simp
  rw [← Cubic.awayEquivChartRing_mk 2 hp']
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, hp]

/-- The ideal of the horizontal equation in the pinned chart presentation. -/
def horizontalChartIdeal (c : ℂ) : Ideal (baseWeierstrassCurve.toProjective.ChartRing 2) :=
  Ideal.span {Ideal.Quotient.mk _ (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2)}

private theorem cubicPolynomial_eq :
    Cubic.polynomial =
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
        (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) := by
  simp [Cubic, WeierstrassCurve.Projective.polynomial, baseWeierstrassCurve, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Eliminating Y and Z in the affine chart gives the univariate cubic. -/
def horizontalChartQuotientEquiv (c : ℂ) :
    AdjoinRoot (horizontalCubic c) ≃ₐ[ℂ]
      (baseWeierstrassCurve.toProjective.ChartRing 2 ⧸ horizontalChartIdeal c) := by
  let T := Cubic.ChartRing 2 ⧸ horizontalChartIdeal c
  let : Algebra ℂ T := inferInstanceAs (Algebra ℂ (Cubic.ChartRing 2 ⧸ horizontalChartIdeal c))
  let q := Ideal.Quotient.mkₐ ℂ (horizontalChartIdeal c)
  let q₀ := Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range (Cubic.chartRelation 2)))
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] T := q.comp q₀
  have hq : Function.Surjective φ :=
    (Ideal.Quotient.mkₐ_surjective ℂ _).comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have hz : φ (MvPolynomial.X 2) = 1 := by
    have h : q₀ (MvPolynomial.X 2 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
        ⟨1, Cubic.chartRelation_one 2⟩)
    have h' := congrArg q h
    change φ (MvPolynomial.X 2 - 1) = q 0 at h'
    simpa only [map_sub, map_one, map_zero, sub_eq_zero] using h'
  have hy : φ (MvPolynomial.X 1) = φ (MvPolynomial.C c) := by
    have h : φ (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [q₀]))
    rw [map_sub, map_mul, hz] at h
    exact (sub_eq_zero.mp h).trans (mul_one (φ (MvPolynomial.C c)))
  have hw : φ Cubic.polynomial = 0 := by
    have h : q₀ Cubic.polynomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
        ⟨0, Cubic.chartRelation_zero 2⟩)
    have h' := congrArg q h
    change φ Cubic.polynomial = q 0 at h'
    simpa only [map_zero] using h'
  let z := φ (MvPolynomial.X 0)
  have hp : (horizontalCubic c).eval₂ (algebraMap ℂ T) z = 0 := by
    rw [cubicPolynomial_eq, map_sub, map_mul, map_pow, map_sub, map_pow, map_mul, map_pow, hz, hy,
      show φ (MvPolynomial.C c) = (algebraMap ℂ T) c from φ.commutes c] at hw
    let F : ℂ[X] →+* T := eval₂RingHom (algebraMap ℂ T) z
    change F (horizontalCubic c) = 0
    have hX : F X = φ (MvPolynomial.X 0) := eval₂_X _ _
    have hC : F (C (c ^ 2)) = (algebraMap ℂ T) (c ^ 2) := eval₂_C _ _
    rw [horizontalCubic, map_sub, map_sub, map_pow, hX, hC, map_pow]
    linear_combination -hw
  let g : AdjoinRoot (horizontalCubic c) →ₐ[ℂ] T :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℂ T) z (by exact hp)
  let ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] AdjoinRoot (horizontalCubic c) :=
    MvPolynomial.aeval ![AdjoinRoot.root _, algebraMap ℂ _ c, 1]
  have hcomp : g.comp ψ = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ψ, g, z, hy, hz]
  have hg : Function.Surjective (g ∘ ψ) := by
    change Function.Surjective (g.comp ψ)
    rw [hcomp]
    exact hq
  let B := AdjoinRoot (horizontalCubic c)
  let v : B := AdjoinRoot.root _
  have hψ0 : ψ (MvPolynomial.X 0) = v := MvPolynomial.aeval_X _ _
  have hψ1 : ψ (MvPolynomial.X 1) = AdjoinRoot.of (horizontalCubic c) c :=
    MvPolynomial.aeval_X _ _
  have hψ2 : ψ (MvPolynomial.X 2) = 1 := MvPolynomial.aeval_X _ _
  have hψw : ψ Cubic.polynomial = 0 := by
    rw [cubicPolynomial_eq, map_sub, map_mul, map_pow, map_sub, map_pow, map_mul, map_pow,
      hψ0, hψ1, hψ2]
    have hroot : v ^ 3 - v - (AdjoinRoot.of (horizontalCubic c) c) ^ 2 = 0 := by
      have h := AdjoinRoot.eval₂_root (horizontalCubic c)
      change eval₂ (AdjoinRoot.of (horizontalCubic c)) v (X ^ 3 - X - C (c ^ 2)) = 0 at h
      rwa [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_pow] at h
    linear_combination -hroot
  have hker₀ : Ideal.span (Set.range (Cubic.chartRelation 2)) ≤ RingHom.ker ψ := by
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
    change ψ (Cubic.chartRelation 2 i) = 0
    fin_cases i
    · change ψ (Cubic.chartRelation 2 0) = 0
      simpa only [Cubic.chartRelation_zero] using hψw
    · change ψ (Cubic.chartRelation 2 1) = 0
      rw [Cubic.chartRelation_one, map_sub, map_one, hψ2, sub_self]
  let ψ₀ : Cubic.ChartRing 2 →ₐ[ℂ] B :=
    Ideal.Quotient.liftₐ _ ψ fun p hp ↦ RingHom.mem_ker.mp (hker₀ hp)
  have hψcomp : ψ₀.comp q₀ = ψ := Ideal.Quotient.liftₐ_comp ..
  have hker : horizontalChartIdeal c ≤ RingHom.ker ψ₀ := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change (ψ₀.comp q₀) (MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2) = 0
    rw [hψcomp, map_sub, map_mul, hψ1, hψ2, mul_one]
    have hC : ψ (MvPolynomial.C c) = AdjoinRoot.of (horizontalCubic c) c := ψ.commutes c
    rw [hC, sub_self]
  let f : T →ₐ[ℂ] B := Ideal.Quotient.liftₐ _ ψ₀
    fun p hp ↦ RingHom.mem_ker.mp (hker hp)
  have hfcomp : f.comp q = ψ₀ := Ideal.Quotient.liftₐ_comp ..
  have hleft : f.comp g = AlgHom.id ℂ B := by
    apply AdjoinRoot.algHom_ext
    change f (g v) = v
    rw [show g v = z from AdjoinRoot.liftAlgHom_root ..]
    change ((f.comp q).comp q₀) (MvPolynomial.X 0) = v
    rw [hfcomp, hψcomp, hψ0]
  have hleft' : Function.LeftInverse f g := fun b ↦ DFunLike.congr_fun hleft b
  exact AlgEquiv.ofBijective g ⟨hleft'.injective, Function.Surjective.of_comp hg⟩

/-- The coordinate ring of the horizontal slice is finite over ℂ. -/
theorem horizontalChartQuotient_finite (c : ℂ) :
    Module.Finite ℂ (baseWeierstrassCurve.toProjective.ChartRing 2 ⧸ horizontalChartIdeal c) :=
  have : Module.Finite ℂ (AdjoinRoot (horizontalCubic c)) :=
    (horizontalCubic_monic c).finite_adjoinRoot
  Module.Finite.equiv (horizontalChartQuotientEquiv c).toLinearEquiv

/-- The six selected horizontal slices have reduced chart rings. -/
theorem horizontalChartQuotient_reduced (i : Fin 6) :
    IsReduced (baseWeierstrassCurve.toProjective.ChartRing 2 ⧸ horizontalChartIdeal (i.val : ℂ)) :=
  have : IsReduced (AdjoinRoot (horizontalCubic (i.val : ℂ))) :=
    (horizontalCubic_fin_quotient_finite_reduced i).2
  isReduced_of_injective (horizontalChartQuotientEquiv (i.val : ℂ)).symm.toRingEquiv
    (horizontalChartQuotientEquiv (i.val : ℂ)).symm.injective

set_option backward.isDefEq.respectTransparency false in
private theorem cubicHorizontalSection_support_subset_zChart (c : ℂ) :
    ((sectionZeroIdeal _ (cubicHorizontalSection c)).support : Set baseWeierstrassCurve.projModel) ⊆
      (Proj.basicOpen Cubic.grading (Cubic.coord 2) : Set baseWeierstrassCurve.projModel) := by
  intro x hx
  have hx' : (horizontalForm c : Cubic.CoordinateRing) ∈ x.asHomogeneousIdeal := by
    have h := lineSectionOpen_eq_support_compl (cubicHorizontalSection c)
    rw [cubicHorizontalSection_open] at h
    by_contra hn
    exact (h.le (show x ∈ Proj.basicOpen Cubic.grading (horizontalForm c : Cubic.CoordinateRing)
      from hn)) hx
  by_contra hz
  obtain ⟨q, hq⟩ := (baseWeierstrassCurve.mem_range_projModelZero_iff x).mpr hz
  have hy : Cubic.coord 1 ∉ x.asHomogeneousIdeal := by
    change x ∈ Proj.basicOpen Cubic.grading (Cubic.coord 1)
    rw [← hq, baseWeierstrassCurve.projModelZero_mem_basicOpen_iff]
  have hz' : Cubic.coord 2 ∈ x.asHomogeneousIdeal := by
    exact not_not.mp hz
  let P := x.asHomogeneousIdeal.toIdeal
  change (horizontalForm c : Cubic.CoordinateRing) ∈ P at hx'
  change Cubic.coord 2 ∈ P at hz'
  have hc : (c • Cubic.coord 2 : Cubic.CoordinateRing) ∈ P := by
    exact (Algebra.smul_def c (Cubic.coord 2)).symm ▸ P.mul_mem_left _ hz'
  apply hy
  change Cubic.coord 1 ∈ P
  have hh := P.add_mem hx' hc
  change Cubic.coord 1 - c • Cubic.coord 2 + c • Cubic.coord 2 ∈ P at hh
  simpa only [sub_add_cancel] using hh

set_option backward.isDefEq.respectTransparency false in
/-- The projective zero subscheme lies wholly in the affine chart and is
the spectrum of the horizontal chart quotient. -/
def cubicHorizontalZeroSchemeIso (c : ℂ) :
    (sectionZeroIdeal _ (cubicHorizontalSection c)).subscheme ≅
      Spec (.of (baseWeierstrassCurve.toProjective.ChartRing 2 ⧸ horizontalChartIdeal c)) := by
  let I := sectionZeroIdeal _ (cubicHorizontalSection c)
  let V := cubicZChart
  have hr : (I.subschemeCover.f V).opensRange = ⊤ := by
    rw [I.opensRange_subschemeCover_map]
    apply top_unique
    intro x _
    have hs : I.subschemeι x ∈ (I.support : Set baseWeierstrassCurve.projModel) := by
      rw [← I.range_subschemeι]
      exact Set.mem_range_self x
    exact cubicHorizontalSection_support_subset_zChart c hs
  have : IsIso (I.subschemeCover.f V) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ hr
  have he : horizontalChartIdeal c =
      (I.ideal V).map cubicZChartSectionsEquiv.toRingHom := by
    change horizontalChartIdeal c =
      ((sectionZeroIdeal _ (cubicHorizontalSection c)).ideal cubicZChart).map _
    rw [cubicHorizontalSection_ideal_zChart, Ideal.map_span, Set.image_singleton]
    unfold horizontalChartIdeal
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, cubicZChartSectionsEquiv_horizontalCoefficient]
  let e := Ideal.quotientEquiv (I.ideal V) (horizontalChartIdeal c) cubicZChartSectionsEquiv he
  exact (asIso (I.subschemeCover.f V)).symm ≪≫
    Scheme.Spec.mapIso e.toCommRingCatIso.symm.op

set_option backward.isDefEq.respectTransparency false in
/-- Each horizontal zero subscheme is finite over the ground field. -/
theorem cubicHorizontalZeroScheme_finite (c : ℂ) :
    IsFinite ((sectionZeroIdeal _ (cubicHorizontalSection c)).subschemeι ≫
      baseWeierstrassCurve.projModelOver) := by
  let I := sectionZeroIdeal _ (cubicHorizontalSection c)
  let f := I.subschemeι ≫ baseWeierstrassCurve.projModelOver
  let R := Cubic.ChartRing 2 ⧸ horizontalChartIdeal c
  have : Module.Finite ℂ R := horizontalChartQuotient_finite c
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  have : Finite I.subscheme :=
    Finite.of_injective _ (cubicHorizontalZeroSchemeIso c).hom.isOpenEmbedding.injective
  have : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  exact IsFinite.of_locallyQuasiFinite f

/-- The six horizontal zero subschemes are reduced. -/
theorem cubicHorizontalZeroScheme_reduced (i : Fin 6) :
    IsReduced (sectionZeroIdeal _ (cubicHorizontalSection (i.val : ℂ))).subscheme := by
  have := horizontalChartQuotient_reduced i
  exact isReduced_of_isOpenImmersion (cubicHorizontalZeroSchemeIso (i.val : ℂ)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal zero schemes on the actual elliptic base are finite. -/
theorem ellipticHorizontalZeroScheme_finite (c : ℂ) :
    IsFinite ((sectionZeroIdeal _ (ellipticHorizontalSection c)).subschemeι ≫
      baseEllipticCurve.toOver.hom) := by
  let e : baseEllipticCurve.toScheme ⟶ baseWeierstrassCurve.projModel :=
    (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom
  have : IsIso e := inferInstanceAs (IsIso (eqToIso
    baseWeierstrassCurve.toAbelianVariety_toScheme).hom)
  let I := sectionZeroIdeal _ (cubicHorizontalSection c)
  have he : e ≫ baseWeierstrassCurve.projModelOver = baseEllipticCurve.toOver.hom := by
    have hw := Over.w (eqToHom baseWeierstrassCurve.toAbelianVariety_toOver)
    rw [Over.eqToHom_left] at hw
    exact hw
  have : IsFinite (I.subschemeι ≫ baseWeierstrassCurve.projModelOver) :=
    cubicHorizontalZeroScheme_finite c
  have h := I.isFinite_comap_subschemeι_comp baseWeierstrassCurve.projModelOver e
  rw [he, sectionZeroIdeal_comap] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The selected horizontal zero schemes on the elliptic factor are reduced. -/
theorem ellipticHorizontalZeroScheme_reduced (i : Fin 6) :
    IsReduced (sectionZeroIdeal _ (ellipticHorizontalSection (i.val : ℂ))).subscheme := by
  let e : baseEllipticCurve.toScheme ⟶ baseWeierstrassCurve.projModel :=
    (eqToIso baseWeierstrassCurve.toAbelianVariety_toScheme).hom
  have : IsIso e := inferInstanceAs (IsIso (eqToIso
    baseWeierstrassCurve.toAbelianVariety_toScheme).hom)
  let I := sectionZeroIdeal _ (cubicHorizontalSection (i.val : ℂ))
  have : IsReduced I.subscheme := cubicHorizontalZeroScheme_reduced i
  change IsReduced (sectionZeroIdeal ((InvertibleSheaf.pullback e).obj cubicHyperplane)
    (pullbackLineSection e (cubicHorizontalSection (i.val : ℂ)))).subscheme
  rw [← sectionZeroIdeal_comap]
  exact isReduced_of_isOpenImmersion ((I.comapIso e).hom ≫ pullback.snd e I.subschemeι)

set_option backward.isDefEq.respectTransparency false in
private theorem mem_cubicHorizontalSection_support_iff (c : ℂ)
    (x : baseWeierstrassCurve.projModel) :
    x ∈ (sectionZeroIdeal _ (cubicHorizontalSection c)).support ↔
      (horizontalForm c : Cubic.CoordinateRing) ∈ x.asHomogeneousIdeal := by
  have h := lineSectionOpen_eq_support_compl (cubicHorizontalSection c)
  rw [cubicHorizontalSection_open] at h
  have hx := SetLike.ext_iff.mp h x
  change (¬ _ ) ↔ (¬ _ ) at hx
  exact (not_iff_not.mp hx).symm

set_option backward.isDefEq.respectTransparency false in
/-- Distinct heights give disjoint zero supports for the actual sections
on the elliptic factor. -/
theorem ellipticHorizontalSection_disjoint {c d : ℂ} (hcd : c ≠ d) :
    Disjoint ((sectionZeroIdeal _ (ellipticHorizontalSection c)).support : Set baseEllipticCurve.toScheme)
      ((sectionZeroIdeal _ (ellipticHorizontalSection d)).support : Set baseEllipticCurve.toScheme) := by
  apply Set.disjoint_left.mpr
  intro x hxc hxd
  let e := eqToHom baseWeierstrassCurve.toAbelianVariety_toScheme
  have hmem (z : ℂ) :
      x ∈ (sectionZeroIdeal _ (ellipticHorizontalSection z)).support ↔
        e x ∈ (sectionZeroIdeal _ (cubicHorizontalSection z)).support := by
    have h := lineSectionOpen_pullback e (cubicHorizontalSection z)
    change lineSectionOpen (ellipticHorizontalSection z) = _ at h
    rw [lineSectionOpen_eq_support_compl, lineSectionOpen_eq_support_compl] at h
    have hx := SetLike.ext_iff.mp h x
    change (¬ _ ) ↔ (¬ _ ) at hx
    exact not_iff_not.mp hx
  let P := (e x).asHomogeneousIdeal.toIdeal
  have hc : (horizontalForm c : Cubic.CoordinateRing) ∈ P :=
    (mem_cubicHorizontalSection_support_iff c (e x)).mp ((hmem c).mp hxc)
  have hd : (horizontalForm d : Cubic.CoordinateRing) ∈ P :=
    (mem_cubicHorizontalSection_support_iff d (e x)).mp ((hmem d).mp hxd)
  have hz : (d - c) • Cubic.coord 2 ∈ P := by
    have hh := P.sub_mem hc hd
    change (Cubic.coord 1 - c • Cubic.coord 2) - (Cubic.coord 1 - d • Cubic.coord 2) ∈ P at hh
    rw [sub_smul]
    convert hh using 1
    abel
  have hz' : Cubic.coord 2 ∈ P := by
    have hh : (d - c)⁻¹ • ((d - c) • Cubic.coord 2) ∈ P :=
      (Algebra.smul_def (d - c)⁻¹ ((d - c) • Cubic.coord 2)).symm ▸ P.mul_mem_left _ hz
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcd.symm), one_smul] at hh
  exact (cubicHorizontalSection_support_subset_zChart c ((hmem c).mp hxc)) hz'

/-- The specific six elliptic sections at heights (0,1,ldots,5). -/
@[expose] def ellipticHorizontalMatrix (i : Fin 2) (j : Fin 3) : LineSection baseEllipticHyperplane :=
  ellipticHorizontalSection ((finProdFinEquiv (i, j)).val : ℂ)

/-- The concrete matrix on the sixfold obtained from these horizontal slices. -/
@[expose] def abelianHorizontalProductMatrix : AbelianSectionMatrix :=
  abelianProductSectionMatrix ellipticHorizontalMatrix

/-- The support of the explicit horizontal product matrix is the union of
permutation loci, with no hypothesis on the selected elliptic sections. -/
theorem mem_support_abelianHorizontalProductVertex_iff (x : fourfoldAbelianBase.toScheme) :
    x ∈ (vertexIdeal abelianHorizontalProductMatrix).support ↔
      ∃ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3),
        ∀ j, abelianProductFactor (e j) x ∈
          (sectionZeroIdeal _ (ellipticHorizontalMatrix j.1 j.2)).support := by
  apply mem_support_abelianProductVertex_iff
  intro u v huv
  apply ellipticHorizontalSection_disjoint
  intro h
  apply huv
  exact finProdFinEquiv.injective (Fin.ext (Nat.cast_injective h))

end DKInequality.ProjectiveFourfold
