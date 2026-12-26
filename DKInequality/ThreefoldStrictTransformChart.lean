module

public import DKInequality.ThreefoldBlowupDifferentials
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import DKInequality.ThreefoldStrictTransform
public import TauCeti.RingTheory.Ideal.AffineBlowup
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts

/-! The kernel of restriction to the strict transform on a two-generator chart. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.Localization TauCeti.AlgebraicGeometry
open RingTheory.Sequence
open scoped Pointwise

namespace DKInequality

universe u

/-- On the b-chart of the blowup of (a,b), the map to R/(a) has kernel (a/b),
provided b is regular modulo a. -/
theorem affineBlowup_exists_strictTransformQuotient {R : Type u} [CommRing R]
    (I : Ideal R) {a b : R} (hI : I = Ideal.span {a, b}) (ha : a ∈ I)
    (hreg : IsLeftRegular (algebraMap R (R ⧸ (Ideal.span {a} : Ideal R)) b)) :
    let S := Localization.Away b
    let B := I.affineBlowup b S
    let v : B := ⟨divBy a b, I.divBy_mem_affineBlowup ha⟩
    ∃ f : B →ₐ[R] R ⧸ (Ideal.span {a} : Ideal R),
      Function.Surjective f ∧ RingHom.ker f.toRingHom = Ideal.span {v} := by
  let S := Localization.Away b
  let B := I.affineBlowup b S
  let Q := R ⧸ (Ideal.span {a} : Ideal R)
  let v : B := ⟨divBy a b, I.divBy_mem_affineBlowup ha⟩
  have haz : algebraMap R Q a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hmap : I.map (algebraMap R Q) ≤ Ideal.span {algebraMap R Q b} := by
    rw [hI, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, haz, Ideal.span_pair_comm,
      Ideal.span_pair_zero]
  let f : B →ₐ[R] Q := I.affineBlowupLift b S hmap hreg
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap R B r, f.commutes r⟩
  have hv : f v = 0 := by
    apply hreg
    change algebraMap R Q b * f v = algebraMap R Q b * 0
    rw [I.algebraMap_mul_algHom_divBy f ha, haz, mul_zero]
  have hrel : algebraMap R B b * v = algebraMap R B a :=
    I.algebraMap_mul_algHom_divBy (AlgHom.id R B) ha
  have hgen : Algebra.adjoin R {v} = ⊤ := by
    apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top]
    have hB : B = Algebra.adjoin R ({divBy a b, divBy b b} : Set S) := by
      dsimp only [B]
      rw [I.affineBlowup_eq_adjoin_of_span_eq (s := {a, b}) hI.symm,
        Set.image_insert_eq, Set.image_singleton]
    rw [show B.val.range = B by ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property,
      fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩]
    change Algebra.adjoin R ({divBy a b} : Set S) = B
    rw [hB]
    rw [divBy_self]
    apply le_antisymm (Algebra.adjoin_mono (by simp))
    apply Algebra.adjoin_le
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff.mp hz]
      exact one_mem _
  let K : Ideal B := Ideal.span {v}
  let π := Ideal.Quotient.mkₐ R K
  let g : Q →ₐ[R] B ⧸ K :=
    Ideal.Quotient.liftₐ _ (Algebra.ofId R (B ⧸ K)) <| by
      intro r hr
      have hker : Ideal.span {a} ≤ RingHom.ker (algebraMap R (B ⧸ K)) := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, IsScalarTower.algebraMap_apply R B]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [← hrel]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      exact hker hr
  have hgf : g.comp f = π := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    intro z hz
    obtain rfl : z = v := Set.mem_singleton_iff.mp hz
    rw [AlgHom.comp_apply, hv, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))).symm
  refine ⟨f, hf, le_antisymm ?_ ?_⟩
  · intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π z = 0
    rw [← hgf, AlgHom.comp_apply]
    change f z = 0 at hz
    rw [hz, map_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hv

/-- For an affine open V, the inverse image under a closed immersion is the
spectrum of the quotient by its kernel on V. -/
theorem exists_affineQuotientOpen {U P : Scheme.{u}} (i : P ⟶ U) [IsClosedImmersion i]
    (V : U.affineOpens) (a : Γ(U, V)) (ha : i.ker.ideal V = Ideal.span {a}) :
    ∃ j : Spec (.of (Γ(U, V) ⧸ (Ideal.span {a} : Ideal Γ(U, V)))) ⟶ P,
      IsOpenImmersion j ∧ Set.range j = i ⁻¹' (V.val : Set U) ∧
      j ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))) ≫
        V.property.fromSpec := by
  let W := i ⁻¹ᵁ V.val
  have hW : IsAffineOpen W := V.property.preimage i
  let f := (i.app V.val).hom
  have hf : Function.Surjective f := i.app_surjective V.val V.property
  have hfker : RingHom.ker f = Ideal.span {a} := (Scheme.Hom.ker_apply i V).symm.trans ha
  let e := (Ideal.quotEquivOfEq hfker.symm).trans (f.quotientKerEquivOfSurjective hf)
  let e' := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have he' : IsIso e' := by
    change IsIso (Spec.map e.symm.toCommRingCatIso.hom)
    infer_instance
  have hi : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  refine ⟨e' ≫ hW.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    have he : Function.Surjective e' := e'.homeomorph.surjective
    rw [he.range_eq, Set.image_univ]
    exact congrArg (fun Z : P.Opens ↦ (Z : Set P)) hW.opensRange_fromSpec
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec i V.property hW le_rfl]
    rw [← Spec.map_comp_assoc]
    congr 2
    ext z
    rw [CommRingCat.comp_apply, ← i.app_eq_appLE (U := V.val)]
    change e.symm (f z) = Ideal.Quotient.mk _ z
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    symm
    change f.quotientKerEquivOfSurjective hf (Ideal.quotEquivOfEq hfker.symm (Ideal.Quotient.mk _ z)) = f z
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- At each point of the actual center, the affine blowup chart over the
second local generator has a quotient onto the exceptional product whose
kernel is generated by the ratio of the two equations. -/
theorem threefoldCenterIdeal_exists_affine_transformQuotient (y : threefoldExceptional o) :
    ∃ (V : (threefoldIntermediate o).affineOpens)
      (a b : Γ(threefoldIntermediate o, V)),
      threefoldCenterι o σ₁ σ₂ hσ y ∈ V.val ∧
      let R := Γ(threefoldIntermediate o, V)
      let J := (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V
      let B := J.affineBlowup b (Localization.Away b)
      J = Ideal.span {a, b} ∧ (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a} ∧
        ∃ (v : B) (f : B →ₐ[R] R ⧸ (Ideal.span {a} : Ideal R)),
          (v : Localization.Away b) = divBy a b ∧
          Function.Surjective f ∧ RingHom.ker f.toRingHom = Ideal.span {v} := by
  obtain ⟨V, hy, a, b, hD, hJ, hreg⟩ :=
    threefoldCenterIdeal_affine_regularPair o σ₁ σ₂ hσ y
  let R := Γ(threefoldIntermediate o, V)
  let J := (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V
  have ha : a ∈ J := by dsimp only [J]; rw [hJ]; exact Ideal.subset_span (by simp)
  have hreg' : IsLeftRegular (algebraMap R (R ⧸ (Ideal.span {a} : Ideal R)) b) := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hreg
    let e : (R ⧸ a • (⊤ : Submodule R R)) ≃ₗ[R] R ⧸ Ideal.span {a} :=
      Submodule.quotEquivOfEq _ _ (by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
    have h := (e.isSMulRegular_congr b).mp hreg.2
    exact h
  obtain ⟨f, hf, hk⟩ := affineBlowup_exists_strictTransformQuotient J hJ ha hreg'
  exact ⟨V, a, b, hy, hJ, hD, _, f, rfl, hf, hk⟩

private theorem affineBlowupChart_toBase {U : Scheme.{u}} (J : U.IdealSheafData)
    {V : U.affineOpens} (hV : IsAffineOpen V.val)
    {b : Γ(U, V)} (hb : b ∈ J.ideal V) :
    (affineBlowupι (Localization.Away b) hb ≫ J.blowupChart hV) ≫ J.blowupToBase =
      Spec.algebraMap Γ(U, V) ((J.ideal V).affineBlowup b (Localization.Away b)) ≫ hV.fromSpec := by
  rw [Category.assoc, J.blowupChart_blowupToBase hV, toSpecCoeff_reesAlgebra,
    ← Category.assoc, affineBlowupι_toSpecZero]
/-- On the b-chart, the open restriction of the scheme-theoretic strict
transform is precisely the spectrum of the local quotient by a. -/
private theorem threefoldStrictTransform_bChart_comparison
    (V : (threefoldIntermediate o).affineOpens)
    (a b : Γ(threefoldIntermediate o, V))
    (hD : (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a})
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (f : ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).affineBlowup b (Localization.Away b)
      →ₐ[Γ(threefoldIntermediate o, V)] Γ(threefoldIntermediate o, V) ⧸ Ideal.span {a}) :
    let c := affineBlowupι (Localization.Away b) hb ≫
      (threefoldCenterIdeal o σ₁ σ₂ hσ).blowupChart V.property
    let f' := Spec.map (CommRingCat.ofHom f.toRingHom)
    (threefoldStrictTransformι o σ₁ σ₂ hσ).ker.comap c = f'.ker ∧
      ∃ j : Spec (.of (Γ(threefoldIntermediate o, V) ⧸ (Ideal.span {a} : Ideal Γ(threefoldIntermediate o, V)))) ⟶
          threefoldProduct (threefoldExceptionalToField o),
        Set.range j = (threefoldExceptionalProductι o) ⁻¹' (V.val : Set (threefoldIntermediate o)) ∧
        j ≫ threefoldStrictTransformι o σ₁ σ₂ hσ = f' ≫ c := by
  have hV : IsAffineOpen V.val := V.property
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let i := threefoldExceptionalProductι o
  let I := J.ideal V
  let q := J.blowupToBase
  let P := threefoldStrictTransformι o σ₁ σ₂ hσ
  let c₀ := affineBlowupι (Localization.Away b) hb
  let c := c₀ ≫ J.blowupChart hV
  let f' := Spec.map (CommRingCat.ofHom f.toRingHom)
  obtain ⟨j, hj, hjrange, hjcomp⟩ := exists_affineQuotientOpen i V a hD
  have : IsOpenImmersion c₀ := inferInstanceAs (IsOpenImmersion (affineBlowupι (Localization.Away b) hb))
  have hc : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (c₀ ≫ J.blowupChart hV))
  have hcq : c ≫ q =
      Spec.algebraMap Γ(threefoldIntermediate o, V) (I.affineBlowup b (Localization.Away b)) ≫
        hV.fromSpec := by
    exact affineBlowupChart_toBase J hV hb
  have hP : P ≫ q = i := threefoldStrictTransformι_comp o σ₁ σ₂ hσ
  have hcomp : j ≫ P ≫ q = (f' ≫ c) ≫ q := by
    rw [hP, hjcomp, Category.assoc, hcq]
    dsimp only [f', Spec.algebraMap]
    rw [← Spec.map_comp_assoc]
    congr 2
    ext z
    exact (f.commutes z).symm
  have hgood : (J.comap ((j ≫ P) ≫ q)).IsEffectiveCartier := by
    rw [Category.assoc, hP, J.comap_comp, threefoldCenterIdeal_comap_exceptionalProduct]
    exact (threefoldCenterSection_isRelativeEffectiveCartier o σ₁ σ₂ hσ).isEffectiveCartier.comap j
  have hcomm : j ≫ P = f' ≫ c := J.blowup_hom_ext (by simpa only [Category.assoc] using hcomp) hgood
  have hrange : P ⁻¹ᵁ c.opensRange = j.opensRange := by
    ext z
    change P z ∈ Set.range c ↔ z ∈ Set.range j
    constructor
    · rintro ⟨x, hx⟩
      rw [hjrange]
      have hxc : i z = hV.fromSpec (Spec.algebraMap Γ(threefoldIntermediate o, V)
          (I.affineBlowup b (Localization.Away b)) x) := by
        calc
          i z = q (P z) := (congrArg (fun u : threefoldProduct (threefoldExceptionalToField o) ⟶ threefoldIntermediate o ↦ u z) hP).symm
          _ = q (c x) := by rw [hx]
          _ = _ := congrArg (fun u : Spec (.of (I.affineBlowup b (Localization.Away b))) ⟶ threefoldIntermediate o ↦ u x) hcq
      change i z ∈ V.val
      rw [hxc]
      have hmem : hV.fromSpec (Spec.algebraMap Γ(threefoldIntermediate o, V)
          (I.affineBlowup b (Localization.Away b)) x) ∈ hV.fromSpec.opensRange := ⟨_, rfl⟩
      rwa [hV.opensRange_fromSpec] at hmem
    · rintro ⟨x, rfl⟩
      refine ⟨f' x, ?_⟩
      exact (congrArg (fun u : Spec (.of (Γ(threefoldIntermediate o, V) ⧸ (Ideal.span {a} : Ideal Γ(threefoldIntermediate o, V)))) ⟶ J.blowup ↦ u x) hcomm).symm
  exact ⟨(Scheme.IdealSheafData.ker_eq_comap_of_isPullback P
    (IsOpenImmersion.isPullback f' j c P hcomm hrange)).symm, j, hjrange, hcomm⟩

/-- On the b-chart, the open restriction of the scheme-theoretic strict
transform is precisely the spectrum of the local quotient by a. -/
theorem threefoldStrictTransform_ker_comap_bChart
    (V : (threefoldIntermediate o).affineOpens)
    (a b : Γ(threefoldIntermediate o, V))
    (hD : (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a})
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (f : ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).affineBlowup b (Localization.Away b)
      →ₐ[Γ(threefoldIntermediate o, V)] Γ(threefoldIntermediate o, V) ⧸ Ideal.span {a}) :
    let c := affineBlowupι (Localization.Away b) hb ≫
      (threefoldCenterIdeal o σ₁ σ₂ hσ).blowupChart V.property
    (threefoldStrictTransformι o σ₁ σ₂ hσ).ker.comap c =
      (Spec.map (CommRingCat.ofHom f.toRingHom)).ker :=
  (threefoldStrictTransform_bChart_comparison o σ₁ σ₂ hσ V a b hD hb f).1

/-- The actual total-transform ideal is the product of the exceptional and
strict-transform ideals on each second-generator chart. -/
theorem threefoldStrictTransform_totalTransform_bChart
    (V : (threefoldIntermediate o).affineOpens)
    (a b : Γ(threefoldIntermediate o, V))
    (hD : (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a})
    (ha : a ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (f : ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).affineBlowup b (Localization.Away b)
      →ₐ[Γ(threefoldIntermediate o, V)] Γ(threefoldIntermediate o, V) ⧸ Ideal.span {a})
    (hf : RingHom.ker f.toRingHom = Ideal.span {⟨divBy a b,
      ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).divBy_mem_affineBlowup ha⟩}) :
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let c := affineBlowupι (Localization.Away b) hb ≫ J.blowupChart V.property
    ((threefoldExceptionalProductι o).ker.comap J.blowupToBase).comap c =
      (J.comap J.blowupToBase).comap c * (threefoldStrictTransformι o σ₁ σ₂ hσ).ker.comap c := by
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let D := (threefoldExceptionalProductι o).ker
  let P := (threefoldStrictTransformι o σ₁ σ₂ hσ).ker
  have hV : IsAffineOpen V.val := V.property
  let c := affineBlowupι (Localization.Away b) hb ≫ J.blowupChart hV
  change (D.comap J.blowupToBase).comap c = (J.comap J.blowupToBase).comap c * P.comap c
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    affineBlowupChart_toBase J hV hb]
  rw [threefoldStrictTransform_ker_comap_bChart o σ₁ σ₂ hσ V a b hD hb f,
    Scheme.Hom.ker_Spec_map]
  dsimp only [Spec.algebraMap]
  rw [D.comap_SpecMap_fromSpec_eq_ofIdealTop hV, J.comap_SpecMap_fromSpec_eq_ofIdealTop hV,
    ← Scheme.IdealSheafData.ofIdealTop_mul]
  simp only [CommRingCat.hom_ofHom]
  rw [← Ideal.map_mul, hD, hf, affineBlowup_map_span_factor _ ha hb]

/-- The strict transform misses the first-generator chart because its image
on the second-generator chart lies on a/b=0. -/
theorem threefoldStrictTransform_ker_comap_aChart
    (V : (threefoldIntermediate o).affineOpens)
    (a b : Γ(threefoldIntermediate o, V))
    (hD : (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a})
    (ha : a ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (f : ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).affineBlowup b (Localization.Away b)
      →ₐ[Γ(threefoldIntermediate o, V)] Γ(threefoldIntermediate o, V) ⧸ Ideal.span {a})
    (hf : RingHom.ker f.toRingHom = Ideal.span {⟨divBy a b,
      ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).divBy_mem_affineBlowup ha⟩}) :
    let c := affineBlowupι (Localization.Away a) ha ≫
      (threefoldCenterIdeal o σ₁ σ₂ hσ).blowupChart V.property
    (threefoldStrictTransformι o σ₁ σ₂ hσ).ker.comap c = ⊤ := by
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let P := threefoldStrictTransformι o σ₁ σ₂ hσ
  let A := (J.ideal V).affineBlowup a (Localization.Away a)
  let B := (J.ideal V).affineBlowup b (Localization.Away b)
  let v : B := ⟨divBy a b, (J.ideal V).divBy_mem_affineBlowup ha⟩
  have hV : IsAffineOpen V.val := V.property
  let Aι := affineBlowupι (Localization.Away a) ha
  let Bι := affineBlowupι (Localization.Away b) hb
  let C := J.blowupChart hV
  let f' := Spec.map (CommRingCat.ofHom f.toRingHom)
  obtain ⟨_, j, hj, hjcomp⟩ := threefoldStrictTransform_bChart_comparison o σ₁ σ₂ hσ V a b hD hb f
  change P.ker.comap (Aι ≫ C) = ⊤
  apply (Scheme.IdealSheafData.comap_eq_top_iff _ _).mpr
  apply le_antisymm le_top
  intro x _
  change (Aι ≫ C) x ∉ (P.ker.support : Set J.blowup)
  have hP : (P.ker.support : Set J.blowup) = Set.range P :=
    P.support_ker.trans P.isClosedEmbedding.isClosed_range.closure_eq
  rw [hP]
  rintro ⟨y, hy⟩
  have hbase := affineBlowupChart_toBase J hV ha
  have hyV : y ∈ Set.range j := by
    rw [hj]
    change (threefoldExceptionalProductι o) y ∈ V.val
    have hm : (threefoldExceptionalProductι o) y =
        hV.fromSpec (Spec.algebraMap Γ(threefoldIntermediate o, V) A x) := calc
      _ = J.blowupToBase (P y) :=
        (congrArg (fun u : threefoldProduct (threefoldExceptionalToField o) ⟶ threefoldIntermediate o ↦
          u y) (threefoldStrictTransformι_comp o σ₁ σ₂ hσ)).symm
      _ = _ := by
        rw [hy]
        exact congrArg (fun u : Spec (.of A) ⟶ threefoldIntermediate o ↦ u x) hbase
    rw [hm]
    have hmem : hV.fromSpec (Spec.algebraMap Γ(threefoldIntermediate o, V) A x) ∈
        hV.fromSpec.opensRange := ⟨_, rfl⟩
    rwa [hV.opensRange_fromSpec] at hmem
  obtain ⟨z, rfl⟩ := hyV
  have hjz : P (j z) = C (Bι (f' z)) :=
    congrArg (fun u : Spec (.of (Γ(threefoldIntermediate o, V) ⧸ (Ideal.span {a} :
      Ideal Γ(threefoldIntermediate o, V)))) ⟶ J.blowup ↦ u z) hjcomp
  have hCB : C (Bι (f' z)) = C (Aι x) := hjz.symm.trans hy
  have hB : Bι (f' z) = Aι x := C.isOpenEmbedding.injective hCB
  have hmem : Bι (f' z) ∈ Aι.opensRange := ⟨x, hB.symm⟩
  change f' z ∈ Bι ⁻¹ᵁ Aι.opensRange at hmem
  rw [show Aι.opensRange = _ from opensRange_affineBlowupι (Localization.Away a) ha,
    show Bι ⁻¹ᵁ _ = _ from affineBlowupι_preimage_basicOpen (Localization.Away b) hb ha] at hmem
  change v ∉ (f' z : PrimeSpectrum B).asIdeal at hmem
  apply hmem
  change f v ∈ (z : PrimeSpectrum _).asIdeal
  have hv : f v = 0 := by
    apply RingHom.mem_ker.mp
    change v ∈ RingHom.ker f.toRingHom
    rw [hf]
    exact Ideal.subset_span rfl
  simp [hv]

/-- On the first-generator chart the whole total transform is exceptional. -/
theorem threefoldStrictTransform_totalTransform_aChart
    (V : (threefoldIntermediate o).affineOpens)
    (a b : Γ(threefoldIntermediate o, V))
    (hD : (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a})
    (ha : a ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (f : ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).affineBlowup b (Localization.Away b)
      →ₐ[Γ(threefoldIntermediate o, V)] Γ(threefoldIntermediate o, V) ⧸ Ideal.span {a})
    (hf : RingHom.ker f.toRingHom = Ideal.span {⟨divBy a b,
      ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).divBy_mem_affineBlowup ha⟩}) :
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let c := affineBlowupι (Localization.Away a) ha ≫ J.blowupChart V.property
    ((threefoldExceptionalProductι o).ker.comap J.blowupToBase).comap c =
      (J.comap J.blowupToBase).comap c * (threefoldStrictTransformι o σ₁ σ₂ hσ).ker.comap c := by
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let D := (threefoldExceptionalProductι o).ker
  let P := (threefoldStrictTransformι o σ₁ σ₂ hσ).ker
  have hV : IsAffineOpen V.val := V.property
  let c := affineBlowupι (Localization.Away a) ha ≫ J.blowupChart hV
  change (D.comap J.blowupToBase).comap c = (J.comap J.blowupToBase).comap c * P.comap c
  rw [threefoldStrictTransform_ker_comap_aChart o σ₁ σ₂ hσ V a b hD ha hb f hf,
    Scheme.IdealSheafData.mul_top, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, affineBlowupChart_toBase J hV ha]
  dsimp only [Spec.algebraMap]
  rw [D.comap_SpecMap_fromSpec_eq_ofIdealTop hV, J.comap_SpecMap_fromSpec_eq_ofIdealTop hV]
  simp only [CommRingCat.hom_ofHom]
  rw [Ideal.map_algebraMap_affineBlowup (S := Localization.Away a) ha, hD,
    Ideal.map_span, Set.image_singleton]

private theorem ideal_eq_on_affineOpen_of_comap_eq {X T : Scheme.{u}}
    [IsAffine T] (c : T ⟶ X) [IsOpenImmersion c]
    (I J : X.IdealSheafData) (h : I.comap c = J.comap c) :
    I.ideal ⟨c.opensRange, isAffineOpen_opensRange c⟩ =
      J.ideal ⟨c.opensRange, isAffineOpen_opensRange c⟩ := by
  let V : T.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have he := congrArg (fun K : T.IdealSheafData ↦ K.ideal V) h
  rw [I.ideal_comap_of_isOpenImmersion c V, J.ideal_comap_of_isOpenImmersion c V] at he
  have hinj := Ideal.comap_injective_of_surjective (f := (c.appIso V).inv.hom)
    ((c.appIso V).symm.commRingCatIsoToRingEquiv.surjective)
  have he' := hinj he
  have htop : c ''ᵁ V.val = c.opensRange := c.image_top_eq_opensRange
  have hh : (⟨c ''ᵁ V.val, V.property.image_of_isOpenImmersion c⟩ : X.affineOpens) =
      ⟨c.opensRange, isAffineOpen_opensRange c⟩ := Subtype.ext htop
  exact Eq.mp (congrArg (fun W : X.affineOpens ↦ I.ideal W = J.ideal W) hh) he'

private theorem ideal_eq_of_affineOpen_comap_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ (R : CommRingCat.{u}) (c : Spec R ⟶ X),
      IsOpenImmersion c ∧ x ∈ Set.range c ∧ I.comap c = J.comap c) :
    I = J := by
  choose R c hc hr he using h
  let V (x : X) : X.affineOpens :=
    ⟨(c x).opensRange (H := hc x), isAffineOpen_opensRange (c x) (H := hc x)⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ ?_
  · ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hr x⟩⟩
  · intro x
    have := hc x
    exact ideal_eq_on_affineOpen_of_comap_eq (c x) I J (he x)

private theorem threefoldTransform_local_quotient
    (x : threefoldIntermediate o) :
    ∃ (V : (threefoldIntermediate o).affineOpens)
      (a b : Γ(threefoldIntermediate o, V)),
      x ∈ V.val ∧
      let R := Γ(threefoldIntermediate o, V)
      let J := (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V
      let B := J.affineBlowup b (Localization.Away b)
      J = Ideal.span {a, b} ∧ (threefoldExceptionalProductι o).ker.ideal V = Ideal.span {a} ∧
        ∃ (ha : a ∈ J) (f : B →ₐ[R] R ⧸ (Ideal.span {a} : Ideal R)),
          RingHom.ker f.toRingHom = Ideal.span {⟨divBy a b, J.divBy_mem_affineBlowup ha⟩} := by
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let D := (threefoldExceptionalProductι o).ker
  let i := threefoldCenterι o σ₁ σ₂ hσ
  by_cases hx : x ∈ J.support
  · have hs : (J.support : Set (threefoldIntermediate o)) = Set.range i :=
      i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
    change x ∈ (J.support : Set (threefoldIntermediate o)) at hx
    rw [hs] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨V, a, b, hy, hJ, hD, v, f, hv, _, hk⟩ :=
      threefoldCenterIdeal_exists_affine_transformQuotient o σ₁ σ₂ hσ y
    have ha : a ∈ J.ideal V := by dsimp only [J]; rw [hJ]; exact Ideal.subset_span (by simp)
    exact ⟨V, a, b, hy, hJ, hD, ha, f, hk.trans (congrArg (fun w ↦ Ideal.span {w}) (Subtype.ext hv))⟩
  · have hDC := threefoldExceptionalProduct_isEffectiveCartier o
    obtain ⟨V, hV, hxV, a, _, hD⟩ := hDC.exists_eq_span_singleton_le J.support.compl hx
    have hV' : IsAffineOpen V.val := V.property
    let j := hV'.fromSpec
    have hj : IsOpenImmersion j := hV'.isOpenImmersion_fromSpec
    have hjV : j.opensRange = V.val := hV'.opensRange_fromSpec
    have hc : J.comap j = ⊤ := by
      apply (Scheme.IdealSheafData.comap_eq_top_iff _ _).mpr
      apply le_antisymm le_top
      intro z _
      have hz : j z ∈ j.opensRange := ⟨z, rfl⟩
      rw [hjV] at hz
      exact hV hz
    have he := ideal_eq_on_affineOpen_of_comap_eq j J (⊤ : (threefoldIntermediate o).IdealSheafData)
      (hc.trans (Scheme.IdealSheafData.comap_top j).symm)
    have htop : J.ideal V = ⊤ := by
      have hh : (⟨j.opensRange, isAffineOpen_opensRange j⟩ : (threefoldIntermediate o).affineOpens) =
          V := Subtype.ext hjV
      have he' := Eq.mp (congrArg (fun W : (threefoldIntermediate o).affineOpens ↦
        J.ideal W = (⊤ : (threefoldIntermediate o).IdealSheafData).ideal W) hh) he
      simpa using he'
    have hJ : J.ideal V = Ideal.span {a, 1} := by
      rw [htop, Ideal.span_insert, Ideal.span_singleton_one, sup_top_eq]
    have ha : a ∈ J.ideal V := by rw [htop]; trivial
    have hreg : IsLeftRegular (algebraMap Γ(threefoldIntermediate o, V)
        (Γ(threefoldIntermediate o, V) ⧸ (Ideal.span {a} : Ideal Γ(threefoldIntermediate o, V))) 1) := by
      rw [map_one]
      intro r s hs
      simpa only [one_mul] using hs
    obtain ⟨f, _, hf⟩ := affineBlowup_exists_strictTransformQuotient (J.ideal V) hJ ha hreg
    exact ⟨V, a, 1, hxV, hJ, hD, ha, f, hf⟩

/-- The pullback of the exceptional product to the first resolution is the
product of the strict-transform ideal and the new exceptional ideal. -/
theorem threefoldStrictTransform_totalTransform :
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    (threefoldExceptionalProductι o).ker.comap J.blowupToBase =
      (J.comap J.blowupToBase) * (threefoldStrictTransformι o σ₁ σ₂ hσ).ker := by
  let J := threefoldCenterIdeal o σ₁ σ₂ hσ
  let D := (threefoldExceptionalProductι o).ker
  let P := (threefoldStrictTransformι o σ₁ σ₂ hσ).ker
  let q := J.blowupToBase
  change D.comap q = J.comap q * P
  apply ideal_eq_of_affineOpen_comap_eq
  intro x
  obtain ⟨V, a, b, hx, hJ, hD, ha, f, hf⟩ :=
    threefoldTransform_local_quotient o σ₁ σ₂ hσ (q x)
  have hV : IsAffineOpen V.val := V.property
  have hb : b ∈ J.ideal V := by dsimp only [J]; rw [hJ]; exact Ideal.subset_span (by simp)
  have hC : IsOpenImmersion (J.blowupChart hV) := inferInstance
  have hx' : x ∈ (J.blowupChart hV).opensRange := by
    rw [J.opensRange_blowupChart hV]
    exact hx
  obtain ⟨x', rfl⟩ := hx'
  let gen : Fin 2 → Γ(threefoldIntermediate o, V) := ![a, b]
  have hgen : Ideal.span (Set.range gen) = J.ideal V := by
    dsimp only [gen]
    rw [Matrix.range_cons_cons_empty, hJ]
  have hcover := iSup_opensRange_affineBlowupι hgen
  have hx'' := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x'))
  obtain ⟨i, hi⟩ := hx''
  fin_cases i
  · let c₀ := affineBlowupι (Localization.Away a) ha
    let c := c₀ ≫ J.blowupChart hV
    have hc₀ : IsOpenImmersion c₀ := inferInstanceAs (IsOpenImmersion (affineBlowupι (Localization.Away a) ha))
    refine ⟨_, c, inferInstanceAs (IsOpenImmersion (c₀ ≫ J.blowupChart hV)), ?_, ?_⟩
    · obtain ⟨z, hz⟩ := (show x' ∈ c₀.opensRange from hi)
      exact ⟨z, by simp only [c, Scheme.Hom.comp_apply, hz]⟩
    · rw [Scheme.IdealSheafData.comap_mul]
      exact threefoldStrictTransform_totalTransform_aChart o σ₁ σ₂ hσ V a b hD ha hb f hf
  · let c₀ := affineBlowupι (Localization.Away b) hb
    let c := c₀ ≫ J.blowupChart hV
    have hc₀ : IsOpenImmersion c₀ := inferInstanceAs (IsOpenImmersion (affineBlowupι (Localization.Away b) hb))
    refine ⟨_, c, inferInstanceAs (IsOpenImmersion (c₀ ≫ J.blowupChart hV)), ?_, ?_⟩
    · obtain ⟨z, hz⟩ := (show x' ∈ c₀.opensRange from hi)
      exact ⟨z, by simp only [c, Scheme.Hom.comp_apply, hz]⟩
    · rw [Scheme.IdealSheafData.comap_mul]
      exact threefoldStrictTransform_totalTransform_bChart o σ₁ σ₂ hσ V a b hD ha hb f hf

end DKInequality