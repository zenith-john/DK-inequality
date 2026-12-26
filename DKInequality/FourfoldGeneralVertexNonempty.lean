module

public import DKInequality.FourfoldRankOneTransverse
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! Common zeros of sections of the polarization on the abelian sixfold. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

variable {A : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- When a section trivializes the polarization on a proper scheme, the affine
nonvanishing cover becomes a cover by affine basic opens. -/
theorem finite_of_nowhere_vanishing (a : A ⟶ Spec (.of ℂ)) [IsProper a]
    (hL : HasAffineNonvanishingCover L) (s : Γ(L.obj, ⊤))
    (hs : L.obj.nonvanishingLocus s = ⊤) : IsFinite a := by
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace a
  have : A.IsQuasiAffine := by
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨v, hx, hv⟩ := hL x
    obtain ⟨r, rfl⟩ := surjective_smul_of_le_nonvanishingLocus hs.ge v
    rw [nonvanishingLocus_smul, hs, inf_top_eq] at hv hx
    exact ⟨r, hv, hx⟩
  have : UniversallyClosed (A.toSpecΓ ≫ Spec.map a.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : UniversallyClosed A.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map a.appTop)
  have : IsAffine A := ⟨(isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩⟩
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty finite common zero scheme on a smooth n-fold needs at least
n equations. This uses only its support, allowing arbitrary multiplicities. -/
theorem card_ge_dimension_of_finite_zeros {n : ℕ} (a : A ⟶ Spec (.of ℂ))
    [SmoothOfRelativeDimension n a] (hL : HasAffineNonvanishingCover L)
    {ι : Type} [Fintype ι] (s : ι → LineSection L)
    (h : let I := ⨆ i, sectionZeroIdeal L (s i)
         Nonempty I.subscheme ∧ IsFinite (I.subschemeι ≫ a)) :
    n ≤ Fintype.card ι := by
  classical
  let I := ⨆ i, sectionZeroIdeal L (s i)
  obtain ⟨⟨z⟩, hfin⟩ := h
  have : DiscreteTopology I.subscheme := finite_vertex_discrete I (I.subschemeι ≫ a)
  have hclosed (x : A) (hx : x ∈ I.support) : IsClosed ({x} : Set A) := by
    change x ∈ (I.support : Set A) at hx
    rw [← I.range_subschemeι] at hx
    obtain ⟨w, rfl⟩ := hx
    simpa only [Set.image_singleton] using
      I.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_discrete ({w} : Set I.subscheme))
  let x := I.subschemeι z
  have hx : x ∈ I.support := by
    change x ∈ (I.support : Set A)
    rw [← I.range_subschemeι]
    exact Set.mem_range_self z
  obtain ⟨t, hxt, ht⟩ := hL x
  let V : A.affineOpens := ⟨L.obj.nonvanishingLocus t, ht⟩
  let v := L.obj.presheaf.map V.val.leTop.op t
  have hv : L.obj.nonvanishingLocus v = V.val := by
    unfold v
    rw [nonvanishingLocus_map]
    exact inf_idem _
  have hw (W : A.Opens) (i : W ⟶ V.val) :
      Function.Bijective fun c : Γ(A, W) ↦ c • L.obj.presheaf.map i.op v := by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff v (𝟙 V.val)).mp hv.ge W i
  let frame := normalizedDualFrameOfGenerator L V v hw
  let r := fun i ↦ sectionCoefficient L (s i) V frame
  have hspan : I.ideal V = Ideal.span (Set.range r) := sectionFamily_ideal_eq_span L s V frame
  let P := (V.property.primeIdealOf ⟨x,hxt⟩).asIdeal
  have : P.IsPrime := (V.property.primeIdealOf ⟨x,hxt⟩).isPrime
  have hmin : P ∈ (I.ideal V).minimalPrimes := by
    have hx' : V.property.primeIdealOf ⟨x,hxt⟩ ∈ V.property.fromSpec ⁻¹' (I.support : Set A) := by
      change V.property.fromSpec (V.property.primeIdealOf ⟨x,hxt⟩) ∈ I.support
      rw [V.property.fromSpec_primeIdealOf]
      exact hx
    rw [I.fromSpec_preimage_support V.property] at hx'
    refine ⟨⟨inferInstance, hx'⟩, ?_⟩
    intro Q hQ hle
    let y : PrimeSpectrum Γ(A, V) := ⟨Q, hQ.1⟩
    have hy : y ∈ V.property.fromSpec ⁻¹' (I.support : Set A) := by
      rw [I.fromSpec_preimage_support V.property]
      exact hQ.2
    have hc := (hclosed _ hy).preimage V.property.fromSpec.continuous
    rw [← Set.image_singleton, Set.preimage_image_eq _ V.property.fromSpec.isOpenEmbedding.injective] at hc
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hc
    exact (hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).ge
  have : Smooth a := SmoothOfRelativeDimension.smooth n a
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherianRing Γ(A, V) := IsLocallyNoetherian.component_noetherian V
  let S := A.presheaf.stalk x
  let : Algebra Γ(A, V) S := (A.presheaf.germ V.val x hxt).hom.toAlgebra
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk ⟨x,hxt⟩
  have hd : ringKrullDim S = n :=
    ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq a n).mp inferInstance).2 x (hclosed x hx)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S] at hd
  let F := Finset.univ.image r
  rw [hspan, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at hmin
  have hle : P.height ≤ F.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hb : F.card ≤ Fintype.card ι := Finset.card_image_le.trans_eq (Finset.card_univ)
  have hdim : (P.height : WithBot ℕ∞) ≤ (F.card : WithBot ℕ∞) := by exact_mod_cast hle
  rw [hd] at hdim
  exact (show n ≤ F.card by exact_mod_cast hdim).trans hb

set_option backward.isDefEq.respectTransparency false in
/-- Up to n sections of a line bundle with affine nonvanishing cover on
a nonempty smooth proper n-fold have a common zero. -/
theorem exists_common_zero_of_card_le [Nonempty A] {n : ℕ}
    (a : A ⟶ Spec (.of ℂ)) [IsProper a] [SmoothOfRelativeDimension n a]
    (hL : HasAffineNonvanishingCover L) {ι : Type} (s : ι → LineSection L)
    (F : Finset ι) (hF : F.card ≤ n) :
    ∃ x : A, ∀ i ∈ F, x ∈ (sectionZeroIdeal L (s i)).support := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary A, by simp⟩
  | @insert i F hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hF
    obtain ⟨x, hx⟩ := ih (by omega)
    let I := ⨆ j : F, sectionZeroIdeal L (s j.val)
    have mem (y : A) : y ∈ I.support ↔ ∀ j ∈ F, y ∈ (sectionZeroIdeal L (s j)).support := by
      simp [I, Scheme.IdealSheafData.support_iSup]
    have hx' : x ∈ (I.support : Set A) := (mem x).mpr hx
    rw [← I.range_subschemeι] at hx'
    obtain ⟨z, _⟩ := hx'
    by_contra h
    let t := (s i).app ⊤ (1 : Γ(A, ⊤))
    have ht : I.subschemeι ⁻¹ᵁ L.obj.nonvanishingLocus t = ⊤ := by
      apply top_unique
      intro w _
      change I.subschemeι w ∈ lineSectionOpen (s i)
      rw [lineSectionOpen_eq_support_compl]
      intro hw
      have hw' : I.subschemeι w ∈ (I.support : Set A) := by
        rw [← I.range_subschemeι]
        exact Set.mem_range_self w
      apply h
      refine ⟨I.subschemeι w, fun j hj ↦ ?_⟩
      obtain rfl | hj := Finset.mem_insert.mp hj
      · exact hw
      · exact (mem _).mp hw' _ hj
    have hfin := finite_of_nowhere_vanishing (I.subschemeι ≫ a) (hL.pullback I.subschemeι)
      (pullbackGlobal I.subschemeι t) ((nonvanishingLocus_pullbackGlobal I.subschemeι L t).trans ht)
    have hn := card_ge_dimension_of_finite_zeros (n := n) a hL (fun j : F ↦ s j.val) ⟨⟨z⟩, hfin⟩
    rw [Fintype.card_coe] at hn
    omega

/-- Every matrix in the original hyperplane polarization on the abelian
sixfold has a vertex. -/
theorem abelian_matrix_vertex_nonempty (f : SectionMatrix fourfoldHyperplane) :
    Nonempty (vertexIdeal f).subscheme := by
  let A := fourfoldAbelianBase.toScheme
  let a := fourfoldAbelianBase.toOver.hom
  have : Nonempty A := ⟨fourfoldAbelianBase.zeroPoint⟩
  have : A.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨x, hx⟩ := exists_common_zero_of_card_le (n := 6) a
    fourfoldHyperplane_hasAffineNonvanishingCover (fun p : MatrixEntry ↦ f p.1 p.2) Finset.univ
    (by decide)
  have hy : x ∈ ((vertexIdeal f).support : Set A) := by
    rw [vertexIdeal, iSup_prod', Scheme.IdealSheafData.support_iSup]
    exact TopologicalSpace.Closeds.mem_iInf.mpr fun j ↦ hx j (Finset.mem_univ _)
  rw [← (vertexIdeal f).range_subschemeι] at hy
  exact ⟨hy.choose⟩

/-- The simultaneous choice of coefficients has a nonempty finite reduced
vertex scheme, so its étale vertex charts are nonvacuous. -/
theorem exists_abelian_matrix_with_vertices :
    ∃ f : SectionMatrix fourfoldHyperplane, TransverseVertices f ∧
      Nonempty (vertexIdeal f).subscheme ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ fourfoldAbelianBase.toOver.hom) ∧
      IsReduced (vertexIdeal f).subscheme := by
  obtain ⟨f, h, hfin, hred⟩ := exists_abelian_matrix_transverse_vertices
  exact ⟨f, h, abelian_matrix_vertex_nonempty f, hfin, hred⟩

/-- A single matrix satisfies the two transversality conditions and has
nonempty vertices, with the local étale blowup comparison at every vertex. -/
theorem exists_abelian_matrix_both_strata_nonempty :
    let a := fourfoldAbelianBase.toOver.hom
    ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f ∧
      TransverseVertices f ∧ Nonempty (vertexIdeal f).subscheme ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme ∧
      SmoothOfRelativeDimension 4 ((rankOneLocus f).ι ≫ (determinantalIdeal f).subschemeι ≫ a) ∧
      ∀ z : (vertexIdeal f).subscheme, ∃ V : fourfoldAbelianBase.toScheme.affineOpens,
        (vertexIdeal f).subschemeι z ∈ V.val ∧
        ∃ g : (firstImageBlowupOpen ℂ a f V).toScheme ⟶ LocalFourfold.imageChartBlowupS ℂ,
          Etale g := by
  intro a
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨f, hd, hv, hfin, hr, hs⟩ := exists_abelian_matrix_transverse_both_strata
  exact ⟨f, hd, hv, abelian_matrix_vertex_nonempty f, hfin, hr, hs, hv.exists_etale_firstImageBlowup a⟩

end DKInequality.ProjectiveFourfold