module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import DKInequality.FourfoldAbelianIncidence
public import DKInequality.FourfoldPivotCoverage
import Mathlib.Data.Fintype.EquivFin
import DKInequality.SectionTensorCoefficients

/-! Local equations for vertices cut out by products of sections. -/

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

/-- In a square system of product equations, if each factor can vanish for at
most one equation and every equation vanishes, each equation has one distinct
vanishing factor. The product equations generate the ideal of those factors. -/
theorem product_vertex_ideal_eq_span_permutation {R ι : Type*} [CommRing R] [Fintype ι]
    (f : ι → ι → R)
    (hrow : ∀ i j k, ¬IsUnit (f i j) → ¬IsUnit (f i k) → j = k)
    (hcol : ∀ j, ¬IsUnit (∏ i, f i j)) :
    ∃ e : ι ≃ ι,
      (∀ j, ¬IsUnit (f (e j) j)) ∧
      Ideal.span (Set.range fun j ↦ ∏ i, f i j) =
        Ideal.span (Set.range fun j ↦ f (e j) j) := by
  classical
  have hex (j : ι) : ∃ i, ¬IsUnit (f i j) := by
    by_contra! h
    exact hcol j (IsUnit.prod_univ_iff.mpr h)
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro j k h
    apply hrow (g j) j k (hg j)
    rw [h]
    exact hg k
  let e := Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hspan (j : ι) : Ideal.span {∏ i, f i j} = Ideal.span {f (e j) j} := by
    have hunique (i : ι) (hne : i ≠ e j) : IsUnit (f i j) := by
      by_contra hn
      have he : ¬IsUnit (f (e (e.symm i)) (e.symm i)) := hg (e.symm i)
      rw [e.apply_symm_apply] at he
      have h := hrow i (e.symm i) j he hn
      exact hne (e.symm_apply_eq.mp h)
    have hunit : IsUnit (∏ i ∈ Finset.univ.erase (e j), f i j) :=
      IsUnit.prod_iff.mpr fun i hi ↦ hunique i (Finset.mem_erase.mp hi).1
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i j) (Finset.mem_univ (e j))]
    exact Ideal.span_singleton_mul_right_unit hunit _
  refine ⟨e, hg, ?_⟩
  apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ ⟨j, rfl⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [hspan]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self j))
  · apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [← hspan]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self j))

/-- On an affine chart where each factor's sections have pairwise disjoint
zero loci, the common product zeros are the union of permutation loci. -/
theorem product_vertex_zeroLocus_eq_iUnion {R ι : Type*} [CommRing R] [Fintype ι]
    (f : ι → ι → R)
    (hrow : ∀ i j k, j ≠ k → IsCoprime (f i j) (f i k)) :
    PrimeSpectrum.zeroLocus (Set.range fun j ↦ ∏ i, f i j) =
      ⋃ e : ι ≃ ι, PrimeSpectrum.zeroLocus (Set.range fun j ↦ f (e j) j) := by
  classical
  ext q
  constructor
  · intro hq
    have hq' := Set.range_subset_iff.mp hq
    have hg (j : ι) : ∃ i, f i j ∈ q.asIdeal :=
      q.isPrime.prod_mem_iff.mp (hq' j) |>.imp fun _ h ↦ h.2
    choose g hg using hg
    have hi : Function.Injective g := by
      intro j k hjk
      by_contra hn
      obtain ⟨a, b, hab⟩ := hrow (g j) j k hn
      have hk : f (g j) k ∈ q.asIdeal := hjk.symm ▸ hg k
      exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem
        (hab ▸ q.asIdeal.add_mem (q.asIdeal.mul_mem_left a (hg j))
          (q.asIdeal.mul_mem_left b hk)) isUnit_one)
    exact Set.mem_iUnion.mpr ⟨Equiv.ofBijective g ⟨hi, Finite.surjective_of_injective hi⟩,
      Set.range_subset_iff.mpr hg⟩
  · intro hq
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hq
    exact Set.range_subset_iff.mpr fun j ↦ q.isPrime.prod_mem_iff.mpr
      ⟨e j, Finset.mem_univ _, Set.range_subset_iff.mp he j⟩

@[expose] def prodSectionFst (A B : AbelianVariety ℂ) : (A.prod B).toScheme ⟶ A.toScheme :=
  eqToHom (AbelianVariety.prod_toScheme A B) ≫ pullback.fst A.toOver.hom B.toOver.hom

@[expose] def prodSectionSnd (A B : AbelianVariety ℂ) : (A.prod B).toScheme ⟶ B.toScheme :=
  eqToHom (AbelianVariety.prod_toScheme A B) ≫ pullback.snd A.toOver.hom B.toOver.hom

@[expose] def prodSection (A B : AbelianVariety ℂ)
    {L : InvertibleSheaf A.toScheme} {M : InvertibleSheaf B.toScheme}
    (s : LineSection L) (t : LineSection M) :
    LineSection (((InvertibleSheaf.pullback (prodSectionFst A B)).obj L).tensorProduct
      ((InvertibleSheaf.pullback (prodSectionSnd A B)).obj M)) :=
  tensorLineSection (pullbackLineSection (prodSectionFst A B) s)
    (pullbackLineSection (prodSectionSnd A B) t)

set_option backward.isDefEq.respectTransparency false in
private theorem lineSectionOpen_prodSection (A B : AbelianVariety ℂ)
    {L : InvertibleSheaf A.toScheme} {M : InvertibleSheaf B.toScheme}
    (s : LineSection L) (t : LineSection M) :
    lineSectionOpen (prodSection A B s t) =
      (prodSectionFst A B ⁻¹ᵁ lineSectionOpen s) ⊓
        (prodSectionSnd A B ⁻¹ᵁ lineSectionOpen t) := by
  rw [prodSection, lineSectionOpen_tensor, lineSectionOpen_pullback, lineSectionOpen_pullback]

set_option backward.isDefEq.respectTransparency false in
/-- The six entries formed by taking the external sixth power of six
sections on the elliptic factor. -/
@[expose] def abelianProductSectionMatrix (s : Fin 2 → Fin 3 → LineSection baseEllipticHyperplane) :
    AbelianSectionMatrix := by
  intro i j
  let t := s i j
  let t₂ := prodSection baseEllipticCurve baseEllipticCurve t t
  let t₃ : LineSection threefoldHyperplane :=
    prodSection (baseEllipticCurve.prod baseEllipticCurve) baseEllipticCurve t₂ t
  exact prodSection threefoldAbelianBase threefoldAbelianBase t₃ t₃

set_option backward.isDefEq.respectTransparency false in
/-- Nonvanishing of each product entry requires nonvanishing of the elliptic
section on all six coordinates. -/
theorem abelianProductSectionMatrix_open
    (s : Fin 2 → Fin 3 → LineSection baseEllipticHyperplane) (i : Fin 2) (j : Fin 3) :
    let E := baseEllipticCurve
    let E₂ := E.prod E
    let E₃ := threefoldAbelianBase
    let U := lineSectionOpen (s i j)
    let U₂ := (prodSectionFst E E ⁻¹ᵁ U) ⊓ (prodSectionSnd E E ⁻¹ᵁ U)
    let U₃ : E₃.toScheme.Opens :=
      (prodSectionFst E₂ E ⁻¹ᵁ U₂) ⊓ (prodSectionSnd E₂ E ⁻¹ᵁ U)
    lineSectionOpen (abelianProductSectionMatrix s i j) =
      (prodSectionFst E₃ E₃ ⁻¹ᵁ U₃) ⊓ (prodSectionSnd E₃ E₃ ⁻¹ᵁ U₃) := by
  dsimp only [abelianProductSectionMatrix]
  simp only [lineSectionOpen_prodSection]

/-- The six projections of the fixed abelian sixfold onto the elliptic
curve, indexed by the same set as the matrix entries. -/
@[expose] def abelianProductFactor (p : Fin 2 × Fin 3) :
    fourfoldAbelianBase.toScheme ⟶ baseEllipticCurve.toScheme :=
  let E := baseEllipticCurve
  let E₂ := E.prod E
  let E₃ := threefoldAbelianBase
  let a := if p.1 = 0 then prodSectionFst E₃ E₃ else prodSectionSnd E₃ E₃
  let b := prodSectionFst E₂ E
  a ≫ (if p.2 = 0 then b ≫ prodSectionFst E E else
    if p.2 = 1 then b ≫ prodSectionSnd E E else prodSectionSnd E₂ E)

set_option backward.isDefEq.respectTransparency false in
/-- The vertex support of a product entry is the union of the inverse
images of its single elliptic zero locus. -/
theorem mem_support_abelianProductSectionMatrix_entry_iff
    (s : Fin 2 → Fin 3 → LineSection baseEllipticHyperplane)
    (x : fourfoldAbelianBase.toScheme) (i : Fin 2) (j : Fin 3) :
    x ∈ (sectionZeroIdeal _ (abelianProductSectionMatrix s i j)).support ↔
      ∃ p : Fin 2 × Fin 3,
        abelianProductFactor p x ∈ (sectionZeroIdeal _ (s i j)).support := by
  classical
  have hop : x ∈ lineSectionOpen (abelianProductSectionMatrix s i j) ↔
      ∀ p : Fin 2 × Fin 3, abelianProductFactor p x ∈ lineSectionOpen (s i j) := by
    rw [abelianProductSectionMatrix_open]
    simp only [Prod.forall, Fin.forall_fin_succ, Fin.isValue, Fin.forall_fin_zero,
      and_true, abelianProductFactor, Fin.succ_zero_eq_one, Fin.reduceEq,
      ite_true, ite_false, TopologicalSpace.Opens.mem_inf, Scheme.Hom.comp_apply]
    constructor <;> aesop
  rw [lineSectionOpen_eq_support_compl] at hop
  simp_rw [lineSectionOpen_eq_support_compl] at hop
  change (x ∉ (sectionZeroIdeal _ (abelianProductSectionMatrix s i j)).support) ↔
    ∀ p : Fin 2 × Fin 3, abelianProductFactor p x ∉ (sectionZeroIdeal _ (s i j)).support at hop
  exact not_iff_not.mp (by simpa only [not_exists] using hop)

set_option backward.isDefEq.respectTransparency false in
/-- With pairwise disjoint zero loci on the elliptic factor, the actual
abelian vertex support is a union of permutation loci. -/
theorem mem_support_abelianProductVertex_iff
    (s : Fin 2 → Fin 3 → LineSection baseEllipticHyperplane)
    (hdisj : ∀ u v : Fin 2 × Fin 3, u ≠ v → Disjoint
      ((sectionZeroIdeal _ (s u.1 u.2)).support : Set baseEllipticCurve.toScheme)
      ((sectionZeroIdeal _ (s v.1 v.2)).support : Set baseEllipticCurve.toScheme))
    (x : fourfoldAbelianBase.toScheme) :
    x ∈ (vertexIdeal (abelianProductSectionMatrix s)).support ↔
      ∃ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3),
        ∀ j, abelianProductFactor (e j) x ∈
          (sectionZeroIdeal _ (s j.1 j.2)).support := by
  have hiff : x ∈ (vertexIdeal (abelianProductSectionMatrix s)).support ↔
      ∀ j : Fin 2 × Fin 3, ∃ p : Fin 2 × Fin 3,
        abelianProductFactor p x ∈ (sectionZeroIdeal _ (s j.1 j.2)).support := by
    rw [vertexIdeal, iSup_prod', Scheme.IdealSheafData.support_iSup]
    simp only [TopologicalSpace.Closeds.mem_iInf, mem_support_abelianProductSectionMatrix_entry_iff]
  rw [hiff]
  constructor
  · intro hx
    choose g hg using hx
    have hinj : Function.Injective g := by
      intro j k hjk
      by_contra hn
      exact Set.disjoint_left.mp (hdisj j k hn) (hg j) (hjk.symm ▸ hg k)
    exact ⟨Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩, hg⟩
  · rintro ⟨e, he⟩ j
    exact ⟨e j, he j⟩

end DKInequality.ProjectiveFourfold
