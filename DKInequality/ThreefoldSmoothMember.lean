module

public import DKInequality.FourfoldGeneralVertexNonempty
public import DKInequality.FourfoldRankOneTransverse
public import DKInequality.ThreefoldProjective
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! Smooth members of the specified linear system on the abelian threefold. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

open ProjectiveFourfold

variable {A : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- A unit derivative in absolute differentials makes the local equation
a parameter at every point of its zero scheme. -/
theorem regular_section_stalk_of_dual_derivations (a : A ⟶ Spec (.of ℂ)) [Smooth a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) (i : Fin 2) (j : Fin 3)
    (z : (sectionZeroIdeal L (f i j)).subscheme) :
    let I := sectionZeroIdeal L (f i j)
    let T := I.subscheme.presheaf.stalk z
    IsRegularLocalRing T ∧ ringKrullDim T + 1 = ringKrullDim (A.presheaf.stalk (I.subschemeι z)) := by
  intro I T
  let x := I.subschemeι z
  obtain ⟨V, hxV, v, r, hv, hr, hQ, d, hd⟩ := h x
  let y := V.property.primeIdealOf ⟨x, hxV⟩
  let P := y.asIdeal
  let S := A.presheaf.stalk x
  let φ := (A.presheaf.germ V.val x hxV).hom
  let : Algebra Γ(A, V) S := φ.toAlgebra
  have : P.IsPrime := y.isPrime
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk ⟨x, hxV⟩
  have : IsRegularLocalRing S := isRegularLocalRing_stalk_of_smooth a x
  have hw (W : A.Opens) (k : W ⟶ V.val) :
      Function.Bijective fun c : Γ(A, W) ↦ c • L.obj.presheaf.map k.op v := by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff v (𝟙 V.val)).mp hv.ge W k
  let frame := normalizedDualFrameOfGenerator L V v hw
  have hnorm := normalizedDualFrameOfGenerator_pairing L V v hw
  have heq : I.ideal V = Ideal.span {r (i,j)} := by
    rw [sectionZeroIdeal_ideal_eq_span_coefficient L (f i j) V frame,
      sectionCoefficient_eq_of_app_one L (f i j) V frame v _ hnorm (hr i j)]
  have hy : y ∈ V.property.fromSpec ⁻¹' (I.support : Set A) := by
    change V.property.fromSpec (V.property.primeIdealOf ⟨x,hxV⟩) ∈ (I.support : Set A)
    rw [V.property.fromSpec_primeIdealOf, ← I.range_subschemeι]
    exact Set.mem_range_self z
  rw [I.fromSpec_preimage_support V.property, heq] at hy
  have hm : r (i,j) ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hy
  let u := algebraMap Γ(A, V) S (r (i,j))
  have hu : u ∈ maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P S]
    exact Ideal.mem_map_of_mem _ hm
  have hu' : u ∉ maximalIdeal S ^ 2 := by
    have hunit : d (i,j) (r (i,j)) ∉ P := by
      simp only [hd, ↓reduceIte]
      exact fun h1 ↦ Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr h1)
    simpa only [map_zero, Ideal.span_singleton_zero, bot_sup_eq] using
      notMem_span_sup_sq_of_derivation P S (d (i,j)) P.zero_mem hm (map_zero _) hunit
  have he : RingHom.ker (I.subschemeι.stalkMap z).hom = Ideal.span {u} := by
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, I.ker_subschemeι,
      I.stalkIdeal_eq_map V x hxV, heq, Ideal.map_span, Set.image_singleton]
    rfl
  let e := (Ideal.quotEquivOfEq he.symm).trans
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective z))
  have : IsRegularLocalRing (S ⧸ Ideal.span {u}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hu hu'
  refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
  have hn := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
    (show u ≠ 0 from fun h0 ↦ hu' (h0 ▸ zero_mem _))
  rw [← ringKrullDim_eq_of_ringEquiv e,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S ⧸ Ideal.span {u}),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)]
  exact_mod_cast hn

set_option backward.isDefEq.respectTransparency false in
theorem smooth_section_of_dual_derivations (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 3 a]
    {f : SectionMatrix L} (h : HasDualEntryDerivations f) (i : Fin 2) (j : Fin 3) :
    SmoothOfRelativeDimension 2 ((sectionZeroIdeal L (f i j)).subschemeι ≫ a) := by
  let I := sectionZeroIdeal L (f i j)
  have : Smooth a := SmoothOfRelativeDimension.smooth 3 a
  have : ∀ z : I.subscheme, IsRegularLocalRing (I.subscheme.presheaf.stalk z) :=
    fun z ↦ (regular_section_stalk_of_dual_derivations a h i j z).1
  apply (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ _).mpr
  refine ⟨Scheme.Hom.smooth_of_isRegularLocalRing_stalk _, fun z hz ↦ ?_⟩
  have hc : I.subschemeι z ∈ closedPoints A := by
    change z ∈ I.subschemeι ⁻¹' closedPoints A
    rw [I.subschemeι.isClosedEmbedding.preimage_closedPoints]
    exact hz
  have hdim := (regular_section_stalk_of_dual_derivations a h i j z).2.trans
    (((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq a 3).mp inferInstance).2 _ hc)
  have hh : ringKrullDim (I.subscheme.presheaf.stalk z) + 1 = (2 : WithBot ℕ∞) + 1 :=
    hdim.trans (by norm_num)
  rwa [ENat.WithBot.add_one_cancel] at hh

/-- The construction admits a nonempty smooth projective member of |3H|.
No Picard group assertion is made here. -/
theorem exists_smooth_threefoldSurface :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      Nonempty (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      @Scheme.IsProjectiveOver ℂ _ (threefoldSurface σ) ⟨threefoldSurfaceToComplex σ⟩ := by
  classical
  let A := threefoldAbelianBase.toScheme
  let a := threefoldAbelianBase.toOver.hom
  have : Nonempty A := ⟨threefoldAbelianBase.zeroPoint⟩
  have : Smooth a := SmoothOfRelativeDimension.smooth 3 _
  have : A.IsSeparated := ⟨by rw [← terminal.comp_from a]; infer_instance⟩
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace a
  have hL : HasAffineNonvanishingCover threefoldSurfaceLine :=
    threefoldHyperplane_hasAffineNonvanishingCover.tensorPow_succ 2
  have hcoverL := hL
  choose s hs ha using hcoverL
  let U (x : A) := threefoldSurfaceLine.obj.nonvanishingLocus (s x)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set A))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hs x⟩)
  let V (j : J) : A.affineOpens := ⟨U j.val, ha j.val⟩
  have hcover (x : A) : ∃ j, x ∈ (V j).val := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  obtain ⟨f, hf⟩ := exists_matrix_with_dual_entry_derivations_of_cover a threefoldSurfaceLine
    (fun j : J ↦ s j.val) V (fun _ ↦ rfl) hcover
  let σ := f 0 0
  have hσ : σ ≠ 0 := by
    intro hz
    obtain ⟨W, hxW, v, r, hv, hr, hQ, d, hd⟩ := hf threefoldAbelianBase.zeroPoint
    have hzero : r (0,0) = 0 := by
      apply injective_smul_of_le_nonvanishingLocus hv.ge
      change r (0,0) • v = (0 : Γ(A,W)) • v
      rw [← hr, show f 0 0 = 0 from hz, Scheme.Modules.Hom.zero_app, zero_smul]
      rfl
    have hk := hd (0,0) (0,0)
    rw [hzero, map_zero, ite_eq_left rfl] at hk
    exact (W.property.primeIdealOf ⟨_,hxW⟩).isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr (hk ▸ zero_mem _))
  obtain ⟨x, hx⟩ := exists_common_zero_of_card_le (n := 3) a hL (fun _ : Unit ↦ σ) Finset.univ (by decide)
  have hx' : x ∈ ((sectionZeroIdeal threefoldSurfaceLine σ).support : Set A) := hx () (Finset.mem_univ _)
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx'
  obtain ⟨p, hp, _⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
    (threefoldSurfaceToComplex σ) ⟨hx'.choose, Set.mem_univ _⟩
  exact ⟨σ, hσ, ⟨Over.homMk p hp⟩, ⟨hx'.choose⟩, smooth_section_of_dual_derivations a hf 0 0,
    threefoldSurface_projective σ⟩

end DKInequality