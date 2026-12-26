module

public import DKInequality.VeryGeneralMatrix
public import DKInequality.ThreefoldPicardCubes
public import DKInequality.AbelianDivisorConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! Simultaneous smoothness, integrality and countable avoidance in the
complete cubic linear system of the example. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open DKInequality.ProjectiveFourfold

public section
noncomputable section
namespace DKInequality.VeryGeneral

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

variable {A : Scheme.{0}} [A.Over (Spec (.of ℂ))]

theorem matrix_of_complete_system [A.IsSeparated] [Smooth (A ↘ Spec (.of ℂ))]
    (L : InvertibleSheaf A) [Module.Finite ℂ Γ(L.obj, ⊤)]
    {J : Type} [Fintype J] (s : J → Γ(L.obj, ⊤)) (V : J → A.affineOpens)
    (hV : ∀ j, L.obj.nonvanishingLocus (s j) = (V j).val)
    (hcover : ∀ x : A, ∃ j, x ∈ (V j).val)
    (Z : ℕ → Set Γ(L.obj, ⊤)) (hz : ∀ n, Thin (Z n)) :
    ∃ f : SectionMatrix L, HasDualEntryDerivations f ∧ HasVariations L (f 0 0) ∧
      ∀ n, L.obj.unitHomEquivTop (f 0 0) ∉ Z n := by
  let b := Module.finBasis ℂ Γ(L.obj, ⊤)
  let t : J ⊕ Fin (Module.finrank ℂ Γ(L.obj, ⊤)) → Γ(L.obj, ⊤) := Sum.elim s b
  let W (p : J × J) : A.affineOpens :=
    ⟨(V p.1).val ⊓ (V p.2).val, (V p.1).property.inf (V p.2).property⟩
  refine matrix_of_avoidance L t (fun p ↦ Sum.inl p.1) W ?_ ?_ ?_ ?_ Z hz
  · intro p
    change (V p.1).val ⊓ (V p.2).val ≤ L.obj.nonvanishingLocus (s p.1)
    rw [hV]
    exact inf_le_left
  · intro x
    obtain ⟨j,hj⟩ := hcover x
    exact ⟨j,hj,hj⟩
  · intro i j
    simp only [W,inf_idem]
  intro w
  refine ⟨Sum.elim (fun _ ↦ 0) (b.repr w), ?_⟩
  simpa [Fintype.sum_sum_type,t] using b.sum_repr w

local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

local notation "Γ₃" => Γ(threefoldSurfaceLine.obj, ⊤)
local notation "U₃" => threefoldSurfaceLine.obj.unitHomEquivTop

/-- A single nonzero section is simultaneously smooth, integral, and
outside all the given exceptional loci in the full space of sections. -/
theorem exists_surface_with_variations (Z : ℕ → Set Γ₃) (hz : ∀ n, Thin (Z n)) :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      HasVariations threefoldSurfaceLine σ ∧ ∀ n, (U₃) σ ∉ Z n := by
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
  have : threefoldAbelianBase.toScheme.IsProjectiveOver ℂ := threefoldAbelianBase_projective
  have hd : 0 < topologicalKrullDim A :=
    show 0 < threefoldAbelianBase.dim by rw [threefoldAbelianBase_dim]; norm_num
  have := finite_projective_of_positive_dimension ℂ hd threefoldSurfaceLine.obj 0
  have : Module.Finite ℂ Γ₃ :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv ℂ A threefoldSurfaceLine.obj)
  have : Smooth (A ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth a)
  obtain ⟨f,hf,hvar,hz'⟩ := matrix_of_complete_system threefoldSurfaceLine
    (fun j : J ↦ s j.val) V (fun _ ↦ rfl) hcover Z hz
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
  have : Nonempty (threefoldSurface σ) := ⟨hx'.choose⟩
  have hs : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) :=
    smooth_section_of_dual_derivations a hf 0 0
  exact ⟨σ,hσ,threefoldSurface_integral_of_smooth σ,hs,⟨Over.homMk p hp⟩,hvar,hz'⟩

theorem exists_surface (Z : ℕ → Set Γ₃) (hz : ∀ n, Thin (Z n)) :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ n, (U₃) σ ∉ Z n := by
  obtain ⟨σ,hσ,hi,hs,ho,_,he⟩ := exists_surface_with_variations Z hz
  exact ⟨σ,hσ,hi,hs,ho,he⟩

/-- The countable-exception form of Picard restriction suffices. All
smoothness and nonemptiness conditions are proved simultaneously. -/
theorem paperThreefold_of_very_general_restriction
    (Z : ℕ → Set Γ₃) (hz : ∀ n, Thin (Z n))
    (hNL : ∀ σ : LineSection threefoldSurfaceLine, σ ≠ 0 → IsIntegral (threefoldSurface σ) →
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) → (∀ n, (U₃) σ ∉ Z n) →
      Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ))) :
    PaperThreefold := by
  obtain ⟨σ,hσ,hi,hs,_,he⟩ := exists_surface Z hz
  exact ThreefoldModular.paperThreefold_of_noetherLefschetz σ hσ (hNL σ hσ hi hs he)

end DKInequality.VeryGeneral
