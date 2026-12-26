module

public import DKInequality.PicardLiftingInitial
public import DKInequality.PicardAlgebraizationThickening

/-! Infinitesimal Picard restriction for a smooth integral member of
the cubic system. Every line on the surface has a lift to every order. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X D E : Scheme.{0}} (p : D ⟶ X) [IsClosedImmersion p]

theorem neighborhood (L : InvertibleSheaf D) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ ∃ s : Γ(L.obj,p ⁻¹ᵁ W),
      L.obj.nonvanishingLocus s = p ⁻¹ᵁ W := by
  by_cases hx : x ∈ Set.range p
  · obtain ⟨y,rfl⟩ := hx
    obtain ⟨U,e,hy⟩ := L.obj.exists_mem_trivialization y
    obtain ⟨V,hV,h⟩ := p.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    let W : X.Opens := ⟨V,hV⟩
    have he : p ⁻¹ᵁ W = U := SetLike.ext' h
    refine ⟨W,show y ∈ p ⁻¹ᵁ W from he.symm ▸ hy,?_⟩
    rw [he]
    exact ⟨trivializationGenerator L.obj e,nonvanishingLocus_trivializationGenerator e⟩
  · let W : X.Opens := ⟨(Set.range p)ᶜ,p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine ⟨W,hx,0,?_⟩
    rw [nonvanishingLocus_zero]
    exact bot_unique (fun y hy ↦ False.elim (hy ⟨y,rfl⟩)) |>.symm

theorem affine_frame {J : Type} (V : J → X.affineOpens)
    (hv : ∀ x : X, ∃ j, x ∈ (V j).val) (L : InvertibleSheaf D) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ IsAffineOpen W ∧ (∃ j, W ≤ (V j).val) ∧
      ∃ s : Γ(L.obj,p ⁻¹ᵁ W), L.obj.nonvanishingLocus s = p ⁻¹ᵁ W := by
  obtain ⟨B,hx,s,hs⟩ := neighborhood p L x
  obtain ⟨j,hj⟩ := hv x
  obtain ⟨W,ha,hw,h⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ B ⊓ (V j).val from ⟨hx,hj⟩)
  have h' := p.preimage_mono (h.trans inf_le_left)
  refine ⟨W,hw,ha,⟨j,h.trans inf_le_right⟩,L.obj.presheaf.map (homOfLE h').op s,?_⟩
  rw [nonvanishingLocus_map,hs,inf_eq_left.mpr h']

theorem LiftingCover.lift [X.IsSeparated] [CompactSpace X] (h : LiftingCover p.ker)
    (n : ℕ) (hn : 0 < n) (i : E ⟶ X) [IsClosedImmersion i] (hi : i.ker = p.ker ^ n)
    (q : D ⟶ E) [IsClosedImmersion q] (hq : q ≫ i = p) (L : InvertibleSheaf D) :
    ∃ M : InvertibleSheaf E, LineBundleClass.pullback q (LineBundleClass.mk M) =
      LineBundleClass.mk L := by
  classical
  obtain ⟨J,_,V,hv,hl⟩ := h
  choose W hw ha hV s hs using affine_frame p V hv L
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (W x : Set X))
    (fun x ↦ (W x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hw x⟩)
  let U : S → X.Opens := fun x ↦ W x.val
  have hc : ⨆ x, U x = ⊤ := by
    refine top_unique (fun x _ ↦ ?_)
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hxy⟩
  have hu : ∀ k, IsAffineOpen (U k) := fun k ↦ ha _
  let b : Frames L (inverseCover p U) := ⟨fun k ↦ s k.val,fun k ↦ hs k.val⟩
  exact lift_class_of_frames p hu hc b (hl S U hu hc fun k ↦ hV _) n hn i hi q hq

end DKInequality.PicardLifting

namespace DKInequality
open PicardLifting

theorem threefoldSurface_formal_lifts_of_cover (σ : LineSection threefoldSurfaceLine)
    (hl : LiftingCover (threefoldSurfaceInclusion σ).ker) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (LineBundleClass.pullback (threefoldIntoThickening σ n hn)) := by
  have : threefoldAbelianBase.toScheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
  have : CompactSpace threefoldAbelianBase.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace threefoldAbelianBase.toOver.hom
  intro z
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective z
  obtain ⟨M,hM⟩ := hl.lift _ n hn _ (Scheme.IdealSheafData.ker_subschemeι _)
    (threefoldIntoThickening σ n hn) (threefoldIntoThickening_comp σ n hn) L
  exact ⟨_,hM⟩
/-- For a single smooth integral member of the prescribed system, every line
bundle comes from every infinitesimal neighborhood. -/
theorem threefoldSurface_exists_formal_lifts :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (n : ℕ) (hn : 0 < n), Function.Surjective
        (LineBundleClass.pullback (threefoldIntoThickening σ n hn)) := by
  obtain ⟨σ,hσ,hi,hs,ho,hl⟩ := exists_surface_liftingCover
  exact ⟨σ,hσ,hi,hs,ho,threefoldSurface_formal_lifts_of_cover σ hl⟩

end DKInequality
