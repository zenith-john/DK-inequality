module

public import DKInequality.AbelianDivisorTranslation
public import DKInequality.ThreefoldSmoothMember
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Connectedness of smooth ample divisors on abelian threefolds by translation. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

open ProjectiveFourfold AbelianDivisor

local notation "K" => Spec (CommRingCat.of ℂ)

private theorem integral_smooth_connected {X : Scheme} (p : X ⟶ K)
    [Smooth p] [ConnectedSpace X] : IsIntegral X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth p
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk X

set_option backward.isDefEq.respectTransparency false in
/-- Every proper surface embedded in the ambient scheme meets the zero
locus. Otherwise the restricted section makes the surface quasi-affine. -/
theorem surface_meets_section {A Y : Scheme} (p : Y ⟶ K) [IsProper p]
    (hY : topologicalKrullDim Y = 2) {L : InvertibleSheaf A}
    (hL : HasAffineNonvanishingCover L) (s : LineSection L)
    (j : Y ⟶ A) [IsClosedImmersion j] :
    ∃ y : Y, j y ∈ (sectionZeroIdeal L s).support := by
  by_contra! h
  let t := s.app ⊤ (1 : Γ(A, ⊤))
  have ht : j ⁻¹ᵁ L.obj.nonvanishingLocus t = ⊤ := by
    apply top_unique
    intro y _
    change j y ∈ lineSectionOpen s
    rw [lineSectionOpen_eq_support_compl]
    exact h y
  have : IsFinite p := finite_of_nowhere_vanishing p (hL.pullback j) (pullbackGlobal j t)
    ((nonvanishingLocus_pullbackGlobal j L t).trans ht)
  have hdisc := p.isDiscrete_preimage_singleton (IsLocalRing.closedPoint ℂ)
  have htop : p ⁻¹' ({IsLocalRing.closedPoint ℂ} : Set K) = Set.univ := by
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  have : DiscreteTopology Y := isDiscrete_univ_iff.mp (htop ▸ hdisc)
  have hb := topologicalKrullDim_zero_of_discreteTopology Y
  rw [hY] at hb
  norm_num at hb

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A smooth surface cut out by a section of a polarization admitting an
affine nonvanishing cover on a complex abelian threefold is connected. -/
theorem abelian_surface_section_connected (A : AbelianVariety ℂ)
    [SmoothOfRelativeDimension 3 A.toOver.hom] {L : InvertibleSheaf A.toScheme}
    (hL : HasAffineNonvanishingCover L) (s : LineSection L)
    [Nonempty (sectionZeroLocus L s)]
    [SmoothOfRelativeDimension 2 ((sectionZeroIdeal L s).subschemeι ≫ A.toOver.hom)] :
    ConnectedSpace (sectionZeroLocus L s) := by
  let I := sectionZeroIdeal L s
  let D := I.subscheme
  let a := I.subschemeι ≫ A.toOver.hom
  have : Smooth a := SmoothOfRelativeDimension.smooth 2 _
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian a
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨y, Set.eq_univ_of_forall fun x ↦ ?_⟩
  by_contra hx
  let U := D.connectedComponentOpen x
  let V := D.connectedComponentOpen y
  let W : D.Opens := ⟨(connectedComponent y)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact isOpen_connectedComponent.isClosed_compl)
  let X := Over.mk (U.ι ≫ a)
  let Y := Over.mk (V.ι ≫ a)
  let Z := Over.mk (W.ι ≫ a)
  let G := A.toOver
  let i : X ⟶ G := Over.homMk (U.ι ≫ I.subschemeι) (Category.assoc _ _ _)
  let j : Y ⟶ G := Over.homMk (V.ι ≫ I.subschemeι) (Category.assoc _ _ _)
  let k : Z ⟶ G := Over.homMk (W.ι ≫ I.subschemeι) (Category.assoc _ _ _)
  have : IsProper X.hom := inferInstanceAs (IsProper (U.ι ≫ a))
  have : IsProper Y.hom := inferInstanceAs (IsProper (V.ι ≫ a))
  have : IsProper Z.hom := inferInstanceAs (IsProper (W.ι ≫ a))
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (U.ι ≫ I.subschemeι))
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (V.ι ≫ I.subschemeι))
  have : IsClosedImmersion k.left := inferInstanceAs (IsClosedImmersion (W.ι ≫ I.subschemeι))
  have : SmoothOfRelativeDimension 2 X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (U.ι ≫ a))
  have : SmoothOfRelativeDimension 2 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (V.ι ≫ a))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 2 _
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 2 _
  have : ConnectedSpace X.left := inferInstanceAs (ConnectedSpace U.toScheme)
  have : ConnectedSpace Y.left := inferInstanceAs (ConnectedSpace V.toScheme)
  have : IsIntegral X.left := integral_smooth_connected X.hom
  have : IsIntegral Y.left := integral_smooth_connected Y.hom
  have : IrreducibleSpace (X ⊗ Y).left := tensor_irreducible X Y
  have hX : topologicalKrullDim X.left = 2 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom (n := 2)
  have hY : topologicalKrullDim Y.left = 2 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.hom (n := 2)
  have hG : topologicalKrullDim G.left = 3 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension A.toOver.hom (n := 3)
  have hxy : Disjoint (connectedComponent x) (connectedComponent y) :=
    connectedComponent_disjoint fun he ↦ hx (he ▸ mem_connectedComponent)
  have hu (u : U.toScheme) : U.ι u ∈ connectedComponent x := by
    rw [← D.coe_connectedComponentOpen, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self u
  have hv (v : V.toScheme) : V.ι v ∈ connectedComponent y := by
    rw [← D.coe_connectedComponentOpen, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self v
  have hd : Disjoint (Set.range i.left) (Set.range j.left) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,he⟩
    have h : V.ι v = U.ι u := I.subschemeι.isClosedEmbedding.injective he
    exact Set.disjoint_left.mp hxy (hu u) (h ▸ hv v)
  have hd' : Disjoint (Set.range k.left) (Set.range j.left) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨v,he⟩
    have h : V.ι v = W.ι w := I.subschemeι.isClosedEmbedding.injective he
    have hw : W.ι w ∈ (W : Set D) := by rw [← Scheme.Opens.range_ι]; exact Set.mem_range_self w
    exact hw (h ▸ hv v)
  obtain ⟨u, hu, _⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem X.hom
    (Set.univ_nonempty)
  obtain ⟨t, ht⟩ := exists_avoiding_translation i j k hX hG hd hd' (Over.homMk u hu)
  let l := j ≫ (TauCeti.leftTranslation t).hom
  have : IsClosedImmersion l.left := by unfold l; rw [Over.comp_left]; infer_instance
  have havoid := range_avoids_of_points l _
    (j.left.isClosedEmbedding.isClosed_range.union k.left.isClosedEmbedding.isClosed_range)
    (fun v ↦ by simpa only [Category.assoc, l] using ht v)
  obtain ⟨w,hw⟩ := surface_meets_section Y.hom hY hL s l.left
  change l.left w ∈ (I.support : Set A.toScheme) at hw
  rw [← I.range_subschemeι] at hw
  obtain ⟨z,hz⟩ := hw
  apply havoid w
  by_cases hz' : z ∈ connectedComponent y
  · rw [← D.coe_connectedComponentOpen, ← Scheme.Opens.range_ι] at hz'
    obtain ⟨v,rfl⟩ := hz'
    exact Or.inl ⟨v,hz⟩
  · exact Or.inr ⟨⟨z,hz'⟩,hz⟩

/-- A smooth member of the original linear system is integral. -/
theorem threefoldSurface_integral_of_smooth (σ : LineSection threefoldSurfaceLine)
    [Nonempty (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] :
    IsIntegral (threefoldSurface σ) := by
  have : threefoldAbelianBase.toScheme.IsSeparated :=
    ⟨by rw [← CategoryTheory.Limits.terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
  have : SmoothOfRelativeDimension 2 ((sectionZeroIdeal threefoldSurfaceLine σ).subschemeι ≫
      threefoldAbelianBase.toOver.hom) := by
    exact (inferInstance : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ))
  have : ConnectedSpace (threefoldSurface σ) := abelian_surface_section_connected threefoldAbelianBase (L := threefoldSurfaceLine)
    (threefoldHyperplane_hasAffineNonvanishingCover.tensorPow_succ 2) σ
  have : Smooth (threefoldSurfaceToComplex σ) := SmoothOfRelativeDimension.smooth 2 _
  exact integral_smooth_connected (threefoldSurfaceToComplex σ)

/-- Existence on the explicit abelian threefold, including the class of
the defining ideal and a rational point. -/
theorem exists_integral_smooth_threefoldSurface :
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      @Scheme.IsProjectiveOver ℂ _ (threefoldSurface σ) ⟨threefoldSurfaceToComplex σ⟩ ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∃ hI : (sectionZeroIdeal threefoldSurfaceLine σ).IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk threefoldHyperplane ^ 3)⁻¹ := by
  obtain ⟨σ, hn, ho, hne, hs, hp⟩ := exists_smooth_threefoldSurface
  exact ⟨σ, hn, threefoldSurface_integral_of_smooth σ, hs, hp, ho, threefoldSurface_cartier σ hn⟩

end DKInequality