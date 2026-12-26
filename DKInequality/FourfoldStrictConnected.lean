module

public import DKInequality.FourfoldRankOneCenterPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Reduction of the prime exceptional divisor to connectedness of the image center. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {X Y A : Scheme} {L : InvertibleSheaf A}

private theorem connected_subscheme_of_support (I : X.IdealSheafData)
    (h : _root_.IsConnected (I.support : Set X)) : ConnectedSpace I.subscheme := by
  rw [← I.range_subschemeι] at h
  have hc := h.preimage_of_isClosedMap I.subschemeι.isClosedEmbedding.injective
    I.subschemeι.isClosedEmbedding.isClosedMap (Set.Subset.refl _)
  rwa [Set.preimage_range, ← connectedSpace_iff_univ] at hc

/-- Over an open where the modification is an isomorphism, the inverse
image of a nonempty open in an integral center is connected. The schematic
closure has connected support as well. -/
theorem connected_strictAway [IsNoetherian Y] (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (f : Y ⟶ X) [Surjective f] (D : X.Opens) (E : Y.IdealSheafData)
    (he : E.support.compl = f ⁻¹ᵁ D) [IsOpenImmersion ((f ⁻¹ᵁ D).ι ≫ f)]
    (hne : ((I.support : Set X) ∩ D).Nonempty) :
    ConnectedSpace (strictAway (I.comap f) E).subscheme := by
  let U := f ⁻¹ᵁ D
  let V := I.subschemeι ⁻¹ᵁ D
  let g := U.ι ≫ f
  let K := I.comap f
  have : IsNoetherian K.subscheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType K.subschemeι
  have hv : Nonempty V.toScheme := by
    obtain ⟨x, hx, hd⟩ := hne
    change x ∈ (I.support : Set X) at hx
    rw [← I.range_subschemeι] at hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨⟨z, hd⟩⟩
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have htarget : _root_.IsConnected ((I.support : Set X) ∩ D) := by
    have hi := isConnected_range (V.ι ≫ I.subschemeι).continuous
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι] at hi
    change _root_.IsConnected (I.subschemeι '' (I.subschemeι ⁻¹' (D : Set X))) at hi
    rw [Set.image_preimage_eq_inter_range, I.range_subschemeι, Set.inter_comm] at hi
    exact hi
  have hrg : ((I.support : Set X) ∩ D) ⊆ Set.range g := by
    rintro x ⟨_, hx⟩
    obtain ⟨y, rfl⟩ := f.surjective x
    exact ⟨⟨y, hx⟩, rfl⟩
  have hconn := (htarget.preimage_of_isOpenMap g.isOpenEmbedding.injective g.isOpenMap
    hrg).image U.ι U.ι.continuous.continuousOn
  apply connected_subscheme_of_support
  rw [strictAway, he, Scheme.Hom.support_ker]
  apply IsConnected.closure
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  have heq : K.subschemeι '' (K.subschemeι ⁻¹' (U : Set Y)) =
      U.ι '' (g ⁻¹' ((I.support : Set X) ∩ D)) := by
    rw [Set.image_preimage_eq_inter_range, K.range_subschemeι]
    dsimp only [K]
    rw [support_comap]
    ext y
    constructor
    · rintro ⟨hy, hi⟩
      exact ⟨⟨y,hy⟩, ⟨hi, hy⟩, rfl⟩
    · rintro ⟨z, ⟨hi, _⟩, rfl⟩
      exact ⟨z.property, hi⟩
  exact heq.symm ▸ hconn

set_option backward.isDefEq.respectTransparency false in
theorem image_center_inter_rankOne (a : A ⟶ Spec (.of ℂ))
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a] {f : SectionMatrix L}
    (h : HasDualEntryDerivations f) (W : A.Opens)
    (z : (vertexIdeal f).subscheme) (hz : (vertexIdeal f).subschemeι z ∈ W) :
    let V := imageIncidenceToBase a f ⁻¹ᵁ W
    let R := imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
    let I := componentCenterIdeal a f W
    ((I.support : Set V.toScheme) ∩ (V.ι ⁻¹ᵁ R)).Nonempty := by
  intro V R I
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  obtain ⟨x, hx, hn, hd, hc⟩ := exists_rankOne_center_near_vertex a f W z hz
  change x ∈ ((determinantalIdeal f).support : Set A) at hd
  rw [← (determinantalIdeal f).range_subschemeι] at hd
  obtain ⟨y, rfl⟩ := hd
  let y' : (rankOneLocus f).toScheme := ⟨y, hn⟩
  let e := imageIncidenceRankOneIso ℂ a f
  let u := R.ι (e.inv y')
  have hu : imageIncidenceToBase a f u = (determinantalIdeal f).subschemeι y := by
    change (R.ι ≫ imageIncidenceToBase a f) (e.inv y') = _
    rw [← imageIncidenceRankOneIso_over_base ℂ a f]
    change _ = ((rankOneLocus f).ι ≫ (determinantalIdeal f).subschemeι) y'
    rw [Scheme.Hom.comp_apply, show e.hom (e.inv y') = y' by
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl]
    rfl
  have hv : u ∈ V := show imageIncidenceToBase a f u ∈ W from hu.symm ▸ hx
  refine ⟨⟨u, hv⟩, ?_, (e.inv y').property⟩
  dsimp only [I, componentCenterIdeal, centerIdeal]
  rw [support_comap, support_comap]
  exact show imageIncidenceToBase a f u ∈ (centerBaseIdeal f).support from hu.symm ▸ hc

set_option backward.isDefEq.respectTransparency false in
theorem IncidenceComponent.strict_connected {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    [ConnectedSpace (componentCenterIdeal a f W).subscheme] :
    ConnectedSpace (componentStrictCenterIdeal a f W).subscheme := by
  let I := componentCenterIdeal a f W
  let E := componentVertexIdeal a f W
  let s := simultaneousComponentToImage a f W
  let V := imageIncidenceToBase a f ⁻¹ᵁ W
  let U := simultaneousComponentOpen a f W
  let R := imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
  let D := V.ι ⁻¹ᵁ R
  let p := I.subschemeι ≫ V.ι ≫ imageIncidenceToBase a f ≫ a
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  have : Smooth p := (h.component_image_geometry a W).1
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian p
  have : ∀ x : I.subscheme, IsRegularLocalRing (I.subscheme.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth p
  have : IsIntegral I.subscheme := isIntegral_of_connected_of_isRegularLocalRing_stalk _
  have : IsModification s := (c.simultaneous_geometry h).1
  have := c.image_closed
  have := imageIncidenceToBase_proper a f
  have : IsNoetherian V.toScheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
    (V.ι ≫ imageIncidenceToBase a f ≫ a)
  have : IsNoetherian U.toScheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType s
  have hs : s ≫ V.ι = U.ι ≫ simultaneousToImage a f := morphismRestrict_ι _ _
  have he : E.support.compl = s ⁻¹ᵁ D := by
    dsimp only [E, componentVertexIdeal, simultaneousVertexIdeal, D, R]
    rw [compl_support_comap, compl_support_comap, matrixNonzeroOpen_eq_vertex_support_compl]
    rw [← Scheme.Hom.comp_preimage s V.ι, hs, Scheme.Hom.comp_preimage,
      Scheme.Hom.comp_preimage]
  have ho : IsOpenImmersion (((s ⁻¹ᵁ D).ι ≫ s) ≫ V.ι) := by
    have := (simultaneousRankOne_isIso a f).1
    rw [Category.assoc, hs]
    have hu : s ⁻¹ᵁ D = U.ι ⁻¹ᵁ (simultaneousToImage a f ⁻¹ᵁ R) := by
      dsimp only [D]
      rw [← Scheme.Hom.comp_preimage, hs, Scheme.Hom.comp_preimage]
    rw [hu, ← Category.assoc, ← morphismRestrict_ι, Category.assoc, ← morphismRestrict_ι]
    exact inferInstanceAs (IsOpenImmersion ((U.ι ∣_ (simultaneousToImage a f ⁻¹ᵁ R)) ≫
      simultaneousComponentToImage a f (matrixNonzeroOpen f) ≫ R.ι))
  have := IsOpenImmersion.of_comp ((s ⁻¹ᵁ D).ι ≫ s) V.ι
  rw [componentStrictCenterIdeal_eq_strictAway]
  apply connected_strictAway I s D E he
  exact image_center_inter_rankOne a h W z hz

theorem IncidenceComponent.roof_exceptional_integral {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    [ConnectedSpace (componentCenterIdeal a f W).subscheme] :
    let J := componentStrictCenterIdeal a f W
    IsIntegral (J.comap J.blowupToBase).subscheme := by
  have := c.strict_connected h z hz
  exact h.component_exceptional_integral a W

/-- If the whole image center is connected then it lies in the chosen
clopen component, since this component meets the rank-one center. -/
theorem IncidenceComponent.center_connected {a : A ⟶ Spec (.of ℂ)}
    [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    [ConnectedSpace (centerIdeal a f).subscheme] :
    ConnectedSpace (componentCenterIdeal a f W).subscheme := by
  let I := centerIdeal a f
  let U := imageIncidenceToBase a f ⁻¹ᵁ W
  have hI : _root_.IsConnected (I.support : Set (imageIncidence a f)) := by
    rw [← I.range_subschemeι]
    exact isConnected_range I.subschemeι.continuous
  have : IsClosedImmersion U.ι := c.image_closed
  have hcl : IsClosed (U : Set (imageIncidence a f)) := by
    rw [← U.range_ι]
    exact U.ι.isClosedEmbedding.isClosed_range
  obtain ⟨x, hx, _⟩ := image_center_inter_rankOne a h W z hz
  change x ∈ ((I.comap U.ι).support : Set U.toScheme) at hx
  rw [support_comap] at hx
  have hsub : (I.support : Set (imageIncidence a f)) ⊆ (U : Set (imageIncidence a f)) :=
    hI.isPreconnected.subset_isClopen ⟨hcl, U.isOpen⟩ ⟨U.ι x, hx, x.property⟩
  rw [← U.range_ι] at hsub
  apply connected_subscheme_of_support
  rw [componentCenterIdeal, support_comap]
  exact hI.preimage_of_isOpenMap U.ι.isOpenEmbedding.injective U.ι.isOpenMap hsub

theorem IncidenceComponent.roof_exceptional_integral_of_center_connected
    {a : A ⟶ Spec (.of ℂ)} [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    {f : SectionMatrix L} {W : A.Opens} (c : IncidenceComponent a f W)
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z ∈ W)
    [ConnectedSpace (centerIdeal a f).subscheme] :
    let J := componentStrictCenterIdeal a f W
    IsIntegral (J.comap J.blowupToBase).subscheme := by
  have := c.center_connected h z hz
  exact c.roof_exceptional_integral h z hz

end DKInequality.ProjectiveFourfold
