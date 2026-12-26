module

public import DKInequality.FourfoldIncidenceComponents
public import DKInequality.FourfoldProductVertexReduced
import DKInequality.FourfoldPivotCoverage
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The proper projection from the image centre to the traceless determinantal locus.
Its fibres are connected, so connectedness may be checked on the abelian base. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A : Scheme} {L : InvertibleSheaf A} {k : Type} [Field k]

/-- The only minor needed on the threefold `H` of the manuscript. -/
def centerMinor (f : SectionMatrix L) : LineSection (L.tensorProduct L) :=
  tensorLineSection (f 0 0) (f 1 1) - tensorLineSection (f 0 1) (f 1 0)

/-- The three equations of `H` and the remaining quadratic equation. -/
def centerProjectionIdeal (f : SectionMatrix L) : A.IdealSheafData :=
  centerBaseIdeal f ⊔ sectionZeroIdeal _ (centerMinor f)

private theorem zero_le_iff (I : A.IdealSheafData) (s : LineSection L) :
    sectionZeroIdeal L s ≤ I ↔ (Scheme.Modules.pullback I.subschemeι).map s = 0 := by
  rw [← sectionZeroIdeal_comap_eq_bot_iff, ← le_bot_iff, ← le_map_iff_comap_le,
    map_bot, ker_subschemeι]

private theorem diff_le {I : A.IdealSheafData} {s t : LineSection L}
    (hs : sectionZeroIdeal L s ≤ I) (ht : sectionZeroIdeal L t ≤ I) :
    sectionZeroIdeal L (s - t) ≤ I := by
  rw [zero_le_iff] at hs ht ⊢
  rw [Functor.map_sub, hs, ht, sub_zero]

private theorem tensor_le {I : A.IdealSheafData} (s t : LineSection L)
    (h : sectionZeroIdeal L s ≤ I ∨ sectionZeroIdeal L t ≤ I) :
    sectionZeroIdeal _ (tensorLineSection s t) ≤ I := by
  rw [sectionZeroIdeal_tensor]
  intro U
  rcases h with hs | ht
  · exact Ideal.mul_le_left.trans (hs U)
  · exact Ideal.mul_le_right.trans (ht U)

theorem determinantalIdeal_le_vertex (f : SectionMatrix L) :
    determinantalIdeal f ≤ vertexIdeal f := by
  have h (i : Fin 3) : sectionZeroIdeal L (f 0 i) ≤ vertexIdeal f :=
    le_iSup_of_le 0 (le_iSup_of_le i le_rfl)
  exact iSup_le fun i ↦ iSup_le fun j ↦
    diff_le (tensor_le _ _ (.inl (h i))) (tensor_le _ _ (.inl (h j)))

private theorem indices_cases (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) (he : i ≠ j) :
    i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega

private theorem reverse_diff_le {I : A.IdealSheafData} {s t : LineSection L}
    (h : sectionZeroIdeal L (s - t) ≤ I) : sectionZeroIdeal L (t - s) ≤ I := by
  rw [zero_le_iff, Functor.map_sub, sub_eq_zero] at h ⊢
  exact h.symm

private theorem minor_le (f : SectionMatrix L) :
    sectionZeroIdeal _ (centerMinor f) ≤ determinantalIdeal f := by
  unfold determinantalIdeal
  exact le_iSup_of_le (0 : Fin 3) (le_iSup_of_le (1 : Fin 3) le_rfl)

/-- This equality holds scheme-theoretically even at a vertex. -/
theorem centerProjectionIdeal_eq (f : SectionMatrix L) :
    centerProjectionIdeal f = centerBaseIdeal f ⊔ determinantalIdeal f := by
  let I := centerProjectionIdeal f
  have h : centerBaseIdeal f ≤ I := le_sup_left
  have h₀ : sectionZeroIdeal _ (f 0 2) ≤ I :=
    (le_sup_left.trans le_sup_left).trans h
  have h₁ : sectionZeroIdeal _ (f 1 2) ≤ I :=
    (le_sup_right.trans le_sup_left).trans h
  have hminor : sectionZeroIdeal _ (centerMinor f) ≤ I := le_sup_right
  refine le_antisymm (sup_le_sup_left (minor_le f) (centerBaseIdeal f)) ?_
  unfold determinantalIdeal
  refine sup_le h (iSup_le fun i ↦ iSup_le fun j ↦ ?_)
  by_cases hi : i = 2
  · subst i
    exact diff_le (tensor_le _ _ (.inl h₀)) (tensor_le _ _ (.inr h₁))
  by_cases hj : j = 2
  · subst j
    exact diff_le (tensor_le _ _ (.inr h₁)) (tensor_le _ _ (.inl h₀))
  by_cases he : i = j
  · subst j
    rw [zero_le_iff, sub_self, Functor.map_zero]
  rcases indices_cases i j hi hj he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hminor
  · exact reverse_diff_le hminor

variable (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)

theorem imageIncidence_range_eq_support :
    Set.range (imageIncidenceToBase a f) = (determinantalIdeal f).support := by
  let g := imageIncidenceToBase a f
  let U := g ⁻¹ᵁ matrixNonzeroOpen f
  let e := imageIncidenceRankOneIso k a f
  ext x
  by_cases hx : x ∈ (vertexIdeal f).support
  · have hd : x ∈ (determinantalIdeal f).support :=
      support_antitone (determinantalIdeal_le_vertex f) hx
    change x ∈ ((vertexIdeal f).support : Set A) at hx
    rw [← (vertexIdeal f).range_subschemeι] at hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨u, hu⟩ := (imageIncidence_vertex_connected a f z).nonempty
    exact iff_of_true ⟨u, hu⟩ hd
  have hn : x ∈ matrixNonzeroOpen f := by
    rw [matrixNonzeroOpen_eq_vertex_support_compl]
    exact hx
  rw [← (determinantalIdeal f).range_subschemeι]
  constructor
  · rintro ⟨u, rfl⟩
    let v : U.toScheme := ⟨u, hn⟩
    refine ⟨(rankOneLocus f).ι (e.hom v), ?_⟩
    exact congrArg (fun t ↦ t v) (imageIncidenceRankOneIso_over_base k a f)
  · rintro ⟨z, rfl⟩
    let v : (rankOneLocus f).toScheme := ⟨z, hn⟩
    refine ⟨U.ι (e.inv v), ?_⟩
    change (U.ι ≫ g) (e.inv v) = _
    rw [← imageIncidenceRankOneIso_over_base k a f]
    change _ = ((rankOneLocus f).ι ≫ (determinantalIdeal f).subschemeι) v
    rw [Scheme.Hom.comp_apply, show e.hom (e.inv v) = v by
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl]
    rfl

theorem image_center_projection :
    imageIncidenceToBase a f '' ((centerIdeal a f).support : Set (imageIncidence a f)) =
      (centerProjectionIdeal f).support := by
  rw [centerIdeal, support_comap]
  change imageIncidenceToBase a f '' (imageIncidenceToBase a f ⁻¹' ((centerBaseIdeal f).support : Set A)) = _
  rw [Set.image_preimage_eq_inter_range, imageIncidence_range_eq_support,
    centerProjectionIdeal_eq, support_sup]
  rfl

theorem center_projection_range :
    Set.range ((centerIdeal a f).subschemeι ≫ imageIncidenceToBase a f) =
      (centerProjectionIdeal f).support := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_subschemeι, image_center_projection]

private theorem preconnected_of_closed_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : IsClosedMap g) {s : Set X} (hs : IsClosed s)
    (hf : ∀ y ∈ g '' s, _root_.IsPreconnected (g ⁻¹' {y}))
    (he : g ⁻¹' (g '' s) ⊆ s) (hc : _root_.IsPreconnected (g '' s)) :
    _root_.IsPreconnected s := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hs]
  intro u v hu hv huv hd
  have h (x : X) (hx : x ∈ s) : g ⁻¹' {g x} ⊆ u ∨ g ⁻¹' {g x} ⊆ v := by
    have he' : g ⁻¹' {g x} ⊆ s := fun z hz ↦ he ⟨x, hx, (show g z = g x from hz).symm⟩
    have hpre := hf _ ⟨x,hx,rfl⟩
    by_contra! hn
    obtain ⟨z,hz,hzu⟩ := Set.not_subset.mp hn.1
    obtain ⟨w,hw,hwv⟩ := Set.not_subset.mp hn.2
    obtain ⟨t, _, htu, htv⟩ := isPreconnected_closed_iff.mp hpre u v hu hv
      (he'.trans huv) ⟨w,hw,(huv (he' hw)).resolve_right hwv⟩
      ⟨z,hz,(huv (he' hz)).resolve_left hzu⟩
    exact Set.disjoint_left.mp hd htu htv
  have hdis : Disjoint (g '' (s ∩ u)) (g '' (s ∩ v)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,⟨hx,hxu⟩,rfl⟩ ⟨y,⟨_,hyv⟩,hy⟩
    exact (h x hx).elim (fun f ↦ Set.disjoint_left.mp hd (f hy) hyv)
      (fun f ↦ Set.disjoint_left.mp hd hxu (f rfl))
  have hsub : g '' s ⊆ g '' (s ∩ u) ∪ g '' (s ∩ v) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (huv hx).elim (fun h ↦ .inl ⟨x,⟨hx,h⟩,rfl⟩) (fun h ↦ .inr ⟨x,⟨hx,h⟩,rfl⟩)
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hg _ hs)).mp hc _ _
    (hg _ (hs.inter hu)) (hg _ (hs.inter hv)) hsub hdis with h₁ | h₂
  · exact .inl fun x hx ↦ (huv hx).resolve_right fun h ↦
      Set.disjoint_left.mp hdis (h₁ ⟨x,hx,rfl⟩) ⟨x,⟨hx,h⟩,rfl⟩
  · exact .inr fun x hx ↦ (huv hx).resolve_left fun h ↦
      Set.disjoint_left.mp hdis ⟨x,⟨hx,h⟩,rfl⟩ (h₂ ⟨x,hx,rfl⟩)

/-- The connectedness sought for primeness is equivalent to connectedness of the
four-equation locus in the base. The reduction does not require transversality. -/
theorem center_connected_iff_projection :
    ConnectedSpace (centerIdeal a f).subscheme ↔
      _root_.IsConnected ((centerProjectionIdeal f).support : Set A) := by
  constructor
  · intro h
    rw [← center_projection_range a f]
    exact isConnected_range (Scheme.Hom.continuous _)
  intro hc
  rw [← image_center_projection a f] at hc
  let I := centerIdeal a f
  let g := imageIncidenceToBase a f
  have : IsProper g := imageIncidenceToBase_proper a f
  have he : g ⁻¹' (g '' (I.support : Set (imageIncidence a f))) ⊆ I.support := by
    rw [show I.support = _ from (centerBaseIdeal f).support_comap g]
    exact Set.preimage_mono (Set.image_preimage_subset g ((centerBaseIdeal f).support : Set A))
  have h : _root_.IsConnected (I.support : Set (imageIncidence a f)) :=
    ⟨Set.image_nonempty.mp hc.1, preconnected_of_closed_map g.isClosedMap I.support.isClosed
      (fun x _ ↦ imageIncidence_preconnected_fiber a f x) he hc.2⟩
  rw [← I.range_subschemeι] at h
  have ht := h.preimage_of_isClosedMap I.subschemeι.isClosedEmbedding.injective
    I.subschemeι.isClosedEmbedding.isClosedMap (Set.Subset.refl _)
  rwa [Set.preimage_range, ← connectedSpace_iff_univ] at ht

end DKInequality.ProjectiveFourfold
