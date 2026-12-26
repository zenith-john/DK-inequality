module

public import DKInequality.FourfoldIncidenceComponents
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! The simultaneous incidence and the entire vertex scheme of a selected component. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A B X Y T : Scheme} {L : InvertibleSheaf A}

private theorem isClosed_preimage_of_range_subset {g : X ⟶ A}
    [IsProper g] (b : B ⟶ A) (hb : Set.range b ⊆ Set.range g) (W : A.Opens)
    (hc : IsClosedImmersion (g ⁻¹ᵁ W).ι) : IsClosedImmersion (b ⁻¹ᵁ W).ι := by
  have h : IsClosed (g ⁻¹' (W : Set A)) := by
    change IsClosed ((g ⁻¹ᵁ W) : Set X)
    simpa only [Scheme.Opens.range_ι] using (g ⁻¹ᵁ W).ι.isClosedEmbedding.isClosed_range
  have hh : b ⁻¹' (g '' (g ⁻¹' (W : Set A))) = b ⁻¹' (W : Set A) := by
    rw [Set.image_preimage_eq_inter_range, Set.preimage_inter,
      Set.preimage_eq_univ_iff.mpr hb, Set.inter_univ]
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  change IsClosed (b ⁻¹' (W : Set A))
  exact hh ▸ (g.isClosedMap _ h).preimage b.continuous

/-- Restricting both sides of a fiber product by the same base open gives
the corresponding open of the original fiber product. -/
def incidencePullbackRestrict {g : X ⟶ A} {q : Y ⟶ A} {s : T ⟶ X} {t : T ⟶ Y}
    (h : IsPullback s t g q) (W : A.Opens) :
    let U := g ⁻¹ᵁ W
    let V := q ⁻¹ᵁ W
    let P := s ⁻¹ᵁ U
    { j : P.toScheme ⟶ V.toScheme //
      j ≫ V.ι = P.ι ≫ t ∧ IsPullback (s ∣_ U) j (U.ι ≫ g) (V.ι ≫ q) } := by
  intro U V P
  have hp : P = t ⁻¹ᵁ V := by
    dsimp only [P, U, V]
    rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage]
  let j := (T.isoOfEq hp).hom ≫ t ∣_ V
  have hj : j ≫ V.ι = P.ι ≫ t := by
    dsimp only [j]
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have h₁ := (isPullback_morphismRestrict s U).paste_vert h
  have h₂ : IsPullback (𝟙 P.toScheme) j (P.ι ≫ t) V.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, hj]⟩
  exact ⟨j, hj, by simpa only [Category.id_comp] using h₂.paste_horiz h₁⟩

/-- If a base change lands in the chosen open, the original fiber product
also computes the fiber product of the restricted source with that base. -/
private def restrictPullbackOverOpen {g : X ⟶ A} {b : B ⟶ A} {s : T ⟶ X} {t : T ⟶ B}
    (h : IsPullback s t g b) (W : A.Opens) (hb : ∀ z : B, b z ∈ W) :
    T ≅ pullback ((g ⁻¹ᵁ W).ι ≫ g) b := by
  let U := g ⁻¹ᵁ W
  have hs : Set.range s ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change g (s y) ∈ W
    rw [← Scheme.Hom.comp_apply, h.w]
    exact hb (t y)
  let i := IsOpenImmersion.lift U.ι s hs
  have h₁ : IsPullback i (𝟙 _) U.ι s :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp]; exact IsOpenImmersion.lift_fac ..⟩
  exact (h₁.paste_vert h).isoPullback

variable (a : A ⟶ Spec (.of k)) (f : SectionMatrix L) (W : A.Opens)

/-- The simultaneous incidence for the selected components is the
restriction of the original simultaneous incidence to those components. -/
def simultaneousIncidenceComponentIso :
    let U := imageIncidenceToBase a f ⁻¹ᵁ W
    let V := rowIncidenceToBase a f ⁻¹ᵁ W
    (simultaneousToImage a f ⁻¹ᵁ U).toScheme ≅
      pullback (U.ι ≫ imageIncidenceToBase a f) (V.ι ≫ rowIncidenceToBase a f) :=
  (incidencePullbackRestrict (IsPullback.of_hasPullback
    (imageIncidenceToBase a f) (rowIncidenceToBase a f)) W).property.2.isoPullback

/-- All vertices retained by the component, with their scheme structure. -/
abbrev componentVertices := (vertexIdeal f).subschemeι ⁻¹ᵁ W

abbrev componentVerticesToBase : (componentVertices f W).toScheme ⟶ A :=
  (componentVertices f W).ι ≫ (vertexIdeal f).subschemeι

theorem componentVertices_le_ker : vertexIdeal f ≤ (componentVerticesToBase f W).ker :=
  (le_of_eq (vertexIdeal f).ker_subschemeι.symm).trans (Scheme.Hom.le_ker_comp _ _)

theorem IncidenceComponent.vertices_closed {a : A ⟶ Spec (.of k)} {f : SectionMatrix L}
    {W : A.Opens} (h : IncidenceComponent a f W) : IsClosedImmersion (componentVertices f W).ι := by
  have := imageIncidenceToBase_proper a f
  refine isClosed_preimage_of_range_subset _ ?_ W h.image_closed
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := (imageIncidence_vertex_connected a f z).nonempty
  exact ⟨x, hx⟩

theorem IncidenceComponent.vertices_finite_reduced {a : A ⟶ Spec (.of k)} {f : SectionMatrix L}
    {W : A.Opens} (h : IncidenceComponent a f W)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)] :
    IsFinite (componentVerticesToBase f W ≫ a) ∧ IsReduced (componentVertices f W).toScheme := by
  have := h.vertices_closed
  unfold componentVerticesToBase
  rw [Category.assoc]
  exact ⟨inferInstance, isReduced_of_isOpenImmersion (componentVertices f W).ι⟩

/-- All exceptional fibers of the image component, over the entire retained
vertex subscheme, form a trivial projective-space product. -/
def imageIncidence_over_componentVertices :
    let b := componentVerticesToBase f W
    let g := imageIncidenceToBase a f
    projectiveSpaceProduct (b ≫ a) 1 ≅ pullback ((g ⁻¹ᵁ W).ι ≫ g) b :=
  restrictPullbackOverOpen
    (imageIncidenceVertex_cartesian a _ f (componentVertices_le_ker f W)) W
    (fun z ↦ z.property)

/-- All exceptional fibers of the row component, over the entire retained
vertex subscheme, form a trivial projective-space product. -/
def rowIncidence_over_componentVertices :
    let b := componentVerticesToBase f W
    let g := rowIncidenceToBase a f
    projectiveSpaceProduct (b ≫ a) 2 ≅ pullback ((g ⁻¹ᵁ W).ι ≫ g) b :=
  restrictPullbackOverOpen
    (rowIncidenceVertex_cartesian a _ f (componentVertices_le_ker f W)) W
    (fun z ↦ z.property)

/-- The simultaneous incidence over the selected vertices keeps the full
product of the two exceptional projective spaces at every vertex. -/
def simultaneousIncidence_over_componentVertices :
    let b := componentVerticesToBase f W
    let p := simultaneousToRow a f ≫ rowIncidenceToBase a f
    pullback (incidenceBaseProjection (b ≫ a) 1) (incidenceBaseProjection (b ≫ a) 2) ≅
      pullback ((p ⁻¹ᵁ W).ι ≫ p) b := by
  intro b p
  exact simultaneousIncidenceVertexIso a b f (componentVertices_le_ker f W) ≪≫
    restrictPullbackOverOpen (IsPullback.of_hasPullback p b) W (fun z ↦ z.property)

end DKInequality.ProjectiveFourfold
