module

public import DKInequality.FourfoldIncidenceDense
public import DKInequality.FourfoldVertexFiber
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Connected components through a vertex of the determinantal construction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A X Y : Scheme} {L : InvertibleSheaf A}

/-- The fiber over each point of the full zero scheme is a projective line.
In particular it is connected and nonempty, even before transversality. -/
theorem imageIncidence_vertex_connected (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (z : (vertexIdeal f).subscheme) :
    _root_.IsConnected (imageIncidenceToBase a f ⁻¹' {(vertexIdeal f).subschemeι z}) := by
  let I := vertexIdeal f
  let b := I.subscheme.fromSpecResidueField z ≫ I.subschemeι
  have hb : vertexIdeal f ≤ b.ker :=
    (le_of_eq I.ker_subschemeι.symm).trans (Scheme.Hom.le_ker_comp _ _)
  have hr : Set.range b = {I.subschemeι z} := by
    dsimp only [b]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.range_fromSpecResidueField, Set.image_singleton]
  have : IsIntegral (projectiveSpaceProduct (b ≫ a) 1) :=
    projectiveSpaceProduct_integral (b ≫ a) 1
  have h := isConnected_range (imageIncidenceVertexLift a b f hb).continuous
  rw [Scheme.Pullback.range_fst_of_isPullback (imageIncidenceVertex_cartesian a b f hb), hr] at h
  exact h

/-- Every fiber of the image resolution is preconnected. Away from the
vertices this uses the rank-one isomorphism and injectivity of the closed
immersion of the determinantal scheme. -/
theorem imageIncidence_preconnected_fiber (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (y : A) : _root_.IsPreconnected (imageIncidenceToBase a f ⁻¹' {y}) := by
  by_cases hy : y ∈ Set.range (vertexIdeal f).subschemeι
  · obtain ⟨z, rfl⟩ := hy
    exact (imageIncidence_vertex_connected a f z).isPreconnected
  rw [(vertexIdeal f).range_subschemeι] at hy
  have hn : y ∈ matrixNonzeroOpen f := by
    rw [matrixNonzeroOpen_eq_vertex_support_compl]
    exact hy
  let U := imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
  let e := imageIncidenceRankOneIso k a f
  have hi : Function.Injective (U.ι ≫ imageIncidenceToBase a f) := by
    rw [← imageIncidenceRankOneIso_over_base k a f]
    exact (determinantalIdeal f).subschemeι.isClosedEmbedding.injective.comp
      ((rankOneLocus f).ι.isOpenEmbedding.injective.comp e.hom.homeomorph.injective)
  apply Set.Subsingleton.isPreconnected
  intro x hx w hw
  change imageIncidenceToBase a f x = y at hx
  change imageIncidenceToBase a f w = y at hw
  have hxU : imageIncidenceToBase a f x ∈ matrixNonzeroOpen f := hx.symm ▸ hn
  have hwU : imageIncidenceToBase a f w ∈ matrixNonzeroOpen f := hw.symm ▸ hn
  have he : (⟨x, hxU⟩ : U.toScheme) = ⟨w, hwU⟩ :=
    hi (hx.trans hw.symm)
  exact congrArg U.ι he

/-- A clopen component on the image resolution is the full inverse image
of a base open. In particular no exceptional fiber is split. -/
theorem imageIncidence_clopen_base (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (U : (imageIncidence a f).Opens) (hU : IsClosed (U : Set (imageIncidence a f))) :
    ∃ W : A.Opens, imageIncidenceToBase a f ⁻¹ᵁ W = U := by
  let g := imageIncidenceToBase a f
  have : IsProper g := imageIncidenceToBase_proper a f
  let W : A.Opens :=
    ⟨(g '' (U : Set (imageIncidence a f))ᶜ)ᶜ, (g.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨W, ?_⟩
  ext x
  change g x ∉ g '' (U : Set (imageIncidence a f))ᶜ ↔ x ∈ U
  constructor
  · intro hx
    exact Classical.byContradiction fun h ↦ hx ⟨x, h, rfl⟩
  · rintro hx ⟨y, hy, he⟩
    exact hy ((imageIncidence_preconnected_fiber a f (g x)).subset_isClopen
      ⟨hU, U.isOpen⟩ ⟨x, rfl, hx⟩ he)

private theorem range_eq_of_common_dense_open {T : Scheme} (g : X ⟶ A) (q : Y ⟶ A)
    [IsProper g] [IsProper q] (l : T ⟶ X) (r : T ⟶ Y)
    (hl : DenseRange l) (hr : DenseRange r) (h : l ≫ g = r ≫ q) :
    Set.range g = Set.range q := by
  have hcl {Z : Scheme} (s : Z ⟶ A) [IsProper s] (t : T ⟶ Z) (ht : DenseRange t) :
      Set.range s = closure (Set.range (t ≫ s)) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.Subset.antisymm (s.continuous.range_subset_closure_image_dense ht)
      (closure_minimal (Set.image_subset_range _ _) s.isClosedMap.isClosed_range)
  rw [hcl g l hl, hcl q r hr, h]

/-- Base restriction of any common dense open gives a common dense open
of the restricted schemes, with the same commutative triangle over the base. -/
theorem restrict_common_dense_open {T : Scheme} (g : X ⟶ A) (q : Y ⟶ A)
    (l : T ⟶ X) (r : T ⟶ Y) [IsOpenImmersion l] [IsOpenImmersion r]
    (hl : DenseRange l) (hr : DenseRange r) (h : l ≫ g = r ≫ q) (W : A.Opens) :
    let U := g ⁻¹ᵁ W
    let V := q ⁻¹ᵁ W
    let D := l ⁻¹ᵁ U
    ∃ (i : D.toScheme ⟶ U.toScheme) (j : D.toScheme ⟶ V.toScheme),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ U.ι = D.ι ≫ l ∧ j ≫ V.ι = D.ι ≫ r ∧ i ≫ U.ι ≫ g = j ≫ V.ι ≫ q := by
  intro U V D
  have hD : D = r ⁻¹ᵁ V := by
    dsimp only [D, U, V]
    rw [← Scheme.Hom.comp_preimage, h, Scheme.Hom.comp_preimage]
  let i := l ∣_ U
  let j := (T.isoOfEq hD).hom ≫ r ∣_ V
  have hres {Z : Scheme} (s : T ⟶ Z) [IsOpenImmersion s] (hs : DenseRange s) (O : Z.Opens) :
      IsOpenImmersion (s ∣_ O) ∧ DenseRange (s ∣_ O) := by
    have hp := isPullback_morphismRestrict s O
    refine ⟨MorphismProperty.of_isPullback hp.flip (inferInstance : IsOpenImmersion s), ?_⟩
    change Dense (Set.range (s ∣_ O))
    rw [Scheme.Pullback.range_fst_of_isPullback hp]
    exact (show Dense (Set.range s) from hs).preimage O.ι.isOpenEmbedding.isOpenMap
  obtain ⟨hil, hid⟩ := hres l hl U
  obtain ⟨hjr, hjd⟩ := hres r hr V
  have hi : i ≫ U.ι = D.ι ≫ l := morphismRestrict_ι _ _
  have hj : j ≫ V.ι = D.ι ≫ r := by
    dsimp only [j]
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hdj : DenseRange j := by
    change Dense (Set.range ((T.isoOfEq hD).hom ≫ r ∣_ V))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr (T.isoOfEq hD).hom.surjective, Set.image_univ]
    exact hjd
  refine ⟨i, j, hil, inferInstanceAs (IsOpenImmersion ((T.isoOfEq hD).hom ≫ r ∣_ V)),
    hid, hdj, hi, hj, ?_⟩
  rw [← Category.assoc, hi, ← Category.assoc j, hj, Category.assoc, Category.assoc, h]

private theorem closed_preimage_of_range_eq (g : X ⟶ A) (q : Y ⟶ A)
    [IsProper g] (he : Set.range g = Set.range q) (W : A.Opens)
    (hc : IsClosed (g ⁻¹' (W : Set A))) : IsClosed (q ⁻¹' (W : Set A)) := by
  have hh : q ⁻¹' (g '' (g ⁻¹' (W : Set A))) = q ⁻¹' (W : Set A) := by
    rw [Set.image_preimage_eq_inter_range, he, Set.preimage_inter, Set.preimage_range,
      Set.inter_univ]
  exact hh ▸ (g.isClosedMap _ hc).preimage q.continuous

/-- Both full incidence schemes have the same closed image. -/
theorem incidence_range_eq [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)] :
    Set.range (imageIncidenceToBase a f) = Set.range (rowIncidenceToBase a f) := by
  have := imageIncidenceToBase_proper a f
  have := rowIncidenceToBase_proper a f
  obtain ⟨hi, hr⟩ := dense_incidence_rankOne a f
  let U := imageIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
  let V := rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
  let e := incidenceRankOneIso k a f
  apply range_eq_of_common_dense_open _ _ U.ι (e.hom ≫ V.ι) _ _
    (by rw [Category.assoc]; exact (incidenceRankOneIso_over_base k a f).symm)
  · change Dense (Set.range U.ι)
    rw [Scheme.Opens.range_ι]
    exact hi
  · change Dense (Set.range (e.hom ≫ V.ι))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, Scheme.Opens.range_ι]
    exact hr

/-- On every base open the two restricted incidence schemes share a dense
open, with both immersions compatible with the maps to the original base. -/
theorem incidence_common_dense_open [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (W : A.Opens) :
    let g := imageIncidenceToBase a f
    let q := rowIncidenceToBase a f
    let U := g ⁻¹ᵁ W
    let V := q ⁻¹ᵁ W
    let R := g ⁻¹ᵁ matrixNonzeroOpen f
    let D := R.ι ⁻¹ᵁ U
    ∃ (i : D.toScheme ⟶ U.toScheme) (j : D.toScheme ⟶ V.toScheme),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ U.ι = D.ι ≫ R.ι ∧
      j ≫ V.ι = D.ι ≫ (incidenceRankOneIso k a f).hom ≫ (q ⁻¹ᵁ matrixNonzeroOpen f).ι ∧
      i ≫ U.ι ≫ g = j ≫ V.ι ≫ q := by
  obtain ⟨hi, hr⟩ := dense_incidence_rankOne a f
  let S := rowIncidenceToBase a f ⁻¹ᵁ matrixNonzeroOpen f
  let e := incidenceRankOneIso k a f
  intro g q U V R D
  refine restrict_common_dense_open g q R.ι (e.hom ≫ S.ι) ?_ ?_ ?_ W
  · change Dense (Set.range R.ι)
    rw [Scheme.Opens.range_ι]
    exact hi
  · change Dense (Set.range (e.hom ≫ S.ι))
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, Scheme.Opens.range_ι]
    exact hr
  · rw [Category.assoc]
    exact (incidenceRankOneIso_over_base k a f).symm

private theorem connected_of_common_dense_open {T : Scheme} [IsIntegral X]
    (l : T ⟶ X) (r : T ⟶ Y) [IsOpenImmersion l] (hl : DenseRange l) (hr : DenseRange r) :
    ConnectedSpace Y := by
  obtain ⟨_, t, _⟩ := (show Dense (Set.range l) from hl).nonempty
  have : Nonempty T := ⟨t⟩
  have : IrreducibleSpace T := l.isOpenEmbedding.irreducibleSpace
  rw [connectedSpace_iff_univ, ← hr.closure_range]
  exact (isConnected_range r.continuous).closure

/-- A base open selects whole, smooth integral projective components on
both sides. The equations remain unchanged on this open. -/
structure IncidenceComponent (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (W : A.Opens) : Prop where
  image_closed : IsClosedImmersion (imageIncidenceToBase a f ⁻¹ᵁ W).ι
  row_closed : IsClosedImmersion (rowIncidenceToBase a f ⁻¹ᵁ W).ι
  image_integral : IsIntegral (imageIncidenceToBase a f ⁻¹ᵁ W).toScheme
  row_integral : IsIntegral (rowIncidenceToBase a f ⁻¹ᵁ W).toScheme
  image_smooth : SmoothOfRelativeDimension 4
    ((imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a)
  row_smooth : SmoothOfRelativeDimension 4
    ((rowIncidenceToBase a f ⁻¹ᵁ W).ι ≫ rowIncidenceToBase a f ≫ a)
  image_projective : @Scheme.IsProjectiveOver k _ (imageIncidenceToBase a f ⁻¹ᵁ W).toScheme
    ⟨(imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a⟩
  row_projective : @Scheme.IsProjectiveOver k _ (rowIncidenceToBase a f ⁻¹ᵁ W).toScheme
    ⟨(rowIncidenceToBase a f ⁻¹ᵁ W).ι ≫ rowIncidenceToBase a f ≫ a⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two components through any specified vertex are selected by the
same base open. It contains precisely those vertices lying on these
components and retains the full fibers over every one of them. -/
theorem HasDualEntryDerivations.exists_incidence_component
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a]
    (ha : @Scheme.IsProjectiveOver ℂ _ A ⟨a⟩) {f : SectionMatrix L}
    (h : HasDualEntryDerivations f) (z : (vertexIdeal f).subscheme) :
    ∃ W : A.Opens, (vertexIdeal f).subschemeι z ∈ W ∧ IncidenceComponent a f W := by
  let _ : A.Over (Spec (.of ℂ)) := ⟨a⟩
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  obtain ⟨hfin, hred⟩ := (transverseVertices_iff_finite_reduced a f).mp (h.transverseVertices a)
  obtain ⟨hi, hr⟩ := h.smooth_incidence a
  obtain ⟨hpi, hpr⟩ := incidences_projective a f ha
  let g := imageIncidenceToBase a f
  let q := rowIncidenceToBase a f
  have : IsProper g := imageIncidenceToBase_proper a f
  have : Smooth (g ≫ a) := SmoothOfRelativeDimension.smooth 4 _
  have : IsLocallyNoetherian (imageIncidence a f) :=
    LocallyOfFiniteType.isLocallyNoetherian (g ≫ a)
  obtain ⟨x, hx⟩ := (imageIncidence_vertex_connected a f z).nonempty
  change g x = (vertexIdeal f).subschemeι z at hx
  let C := (imageIncidence a f).connectedComponentOpen x
  have hc : IsClosed (C : Set (imageIncidence a f)) := by
    rw [Scheme.coe_connectedComponentOpen]
    exact isClosed_connectedComponent
  obtain ⟨W, hW⟩ := imageIncidence_clopen_base a f C hc
  let U := g ⁻¹ᵁ W
  let V := q ⁻¹ᵁ W
  have hU : U = C := hW
  have hz : (vertexIdeal f).subschemeι z ∈ W := by
    rw [← hx]
    change x ∈ U
    change x ∈ (U : Set (imageIncidence a f))
    rw [hU, Scheme.coe_connectedComponentOpen]
    exact mem_connectedComponent
  have hclosed : IsClosed (g ⁻¹' (W : Set A)) := by
    change IsClosed (U : Set (imageIncidence a f))
    rw [hU]
    exact hc
  have hV : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact closed_preimage_of_range_eq g q (incidence_range_eq a f) W hclosed)
  have hUI : IsClosedImmersion U.ι := by
    rw [hU]
    exact Scheme.isClosedImmersion_connectedComponentOpen_ι _ _
  have hC := smooth_projective_fourfold_component (g ≫ a) hpi x
  change SmoothOfRelativeDimension 4 (C.ι ≫ g ≫ a) ∧ IsIntegral C.toScheme ∧
    @Scheme.IsProjectiveOver ℂ _ C.toScheme ⟨C.ι ≫ g ≫ a⟩ at hC
  rw [← hU] at hC
  obtain ⟨hu, hui, hup⟩ := hC
  have hv : SmoothOfRelativeDimension 4 (V.ι ≫ q ≫ a) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 4) (V.ι ≫ q ≫ a))
  obtain ⟨i, j, hil, hjr, hid, hjd, _⟩ := incidence_common_dense_open a f W
  have hvi := (integral_iff_connected_of_smooth_fourfold (V.ι ≫ q ≫ a)).mpr
    (connected_of_common_dense_open i j hid hjd)
  refine ⟨W, hz, hUI, hV, hui, hvi, hu, hv, hup, ?_⟩
  let _ : (rowIncidence a f).Over (Spec (.of ℂ)) := ⟨q ≫ a⟩
  let _ : V.toScheme.Over (Spec (.of ℂ)) := ⟨V.ι ≫ q ≫ a⟩
  have : V.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ V.ι

end DKInequality.ProjectiveFourfold
