module

public import DKInequality.FourfoldUniversalSimultaneous
public import DKInequality.FourfoldSimultaneousRankOne

/-! Simultaneous incidence charts as étale pullbacks of affine four-space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

private theorem etale_of_two_pullbacks {T I R V M I₀ R₀ S : Scheme}
    {p : I ⟶ V} {q : R ⟶ V} {φ : V ⟶ M} {i : I ⟶ I₀} {r : R ⟶ R₀}
    {g : I₀ ⟶ M} {b : R₀ ⟶ M} {s : T ⟶ I} {t : T ⟶ R} {u : S ⟶ R₀} {v : S ⟶ I₀}
    (h : IsPullback s t p q) (hi : IsPullback p i φ g) (hr : IsPullback q r φ b)
    (h₀ : IsPullback u v b g) (he : Etale φ) :
    ∃ l : T ⟶ S, Etale l ∧ (s ≫ p) ≫ φ = l ≫ u ≫ b := by
  have h' := h.flip.paste_vert hi
  rw [hr.w] at h'
  have h'' := h'.of_bot' h₀
  have her : Etale r := MorphismProperty.of_isPullback hr he
  refine ⟨_, MorphismProperty.of_isPullback h'' her, ?_⟩
  rw [h.w, Category.assoc, hr.w, ← Category.assoc _ u, ← h''.w, Category.assoc]

private theorem rowModel_isPullback {R : Type} [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (RowChartQuotient r))))
      (Spec.map (CommRingCat.ofHom (rowChartCoefficientMap α r)) ≫
        Spec.map (universalRowChartEquiv k).toCommRingCatIso.inv)
      (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (matrixCoefficientMap (algebraMap k _) (rowModelEntry k)))) := by
  let e := (universalRowChartEquiv k).toCommRingCatIso
  let π := Spec.map (CommRingCat.ofHom (algebraMap (UniversalMatrixRing k) (UniversalRowRing k)))
  let π' := Spec.map (CommRingCat.ofHom (matrixCoefficientMap (algebraMap k _) (rowModelEntry k)))
  have ht : IsPullback π (Spec.map e.inv) (𝟙 _) π' := by
    apply IsPullback.of_vert_isIso
    constructor
    rw [Category.comp_id]
    have he : π' = Spec.map e.hom ≫ π := by
      dsimp only [π', π]
      rw [← universalRowChartEquiv_matrix, CommRingCat.ofHom_comp, Spec.map_comp]
      rfl
    rw [he, ← Category.assoc, ← Spec.map_comp, e.hom_inv_id, Spec.map_id, Category.id_comp]
  simpa only [Category.comp_id] using (rowChart_isPullback α r).paste_vert ht

abbrev simultaneousMatrixMap (k : Type) [Field k] :
    UniversalMatrixRing k →+* SimultaneousChartRing k :=
  (algebraMap (RowModel k) (SimultaneousChartRing k)).comp
    (matrixCoefficientMap (algebraMap k _) (rowModelEntry k))

theorem simultaneousMatrixMap_smooth (k : Type) [Field k] :
    SmoothOfRelativeDimension 4
      (Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)) ≫
        Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k))) := by
  have hc : (matrixCoefficientMap (algebraMap k _) (rowModelEntry k)).comp C =
      algebraMap k (RowModel k) := RingHom.ext (matrixCoefficientMap_C _ _)
  rw [simultaneousMatrixMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
  exact simultaneousChart_smooth k

abbrev imageChartProjection {R : Type} [CommRing R] (r : Fin 2 → Fin 3 → R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (ImageChartQuotient r)))

abbrev rowChartProjection {R : Type} [CommRing R] (r : Fin 2 → Fin 3 → R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (RowChartQuotient r)))

theorem exists_etale_simultaneousChart {R : Type} [CommRing R] (α : k →+* R)
    (r : Fin 2 → Fin 3 → R)
    (he : Etale (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))) :
    let p := imageChartProjection r
    let q := rowChartProjection r
    ∃ l : pullback p q ⟶ Spec (.of (SimultaneousChartRing k)),
      Etale l ∧ (pullback.fst p q ≫ p) ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)) =
        l ≫ Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)) := by
  intro p q
  rw [simultaneousMatrixMap, CommRingCat.ofHom_comp, Spec.map_comp]
  exact etale_of_two_pullbacks (IsPullback.of_hasPullback p q) (imageChart_isPullback α r)
    (rowModel_isPullback α r) (imageChart_isPullback (algebraMap k _) (rowModelEntry k)) he

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness and rank-one density for the fiber product of the two
affine incidence charts cut out by the same matrix of functions. -/
theorem smooth_dense_simultaneousChart (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V)) (i : Fin 2) (j : Fin 3)
    (hr : (f i j).app V (1 : Γ(A, V)) = r 0 0 • v)
    (he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a V) r)))) :
    let p := imageChartProjection r
    let q := rowChartProjection r
    let b := (pullback.fst p q ≫ p) ≫ V.property.fromSpec
    SmoothOfRelativeDimension 4 (b ≫ a) ∧ Dense (b ⁻¹' (matrixNonzeroOpen f : Set A)) := by
  intro p q b
  obtain ⟨l, hl, hw⟩ := exists_etale_simultaneousChart _ r he
  constructor
  · dsimp only [b]
    rw [Category.assoc, matrixCoefficientMap_over_base a V r, ← Category.assoc, hw, Category.assoc]
    have := simultaneousMatrixMap_smooth k
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 4)
      (l ≫ Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)) ≫
        Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k))))
  · apply dense_chart_of_etale f V v hv (incidenceBaseAlgebraMap k a V) r i j hr
      (simultaneousMatrixMap k) (simultaneousChartEquiv k) (pullback.fst p q ≫ p) l hl hw
    rw [simultaneousMatrixMap, RingHom.comp_apply, matrixCoefficientMap_entry]
    exact simultaneousChart_entry_ne_zero k

end DKInequality.ProjectiveFourfold
