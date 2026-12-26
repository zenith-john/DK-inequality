module

public import DKInequality.FourfoldFlagModel
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Local flag identity on the actual simultaneous incidence over a vertex. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A T : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
private theorem flagRowChart_reordered (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) (c : Fin 2) (d : Fin 3) :
    let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) (rowPivotColumn d j)
    let U := (rowIncidenceIdeal a f).subschemeι ⁻¹ᵁ (incidenceAmbientChartAt k 2 d a V).val
    ∃ l : Spec (.of (RowChartQuotient r')) ⟶ rowIncidence a f, IsOpenImmersion l ∧
      Set.range l = (U : Set (rowIncidence a f)) ∧
      rowChartProjection r' ≫ V.property.fromSpec = l ≫ rowIncidenceToBase a f := by
  intro r' U
  let r₀ (i : Fin 2) (j : Fin 3) := r i (rowPivotColumn d j)
  let σ : (Fin 2 × Fin 3 × Fin 3) ≃ (Fin 2 × Fin 3 × Fin 3) :=
    Equiv.prodCongr (projectivePivotIndex c) (Equiv.refl (Fin 3 × Fin 3))
  have hrange : Set.range (rowChartEquation r') = Set.range (rowChartEquation r₀) := by
    change Set.range (rowChartEquation r₀ ∘ σ) = _
    exact σ.surjective.range_comp _
  let P (I : Ideal (MvPolynomial (Fin 2) Γ(A, V))) :=
    ∃ l : Spec (.of (MvPolynomial (Fin 2) Γ(A, V) ⧸ I)) ⟶ rowIncidence a f, IsOpenImmersion l ∧
      Set.range l = (U : Set (rowIncidence a f)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap Γ(A, V) (MvPolynomial (Fin 2) Γ(A, V) ⧸ I))) ≫
        V.property.fromSpec = l ≫ rowIncidenceToBase a f
  change P (Ideal.span (Set.range (rowChartEquation r')))
  rw [hrange]
  let e := rowVertexChartIsoOverBase k a d f V v hv r₀ (fun i j ↦ hr i (rowPivotColumn d j))
  refine ⟨e.val.inv ≫ U.ι, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr e.val.inv.surjective, Set.image_univ, Scheme.Opens.range_ι]
  · rw [Category.assoc]
    exact (Iso.eq_inv_comp e.val).mpr e.property

set_option backward.isDefEq.respectTransparency false in
/-- On any étale matrix chart of the simultaneous incidence the
schematic strict transform is defined by the direction equations. -/
theorem flag_chart_strict_transform (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)
    [IsNoetherian (simultaneousIncidence a f)]
    (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3)
    (m : T ⟶ simultaneousIncidence a f) [IsOpenImmersion m]
    (b : T ⟶ Spec Γ(A, V)) (l : T ⟶ Spec (.of (SimultaneousChartRing k))) [Etale l]
    (hb : m ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f = b ≫ V.property.fromSpec)
    (hw : b ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap
      (incidenceBaseAlgebraMap k a V) fun i j ↦ r (ρ i) (σ j))) =
        l ≫ Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k))) :
    let I := (centerIdeal a f).comap (simultaneousToImage a f)
    let E := simultaneousVertexIdeal a f
    (strictCenterIdeal a f).comap m = (flagSpecIdeal (flagResidualIdeal k ρ σ)).comap l ∧
      I.comap m = (E * strictCenterIdeal a f).comap m := by
  intro I E
  let F := flagExceptionalSheaf k
  let J := flagSpecIdeal (flagResidualIdeal k ρ σ)
  let α := incidenceBaseAlgebraMap k a V
  have hI : I.comap m = (F * J).comap l := by
    dsimp only [I, centerIdeal]
    rw [← comap_comp, ← comap_comp, Category.assoc, hb, comap_comp,
      flagModelCenter_comap k ρ σ f V v hv r hr α, ← comap_comp, hw,
      comap_comp, flagModelCenter_factor_sheaf]
  have hE : E.comap m = F.comap l := by
    dsimp only [E, simultaneousVertexIdeal]
    rw [← comap_comp, hb, comap_comp, vertexIdeal_comap_matrixOrigin f V v hv r hr α ρ σ,
      ← comap_comp, hw, comap_comp]
  have hs : (strictCenterIdeal a f).comap m = J.comap l :=
    strictAway_of_flat_model I E m l F J hI hE (flagExceptionalOnResidual k ρ σ)
  exact ⟨hs, by rw [comap_mul, hs, hE, hI, comap_mul]⟩

set_option backward.isDefEq.respectTransparency false in
/-- At every point over the full vertex scheme both the image and the
row coordinate can be chosen independently in the flag calculation. -/
theorem exists_flag_vertex_chart_over_model [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsNoetherian (simultaneousIncidence a f)]
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (y : simultaneousIncidence a f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z =
      (simultaneousToImage a f ≫ imageIncidenceToBase a f) y) :
    ∃ (T : Scheme) (m : T ⟶ simultaneousIncidence a f)
      (l : T ⟶ Spec (.of (SimultaneousChartRing k))) (c : Fin 2) (d : Fin 3),
      y ∈ Set.range m ∧ IsOpenImmersion m ∧ Etale l ∧
      m ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a =
        l ≫ Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)) ≫
          Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k)) ∧
      (strictCenterIdeal a f).comap m = (flagSpecIdeal
        (flagResidualIdeal k (projectivePivotIndex c) (rowPivotColumn d))).comap l ∧
      ((centerIdeal a f).comap (simultaneousToImage a f)).comap m =
        (simultaneousVertexIdeal a f * strictCenterIdeal a f).comap m := by
  let p := simultaneousToImage a f ≫ imageIncidenceToBase a f
  let g := imageIncidenceToBase a f
  let q := rowIncidenceToBase a f
  let s := simultaneousToImage a f
  let t := simultaneousToRow a f
  have hw : s ≫ g = t ≫ q := pullback.condition
  obtain ⟨V, v, r, hxV, hv, hr, he⟩ := exists_etale_vertex_frame a f z
  obtain ⟨c, hc⟩ := exists_projective_coordinate a 1 ((imageIncidenceIdeal a f).subschemeι (s y))
  obtain ⟨d, hd⟩ := exists_projective_coordinate a 2 ((rowIncidenceIdeal a f).subschemeι (t y))
  let r' (i : Fin 2) (j : Fin 3) := r (projectivePivotIndex c i) (rowPivotColumn d j)
  obtain ⟨l, hl, hlr, hlb⟩ := imageChart_reordered a f V v hv r hr c d
  obtain ⟨n, hn, hnr, hnb⟩ := flagRowChart_reordered a f V v hv r hr c d
  let i := imageChartProjection r'
  let j := rowChartProjection r'
  let m := pullback.map i j g q l n V.property.fromSpec hlb hnb
  have hm : y ∈ Set.range m := by
    dsimp only [m]
    rw [Scheme.Pullback.range_map, hlr, hnr, incidenceAmbientChartAt_eq, incidenceAmbientChartAt_eq]
    rw [hz] at hxV
    have hxV' : (t ≫ q) y ∈ V.val := by rw [← hw]; exact hxV
    exact ⟨⟨hxV, hc⟩, ⟨hxV', hd⟩⟩
  have hb : m ≫ p = (pullback.fst i j ≫ i) ≫ V.property.fromSpec := by
    change m ≫ s ≫ g = _
    rw [← Category.assoc, Category.assoc (pullback.fst i j), hlb]
    dsimp only [m, s, g, q]
    rw [simultaneousToImage, pullback.map, pullback.lift_fst, Category.assoc]
  have he' := etale_matrixCoefficientMap_reindex _ _ he (projectivePivotIndex c) (rowPivotColumn d)
  have ho : IsOpenImmersion m := inferInstanceAs (IsOpenImmersion
    (pullback.map i j g q l n V.property.fromSpec hlb hnb))
  obtain ⟨u, hu, hwu⟩ := exists_etale_simultaneousChart (incidenceBaseAlgebraMap k a V) r' he'
  refine ⟨_, m, u, c, d, hm, ho, hu, ?_, flag_chart_strict_transform a f V v hv r hr
    (projectivePivotIndex c) (rowPivotColumn d) m (pullback.fst i j ≫ i) u hb hwu⟩
  change m ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a = _
  rw [← Category.assoc (simultaneousToImage a f), ← Category.assoc m]
  change (m ≫ p) ≫ a = _
  rw [hb, Category.assoc, matrixCoefficientMap_over_base a V r', ← Category.assoc, hwu,
    Category.assoc]

theorem exists_flag_vertex_chart [IsAlgClosed k] (a : A ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsNoetherian (simultaneousIncidence a f)]
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (y : simultaneousIncidence a f) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z =
      (simultaneousToImage a f ≫ imageIncidenceToBase a f) y) :
    ∃ (T : Scheme) (m : T ⟶ simultaneousIncidence a f), y ∈ Set.range m ∧ IsOpenImmersion m ∧
      ((centerIdeal a f).comap (simultaneousToImage a f)).comap m =
        (simultaneousVertexIdeal a f * strictCenterIdeal a f).comap m := by
  obtain ⟨T, m, _, _, _, hm, ho, _, _, _, hI⟩ :=
    exists_flag_vertex_chart_over_model a f y z hz
  exact ⟨T, m, hm, ho, hI⟩

end DKInequality.ProjectiveFourfold
