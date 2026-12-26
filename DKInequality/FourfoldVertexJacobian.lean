module

public import DKInequality.FourfoldEtaleDiagram
public import DKInequality.FourfoldFlagVertex
import all DKInequality.FourfoldFlagVertex
import all DKInequality.FourfoldSimultaneousEtale
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Both canonical maps on a neighborhood of every point above a vertex. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

variable {k R : Type} [Field k] [CommRing R] {A : Scheme} {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem rowLocal_base (α : k →+* R) (r : Fin 2 → Fin 3 → R) :
    rowChartProjection r ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)) ≫
      Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k)) =
    rowLocal α r ≫ Spec.map (CommRingCat.ofHom (C : k →+* RowModel k)) := by
  rw [← Category.assoc, (rowModel_isPullback α r).w, Category.assoc]
  apply congrArg (fun t ↦ rowLocal α r ≫ t)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun t : k →+* RowModel k ↦ Spec.map (CommRingCat.ofHom t))
  exact RingHom.ext fun t ↦ matrixCoefficientMap_C _ _ t

theorem imageLocal_base (α : k →+* R) (r : Fin 2 → Fin 3 → R) :
    imageChartProjection r ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)) ≫
      Spec.map (CommRingCat.ofHom (C : k →+* UniversalMatrixRing k)) =
    imageLocal α r ≫ Spec.map (CommRingCat.ofHom (C : k →+* RowModel k)) := by
  rw [← Category.assoc, (imageChart_isPullback α r).w, Category.assoc, imageLocal,
    Category.assoc]
  apply congrArg (fun t ↦ Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r)) ≫ t)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change algebraMap k (UniversalImageRing k) t = (universalImageChartEquivLocal k).symm (C t)
  exact ((universalImageChartEquivLocal k).eq_symm_apply).mpr (universalImageChartEquivLocal_scalar k t)

variable (a : A ⟶ Spec (.of k)) (f : SectionMatrix L)

local notation "T₀" => simultaneousIncidence a f
local notation "s₀" => simultaneousToImage a f
local notation "t₀" => simultaneousToRow a f

/-- The two projections are covered simultaneously, with a common scale ideal. -/
theorem vertex_canonical_images [IsAlgClosed k] [SmoothOfRelativeDimension 6 a]
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (y : T₀) (z : (vertexIdeal f).subscheme)
    (hz : (vertexIdeal f).subschemeι z = (s₀ ≫ imageIncidenceToBase a f) y) :
    letI : (T₀).Over (Spec (.of k)) := ⟨s₀ ≫ imageIncidenceToBase a f ≫ a⟩
    letI : (imageIncidence a f).Over (Spec (.of k)) := ⟨imageIncidenceToBase a f ≫ a⟩
    letI : (rowIncidence a f).Over (Spec (.of k)) := ⟨rowIncidenceToBase a f ≫ a⟩
    letI : (s₀).IsOver (Spec (.of k)) := ⟨rfl⟩
    letI : (t₀).IsOver (Spec (.of k)) := ⟨(pullback.condition_assoc a).symm⟩
    ∃ (T : Scheme) (m : T ⟶ T₀), y ∈ Set.range m ∧ IsOpenImmersion m ∧
      let F := Scheme.Modules.pullback m
      let E := simultaneousVertexIdeal a f
      imageSubobject (F.map (canonicalPullbackMap k t₀ 4)) =
        imageSubobject (F.map (idealAction E (forms k T₀ 4))) ∧
      imageSubobject (F.map (canonicalPullbackMap k s₀ 4)) =
        imageSubobject (F.map (idealAction (E ^ 2) (forms k T₀ 4))) := by
  let _ : (T₀).Over (Spec (.of k)) := ⟨s₀ ≫ imageIncidenceToBase a f ≫ a⟩
  let _ : (imageIncidence a f).Over (Spec (.of k)) := ⟨imageIncidenceToBase a f ≫ a⟩
  let _ : (rowIncidence a f).Over (Spec (.of k)) := ⟨rowIncidenceToBase a f ≫ a⟩
  have : (s₀).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : (t₀).IsOver (Spec (.of k)) := ⟨(pullback.condition_assoc a).symm⟩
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
  let α := incidenceBaseAlgebraMap k a V
  obtain ⟨hn', hl', u, hu, hurow, huimage, hwu⟩ := flag_diagram α r' he'
  have hE : (simultaneousVertexIdeal a f).comap m = (flagExceptionalSheaf k).comap u := by
    dsimp only [simultaneousVertexIdeal]
    rw [← comap_comp, hb, comap_comp, vertexIdeal_comap_matrixOrigin f V v hv r hr α
      (projectivePivotIndex c) (rowPivotColumn d), ← comap_comp, hwu, comap_comp]
  obtain ⟨x, hx⟩ := hm
  obtain ⟨S, w, hw', ⟨x', hx'⟩, -⟩ :=
    (pullback i j).exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  have hE' : (simultaneousVertexIdeal a f).comap (w ≫ m) =
      (flagExceptionalSheaf k).comap (w ≫ u) := by rw [comap_comp, hE, comap_comp]
  refine ⟨_, w ≫ m, ⟨x', by rw [Scheme.Hom.comp_apply, hx', hx]⟩, inferInstance, ?_, ?_⟩
  · have hh := FlagSide.row.chart k t (simultaneousVertexIdeal a f) (w ≫ m) n
      (w ≫ pullback.snd i j) (rowLocal α r') (w ≫ u) hn' inferInstance
      (by
        change n ≫ q ≫ a = _
        rw [← Category.assoc, ← hnb, Category.assoc, matrixCoefficientMap_over_base a V r']
        exact rowLocal_base α r')
      (by dsimp only [m, t, simultaneousToRow, g, q]; simp only [Category.assoc, pullback.map, pullback.lift_snd])
      (by rw [Category.assoc, hurow, Category.assoc]) hE'
    rw [FlagSide.order, pow_one] at hh
    exact hh
  · exact FlagSide.image.chart k s (simultaneousVertexIdeal a f) (w ≫ m) l
      (w ≫ pullback.fst i j) (imageLocal α r') (w ≫ u) hl' inferInstance
      (by
        change l ≫ g ≫ a = _
        rw [← Category.assoc, ← hlb, Category.assoc, matrixCoefficientMap_over_base a V r']
        exact imageLocal_base α r')
      (by dsimp only [m, s, simultaneousToImage, g, q]; simp only [Category.assoc, pullback.map, pullback.lift_fst])
      (by rw [Category.assoc, huimage, Category.assoc]) hE'

end DKInequality.ProjectiveFourfold
