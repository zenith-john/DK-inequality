module

public import DKInequality.FourfoldEtaleImage
public import DKInequality.FourfoldSimultaneousEtale
import all DKInequality.FourfoldVertexChart
import all DKInequality.FourfoldSimultaneousEtale

/-! The two projections of the étale chart commute with their polynomial models. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

variable {k R : Type} [Field k] [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem imageModel_flag_map (k : Type) [Field k] :
    (imageChartCoefficientMap (algebraMap k _) (rowModelEntry k)).comp
      (universalImageChartEquivLocal k).symm.toRingHom = FlagSide.image.map k := by
  apply ringHom_ext
  · intro t
    change imageChartCoefficientMap _ _ (localImageToUniversal k (C t)) = _
    rw [localImageToUniversal, eval₂Hom_C, FlagSide.map_scalar]
    change imageChartCoefficientMap _ _ (Ideal.Quotient.mk _ (C (C t))) = _
    rw [imageChartCoefficientMap, Ideal.quotientMap_mk, map_C, matrixCoefficientMap_C]
    rfl
  · intro i
    change imageChartCoefficientMap _ _ (localImageToUniversal k (X i)) = flagImageMap k (X i)
    rw [localImageToUniversal, eval₂Hom_X', flagImageMap, aeval_X]
    fin_cases i
    · change imageChartCoefficientMap _ _ (Ideal.Quotient.mk _ (C (X (0, 0)))) = flagScale k
      rw [imageChartCoefficientMap, Ideal.quotientMap_mk, map_C, matrixCoefficientMap,
        eval₂Hom_X', rowModelEntry, Matrix.cons_val_zero, Matrix.cons_val_zero, mul_one]
      rfl
    · change imageChartCoefficientMap _ _ (Ideal.Quotient.mk _ (C (X (0, 1)))) = _
      rw [imageChartCoefficientMap, Ideal.quotientMap_mk, map_C, matrixCoefficientMap,
        eval₂Hom_X', rowModelEntry, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_mul]
      rfl
    · change imageChartCoefficientMap _ _ (Ideal.Quotient.mk _ (C (X (0, 2)))) = _
      rw [imageChartCoefficientMap, Ideal.quotientMap_mk, map_C, matrixCoefficientMap,
        eval₂Hom_X', rowModelEntry, Matrix.cons_val_zero, map_mul, map_mul]
      rfl
    · change imageChartCoefficientMap _ _ (Ideal.Quotient.mk _ (X ())) = _
      rw [imageChartCoefficientMap, Ideal.quotientMap_mk, map_X]
      rfl

variable (α : k →+* R) (r : Fin 2 → Fin 3 → R)

abbrev rowLocal :=
  Spec.map (CommRingCat.ofHom (rowChartCoefficientMap α r)) ≫
    Spec.map (universalRowChartEquiv k).toCommRingCatIso.inv

abbrev imageLocal :=
  Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r)) ≫
    Spec.map (universalImageChartEquivLocal k).toCommRingCatIso.inv

private theorem diagram_lift {T I B V M I₀ B₀ S : Scheme}
    {p : I ⟶ V} {q : B ⟶ V} {φ : V ⟶ M} {i : I ⟶ I₀} {b : B ⟶ B₀}
    {g : I₀ ⟶ M} {a : B₀ ⟶ M} {s : T ⟶ I} {t : T ⟶ B} {u : S ⟶ B₀} {v : S ⟶ I₀}
    (h : IsPullback s t p q) (hi : IsPullback p i φ g) (hb : IsPullback q b φ a)
    (h₀ : IsPullback u v a g) (he : Etale φ) :
    ∃ l : T ⟶ S, Etale l ∧ t ≫ b = l ≫ u ∧ s ≫ i = l ≫ v := by
  have h' := h.flip.paste_vert hi
  rw [hb.w] at h'
  have h'' := h'.of_bot' h₀
  have heb : Etale b := MorphismProperty.of_isPullback hb he
  exact ⟨_, MorphismProperty.of_isPullback h'' heb, h''.w, (h₀.lift_snd _ _ _).symm⟩

theorem flag_diagram (he : Etale (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))) :
    let p := imageChartProjection r
    let q := rowChartProjection r
    Etale (rowLocal α r) ∧ Etale (imageLocal α r) ∧
    ∃ l : pullback p q ⟶ Spec (.of (SimultaneousChartRing k)), Etale l ∧
      pullback.snd p q ≫ rowLocal α r = l ≫ Spec.map (CommRingCat.ofHom (FlagSide.row.map k)) ∧
      pullback.fst p q ≫ imageLocal α r = l ≫ Spec.map (CommRingCat.ofHom (FlagSide.image.map k)) ∧
      (pullback.fst p q ≫ p) ≫ Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)) =
        l ≫ Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)) := by
  intro p q
  have hi := imageChart_isPullback α r
  have hb := rowModel_isPullback α r
  have h₀ := imageChart_isPullback (algebraMap k _) (rowModelEntry k)
  obtain ⟨l, hl, ht, hs⟩ := diagram_lift (IsPullback.of_hasPullback p q) hi hb h₀ he
  have : Etale (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r))) :=
    MorphismProperty.of_isPullback hi he
  refine ⟨MorphismProperty.of_isPullback hb he, inferInstance, l, hl, ht, ?_, ?_⟩
  · rw [imageLocal, ← Category.assoc, hs, Category.assoc, ← Spec.map_comp,
      ← imageModel_flag_map]
    rfl
  · rw [simultaneousMatrixMap, CommRingCat.ofHom_comp, Spec.map_comp,
      pullback.condition, Category.assoc, hb.w, ← Category.assoc _ _ (Spec.map _),
      ht, Category.assoc]

end DKInequality.ProjectiveFourfold
