module

public import DKInequality.ProductCanonicalChart
public import DKInequality.ModuleImageLocality
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! Standard smooth rectangles cover the product and detect surjectivity. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite MonoidalCategory TensorProduct
open scoped TensorProduct

public section
noncomputable section
namespace DKInequality
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X Y Z : Scheme.{u}}

private theorem rectangle_app {R : CommRingCat.{u}} (j : Spec R ⟶ Z) (p : Z ⟶ X)
    (U : X.affineOpens) (φ : Γ(X,U) ⟶ R) (h : j ≫ p = Spec.map φ ≫ U.property.fromSpec)
    (V : Z.Opens) (hp : V ≤ p ⁻¹ᵁ U.val) (hj : ⊤ ≤ j ⁻¹ᵁ V) (x : Γ(X,U)) :
    j.appLE V ⊤ hj (p.appLE U.val V hp x) = (Scheme.ΓSpecIso R).inv (φ x) := by
  have hc : ⊤ ≤ (j ≫ p) ⁻¹ᵁ U.val :=
    hj.trans ((TopologicalSpace.Opens.map j.base).map (homOfLE hp)).le
  have hn := Scheme.Hom.appLE_ΓSpecIso_hom_naturality U.property.fromSpec φ h
    U.property.fromSpec_preimage_self.ge hc
  rw [U.property.fromSpec_appLE_self, Iso.inv_hom_id, Category.id_comp] at hn
  have he : p.appLE U.val V hp ≫ j.appLE V ⊤ hj = φ ≫ (Scheme.ΓSpecIso R).inv := by
    rw [Scheme.Hom.appLE_comp_appLE, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

private theorem epi_of_open_pullbacks {A B : Z.Modules} (f : A ⟶ B)
    (h : ∀ z : Z, ∃ (D : Scheme.{u}) (j : D ⟶ Z), IsOpenImmersion j ∧
      z ∈ Set.range j ∧ Epi ((Scheme.Modules.pullback j).map f)) : Epi f := by
  choose D j hj hc he using h
  have hcov : TopologicalSpace.IsOpenCover (fun z ↦ (j z).opensRange) := by
    apply top_unique
    intro z _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨z, (j z).mem_opensRange.mpr (hc z)⟩
  have hi : IsIso (image.ι f) := by
    apply (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange j hcov _).mpr
    intro z
    let F := Scheme.Modules.pullback (j z)
    have : PreservesLimits F := (j z).preservesLimits_pullback_of_isOpenImmersion
    have hm : Mono (F.map (image.ι f)) := F.map_mono _
    have ht : Epi (F.map (factorThruImage f) ≫ F.map (image.ι f)) := by
      rw [← F.map_comp, image.fac]
      exact he z
    have he' := epi_of_epi (F.map (factorThruImage f)) (F.map (image.ι f))
    exact isIso_of_mono_of_epi _
  rw [← image.fac f]
  infer_instance

variable (k : Type u) [Field k]

private theorem smooth_affine_neighborhood (a : X ⟶ Spec (.of k)) (n : ℕ)
    [SmoothOfRelativeDimension n a] (x : X) :
    ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ _ : Algebra k Γ(X,U), Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X,U) ∧
        U.property.fromSpec ≫ a = Spec.algebraMap k Γ(X,U) := by
  obtain ⟨U, hx, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top a n x
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm
  let φ := (a.appLE ⊤ U.val le_top).hom.comp e.toRingHom
  let := φ.toAlgebra
  refine ⟨U, hx, φ.toAlgebra, ?_, U.property.fromSpec_comp_eq_SpecMap a⟩
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp
    (h.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e))

private theorem rectangle {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p q a b)
    (U : X.affineOpens) (T : Y.affineOpens) [Algebra k Γ(X,U)] [Algebra k Γ(Y,T)]
    (ha : U.property.fromSpec ≫ a = Spec.algebraMap k Γ(X,U))
    (hb : T.property.fromSpec ≫ b = Spec.algebraMap k Γ(Y,T)) :
    let V := p ⁻¹ᵁ U.val ⊓ q ⁻¹ᵁ T.val
    ∃ j : Spec (.of (Γ(X,U) ⊗[k] Γ(Y,T))) ⟶ Z, IsOpenImmersion j ∧
      (Set.range j = (V : Set Z)) ∧
      j ≫ p = Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        U.property.fromSpec ∧
      j ≫ q = Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
        T.property.fromSpec := by
  intro V
  let r := Spec.algebraMap k Γ(X,U)
  let s := Spec.algebraMap k Γ(Y,T)
  let e := pullbackSpecIso k Γ(X,U) Γ(Y,T)
  let u := U.property.fromSpec
  let t := T.property.fromSpec
  let g := pullback.map r s a b u t (𝟙 _) ((Category.comp_id _).trans ha.symm)
    ((Category.comp_id _).trans hb.symm)
  let j := e.inv ≫ g ≫ H.isoPullback.inv
  have hjp : j ≫ p = e.inv ≫ pullback.fst r s ≫ u := by
    simp [j, g, H.isoPullback_inv_fst]
  have hjq : j ≫ q = e.inv ≫ pullback.snd r s ≫ t := by
    simp [j, g, H.isoPullback_inv_snd]
  refine ⟨j, inferInstance, ?_, ?_, ?_⟩
  · have h₁ : Set.range (V.ι ≫ p) ⊆ Set.range u := by
      rw [show Set.range u = _ from U.property.range_fromSpec]
      rintro _ ⟨v, rfl⟩
      exact v.property.1
    have h₂ : Set.range (V.ι ≫ q) ⊆ Set.range t := by
      rw [show Set.range t = _ from T.property.range_fromSpec]
      rintro _ ⟨v, rfl⟩
      exact v.property.2
    let l := IsOpenImmersion.lift u (V.ι ≫ p) h₁
    let d := IsOpenImmersion.lift t (V.ι ≫ q) h₂
    have hl : l ≫ u = V.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
    have hd : d ≫ t = V.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
    have hw : l ≫ r = d ≫ s := by
      dsimp only [r,s]
      rw [← ha, ← hb, ← Category.assoc, ← Category.assoc, hl, hd, Category.assoc,
        Category.assoc, H.w]
    let i := pullback.lift l d hw ≫ e.hom
    have hi : i ≫ j = V.ι := by
      apply H.hom_ext
      · rw [Category.assoc, hjp]
        simp only [i, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc, hl]
      · rw [Category.assoc, hjq]
        simp only [i, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd_assoc, hd]
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      constructor
      · change (j ≫ p) z ∈ U.val
        rw [hjp]
        exact U.property.range_fromSpec.le ⟨_, rfl⟩
      · change (j ≫ q) z ∈ T.val
        rw [hjq]
        exact T.property.range_fromSpec.le ⟨_, rfl⟩
    · rw [← V.range_ι, ← hi]
      rintro _ ⟨z, rfl⟩
      exact ⟨i z, rfl⟩
  · rw [hjp, ← Category.assoc, pullbackSpecIso_inv_fst]
  · rw [hjq, ← Category.assoc, pullbackSpecIso_inv_snd]
    rfl

/-- For a fiber product of smooth schemes, products of top forms on
the two factors generate the canonical sheaf everywhere. -/
theorem productFormsMap_epi
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]
    (H : IsPullback p q (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (n m : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension m (Y ↘ Spec (.of k))] :
    Epi (productFormsMap k p q n m) := by
  apply epi_of_open_pullbacks
  intro z
  obtain ⟨U, hu, a, hA, hU⟩ := smooth_affine_neighborhood k (X ↘ Spec (.of k)) n (p z)
  obtain ⟨T, ht, b, hB, hT⟩ := smooth_affine_neighborhood k (Y ↘ Spec (.of k)) m (q z)
  obtain ⟨j, hj, hV, hf, hg⟩ := rectangle k H U T hU hT
  let V := p ⁻¹ᵁ U.val ⊓ q ⁻¹ᵁ T.val
  have hjV : ⊤ ≤ j ⁻¹ᵁ V := fun x _ ↦ hV.le ⟨x, rfl⟩
  have hover : j.IsOver (Spec (.of k)) := by
    constructor
    rw [← comp_over p (Spec (.of k)), ← Category.assoc, hf, Category.assoc, hU]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
  refine ⟨_, j, hj, hV.ge ⟨hu, ht⟩,
    productFormsMap_pullback_epi k p q U.val T.val n m j V inf_le_left inf_le_right hjV ?_ ?_⟩
  · exact rectangle_app j p U _ hf V inf_le_left hjV
  · exact rectangle_app j q T _ hg V inf_le_right hjV

end DKInequality
