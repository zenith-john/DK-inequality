module

public import DKInequality.ProductCanonicalFormula
public import DKInequality.ThreefoldSurfaceEulerRestriction
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import all DKInequality.ManuscriptStatements
import all DKInequality.ThreefoldSurfaceEulerRestriction

/-! Triviality of the canonical line of the ambient abelian variety, and
nonvanishing for the canonical twist of the surface linear system. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry CartesianMonoidalCategory MonObj

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Group

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]

/-- Translation by the second coordinate changes the first projection to
multiplication while fixing the second projection. -/
private theorem translated_product :
    IsPullback ((TauCeti.leftTranslationProd (𝟙 G)).hom ≫ fst G G).left
      (snd G G).left G.hom G.hom := by
  let t := TauCeti.leftTranslationProd (𝟙 G)
  have h : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback _ _
  refine h.of_iso' ((Over.forget _).mapIso t) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    rfl
  · rw [Iso.refl_hom, Category.comp_id]
    change (TauCeti.leftTranslationProd (𝟙 G)).hom.left ≫ (snd G G).left = _
    rw [← Over.comp_left, TauCeti.leftTranslationProd_hom_snd]

/-- Equal pullbacks by projection and translated projection force a line
to be trivial, by restricting to the identity section of the first factor. -/
private theorem trivial_of_translation (L : LineBundleClass G.left)
    (h : LineBundleClass.pullback (fst G G).left L =
      LineBundleClass.pullback ((TauCeti.leftTranslationProd (𝟙 G)).hom ≫ fst G G).left L) :
    L = 1 := by
  let s : G ⟶ G ⊗ G := lift 1 (𝟙 G)
  have h₁ : s ≫ fst G G = 1 := by simp [s]
  have h₂ : s ≫ (TauCeti.leftTranslationProd (𝟙 G)).hom ≫ fst G G = 𝟙 G := by
    rw [← Category.assoc, TauCeti.lift_comp_leftTranslationProd_hom]
    simp
  have e := congrArg (LineBundleClass.pullback s.left) h
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, ← Over.comp_left,
    ← Over.comp_left, h₁, h₂, Over.id_left, LineBundleClass.pullback_id] at e
  rw [← e, Hom.one_def, Over.comp_left, Over.toUnit_left, ← LineBundleClass.pullback_comp]
  have he : LineBundleClass.pullback η[G].left L = 1 :=
    Subsingleton.elim (α := LineBundleClass (Spec (.of k))) _ _
  rw [he, LineBundleClass.pullback_one]

/-- Evaluate the canonical product formula in two systems of product
coordinates. Cancellation gives translation invariance of the first factor. -/
theorem canonical_class_of_group [IsIntegral (G ⊗ G).left] (n : ℕ)
    [SmoothOfRelativeDimension n G.hom] (L : InvertibleSheaf G.left)
    (hL : letI : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
          L.obj = forms k G.left n) :
    LineBundleClass.mk L = 1 := by
  let _ : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
  let _ : (G ⊗ G).left.Over (Spec (.of k)) := ⟨(G ⊗ G).hom⟩
  have : SmoothOfRelativeDimension n (G.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension n G.hom)
  have : SmoothOfRelativeDimension (n+n) ((G ⊗ G).left ↘ Spec (.of k)) := by
    change SmoothOfRelativeDimension (n+n) (pullback.fst G.hom G.hom ≫ G.hom)
    infer_instance
  let N := CanonicalPicard.bundle k (n+n) (G ⊗ G).left
  have h (p : G ⊗ G ⟶ G) (hp : IsPullback p.left (snd G G).left G.hom G.hom) :
      LineBundleClass.mk N = LineBundleClass.pullback p.left (LineBundleClass.mk L) *
        LineBundleClass.pullback (snd G G).left (LineBundleClass.mk L) := by
    have : p.left.IsOver (Spec (.of k)) := ⟨p.w⟩
    have : (snd G G).left.IsOver (Spec (.of k)) := ⟨(snd G G).w⟩
    exact canonical_product_formula k p.left (snd G G).left hp n n L L N hL hL
      (CanonicalPicard.bundle_obj k (n+n) _)
  exact trivial_of_translation G _ (mul_right_cancel
    ((h (fst G G) (IsPullback.of_hasPullback _ _)).symm.trans
      (h _ (translated_product G))))

end Group

/-- The top exterior power of differential forms on an abelian variety is trivial. -/
theorem abelianVariety_canonical_class {k : Type u} [Field k] (A : AbelianVariety k)
    (n : ℕ) [SmoothOfRelativeDimension n A.toOver.hom] (L : InvertibleSheaf A.toScheme)
    (hL : letI : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
          L.obj = forms k A.toScheme n) :
    LineBundleClass.mk L = 1 := by
  have : IsIntegral (A.toOver ⊗ A.toOver).left := by
    rw [← AbelianVariety.prod_toOver]
    exact AbelianVariety.isIntegral _
  exact canonical_class_of_group A.toOver n L hL

/-- The actual ambient threefold has trivial canonical class. -/
theorem threefoldAbelian_canonical_class :
    LineBundleClass.mk SurfaceEuler.abelian.canonicalLineBundle = 1 :=
  abelianVariety_canonical_class threefoldAbelianBase 3
    SurfaceEuler.abelian.canonicalLineBundle SurfaceEuler.abelian.canonicalLineBundle_obj

/-- A trivialization of the top exterior power of relative differentials on E³. -/
def threefoldAbelian_canonical_iso :
    SurfaceEuler.abelian.canonicalLineBundle.obj ≅ 𝟙_ threefoldAbelianBase.toScheme.Modules :=
  (LineBundleClass.mk_eq_one_iff.mp threefoldAbelian_canonical_class).some

/-- Tensoring the surface line by the canonical bundle preserves it. -/
def threefoldAbelian_canonical_tensor_iso :
    (SurfaceEuler.abelian.canonicalLineBundle.tensorProduct threefoldSurfaceLine).obj ≅
      threefoldSurfaceLine.obj :=
  SurfaceEuler.abelian.canonicalLineBundle.tensorProductObjIso threefoldSurfaceLine ≪≫
    (tensorRight threefoldSurfaceLine.obj).mapIso threefoldAbelian_canonical_iso ≪≫
      λ_ threefoldSurfaceLine.obj

/-- The adjoint linear system on the abelian threefold is globally generated. -/
theorem threefoldAbelian_canonical_tensor_globallyGenerated :
    (SurfaceEuler.abelian.canonicalLineBundle.tensorProduct threefoldSurfaceLine).IsGloballyGenerated :=
  (InvertibleSheaf.isGloballyGenerated_iff_of_iso threefoldAbelian_canonical_tensor_iso).mpr
    (threefoldHyperplane_globallyGenerated.tensorPow 3)

/-- Nonvanishing of the global sections of the adjoint linear system on E³. -/
theorem threefoldAbelian_canonical_tensor_exists_section :
    ∃ s : Γ((SurfaceEuler.abelian.canonicalLineBundle.tensorProduct threefoldSurfaceLine).obj, ⊤),
      s ≠ 0 := by
  obtain ⟨s, hs⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp
    threefoldAbelian_canonical_tensor_globallyGenerated) threefoldAbelianBase.zeroPoint
  refine ⟨s, fun hz ↦ ?_⟩
  rw [hz, Scheme.Modules.nonvanishingLocus_zero] at hs
  exact hs

/-- A nonzero section of the adjoint linear system, viewed as a sheaf morphism. -/
theorem threefoldAbelian_canonical_tensor_exists_lineSection :
    ∃ s : LineSection (SurfaceEuler.abelian.canonicalLineBundle.tensorProduct threefoldSurfaceLine),
      s ≠ 0 := by
  obtain ⟨s,hs⟩ := threefoldAbelian_canonical_tensor_exists_section
  let M := (SurfaceEuler.abelian.canonicalLineBundle.tensorProduct threefoldSurfaceLine).obj
  refine ⟨M.unitHomEquivTop.symm s, fun h ↦ hs ?_⟩
  exact (M.unitHomEquivTop.apply_symm_apply s).symm.trans
    ((congrArg M.unitHomEquivTop h).trans (Scheme.Modules.unitHomEquivTop_zero _))

end DKInequality
