module

public import DKInequality.ProductCanonicalCover
public import DKInequality.DerivedObstructions

/-! The canonical product formula and its application to the fourfold family. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem canonical_product_formula (k : Type u) [Field k] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [IsIntegral Z]
    (p : Z ⟶ X) (q : Z ⟶ Y) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]
    (H : IsPullback p q (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (n m : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension m (Y ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (M : InvertibleSheaf Y) (N : InvertibleSheaf Z)
    (hl : L.obj = forms k X n) (hm : M.obj = forms k Y m) (hn : N.obj = forms k Z (n+m)) :
    LineBundleClass.mk N = LineBundleClass.pullback p (LineBundleClass.mk L) *
      LineBundleClass.pullback q (LineBundleClass.mk M) := by
  let A := (InvertibleSheaf.pullback p).obj L
  let B := (InvertibleSheaf.pullback q).obj M
  have h : ∃ f : A.obj ⊗ B.obj ⟶ N.obj, Epi f := by
    dsimp only [A, B]
    rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj, hl, hm, hn]
    exact ⟨_, productFormsMap_epi k p q H n m⟩
  obtain ⟨f, hf⟩ := h
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct]
  exact (CanonicalPicard.class_eq_of_epi (A.tensorProduct B) N
    ((A.tensorProductObjIso B).hom ≫ f)).symm

/-- The second term in the product formula is independent of the other factor. -/
def projectiveCanonicalClass (m : ℕ) :
    LineBundleClass (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (m + 1) → ℂ))) := by
  let P := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (m + 1) → ℂ))
  let _ : P.Over (Spec (.of ℂ)) := ⟨projectiveSpaceMap ℂ m⟩
  have : SmoothOfRelativeDimension m (P ↘ Spec (.of ℂ)) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  exact LineBundleClass.mk (CanonicalPicard.bundle ℂ m P)

theorem projectiveProduct_canonicalClass {n : ℕ} (X : SmoothProjectiveComplex n) (m : ℕ)
    (hx : ProjectiveProductGeometry X m) :
    LineBundleClass.mk (projectiveProductVariety X m hx).canonicalLineBundle =
      LineBundleClass.pullback (pullback.fst X.toBase (projectiveSpaceMap ℂ m))
        (LineBundleClass.mk X.canonicalLineBundle) *
      LineBundleClass.pullback (pullback.snd X.toBase (projectiveSpaceMap ℂ m))
        (projectiveCanonicalClass m) := by
  let P := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (m + 1) → ℂ))
  let _ : P.Over (Spec (.of ℂ)) := ⟨projectiveSpaceMap ℂ m⟩
  let Z := projectiveProductVariety X m hx
  let p : Z.scheme ⟶ X.scheme := pullback.fst X.toBase (projectiveSpaceMap ℂ m)
  let q : Z.scheme ⟶ P := pullback.snd X.toBase (projectiveSpaceMap ℂ m)
  have : p.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : q.IsOver (Spec (.of ℂ)) := ⟨pullback.condition.symm⟩
  have : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) := X.smoothDimension
  have : SmoothOfRelativeDimension m (P ↘ Spec (.of ℂ)) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  exact canonical_product_formula ℂ p q (IsPullback.of_hasPullback X.toBase (projectiveSpaceMap ℂ m))
    n m X.canonicalLineBundle (CanonicalPicard.bundle ℂ m P) Z.canonicalLineBundle
    X.canonicalLineBundle_obj (CanonicalPicard.bundle_obj ℂ m P) Z.canonicalLineBundle_obj

/-- The prime discrepancy pulls back to every projective-space product.
No formula about the canonical bundles of either product is assumed. -/
theorem primeDifference_projectiveProduct {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective)
    (hcan : CanonicalDifferenceAlong X Y W p q 1 F hF) (m : ℕ) :
    let Xm := projectiveProductVariety X m (projectiveProductGeometry X m)
    let Ym := projectiveProductVariety Y m (projectiveProductGeometry Y m)
    let Wm := projectiveProductVariety W m (projectiveProductGeometry W m)
    ∃ (Fm : Scheme.CartierDivisor Wm.scheme) (hFm : Fm.IsEffective),
      hFm.sectionsIdealSheaf =
        hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
      CanonicalDifferenceAlong Xm Ym Wm (projectiveProductVarietyMap p hp m)
        (projectiveProductVarietyMap q hq m) 1 Fm hFm :=
  projectiveProductVariety_canonicalDifference X Y W p q hp hq F hF hcan m
    (projectiveProductGeometry X m) (projectiveProductGeometry Y m) (projectiveProductGeometry W m)
    (projectiveCanonicalClass m) (projectiveProduct_canonicalClass X m _)
    (projectiveProduct_canonicalClass Y m _)

/-- In the product family it suffices to construct the prime fourfold
discrepancy and separate the products by exceptionality. -/
theorem paperFourfoldProducts_of_exceptional_products (X Y W : SmoothProjectiveComplex 4)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    (h : HasPrimeCanonicalDifference X Y W p q 1)
    (hx : ∀ m, HasComplexExceptional (projectiveProductVariety X m (projectiveProductGeometry X m)))
    (hy : ∀ m, ¬ HasComplexExceptional (projectiveProductVariety Y m (projectiveProductGeometry Y m))) :
    PaperFourfoldProducts := by
  obtain ⟨F, hF, hcan⟩ := h
  have hp := hcan.2.2.1
  have hq := hcan.2.2.2.1
  refine ⟨X, Y, W, p, q, hp, hq, F, hF, hcan, fun m ↦ ?_⟩
  obtain ⟨Fm, hFm, he, hc⟩ := primeDifference_projectiveProduct X Y W p q hp hq F hF hcan m
  exact ⟨projectiveProductGeometry X m, projectiveProductGeometry Y m,
    projectiveProductGeometry W m, Fm, hFm, he, hc, hx m, hy m,
    no_complex_embedding_of_exceptional (hx m) (hy m)⟩

end DKInequality
