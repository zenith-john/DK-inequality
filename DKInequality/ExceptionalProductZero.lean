module

public import DKInequality.ManuscriptStatements
public import DKInequality.ThreefoldDerivedExcision
public import DKInequality.ThreefoldCenterSection
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction

/-!
# Exceptional objects and the product with projective zero-space

Pullback along a scheme isomorphism is an exact equivalence. Its derived
action preserves bounded coherent objects and, over the ground field,
exceptional objects. In particular the product with projective zero-space
transports the obstruction back to the original fourfold.
-/

open AlgebraicGeometry CategoryTheory DerivedCategory
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace CoherentDerived

variable {X Y : Scheme.{0}} [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
    (i : Y ⟶ X) [IsIso i]

/-- The inverse equivalence is pullback along the inverse scheme map. -/
def modulesPullbackEquivalence : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pullback i) (pullback (inv i))
    (pullbackComp (inv i) i ≪≫ pullbackCongr (IsIso.inv_hom_id i) ≪≫ pullbackId X).symm
    (pullbackComp i (inv i) ≪≫ pullbackCongr (IsIso.hom_inv_id i) ≪≫ pullbackId Y)

/-- The degreewise derived pullback is the functor of the equivalence
induced by the two inverse pullback functors on sheaves. -/
def isoPullbackFullyFaithful : (pullback i).mapDerivedCategory.FullyFaithful := by
  have : (modulesPullbackEquivalence i).functor.Additive :=
    inferInstanceAs (pullback i).Additive
  have h := (modulesPullbackEquivalence i).mapDerivedCategory.fullyFaithfulFunctor
  rw [CategoryTheory.Equivalence.mapDerivedCategory_functor] at h
  exact h

/-- On an isomorphism the derived pullback is computed term by term.
Its cohomology sheaves are the pullbacks of the cohomology sheaves. -/
def isoPullbackHomology (A : DerivedCategory X.Modules) (n : ℤ) :
    (homologyFunctor Y.Modules n).obj ((pullback i).mapDerivedCategory.obj A) ≅
      (pullback i).obj ((homologyFunctor X.Modules n).obj A) := by
  let F := pullback i
  let K := Q.objPreimage A
  let e : Q.obj K ≅ A := Q.objObjPreimageIso A
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let a : F.mapDerivedCategory.obj A ≅ Q.obj L :=
    F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app K
  let b : L.homology n ≅ F.obj (K.homology n) := (K.sc n).mapHomologyIso F
  exact (homologyFunctor Y.Modules n).mapIso a ≪≫
    (homologyFunctorFactors Y.Modules n).app L ≪≫ b ≪≫
    F.mapIso ((homologyFunctorFactors X.Modules n).symm.app K ≪≫
      (homologyFunctor X.Modules n).mapIso e)

/-- An isomorphism preserves the bounds and finite presentation of cohomology. -/
theorem boundedCoherent_isoPullback (A : CoherentDerived X) :
    boundedCoherent Y ((pullback i).mapDerivedCategory.obj A.obj) := by
  obtain ⟨⟨l, u, hb⟩, hfp⟩ := A.property
  refine ⟨⟨l, u, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · exact ((pullback i).map_isZero (hb n hn)).of_iso (isoPullbackHomology i A.obj n)
  · have := hfp n
    exact (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
      (isoPullbackHomology i A.obj n).symm (isFinitePresentation_pullback i _)

/-- Pullback of a bounded coherent derived object by a scheme isomorphism. -/
def isoPullback (A : CoherentDerived X) : CoherentDerived Y :=
  ⟨_, boundedCoherent_isoPullback i A⟩

variable {k : Type} [Field k]

omit [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] in
/-- The two scalar actions on sheaves are compatible with pullback. -/
theorem linear_isoPullback (x : X ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k)) (hi : i ≫ x = y) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear y
    (pullback i).Linear k := by
  subst y
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (i ≫ x)
  have := linear_restrictFunctor i x
  exact Functor.linear_of_iso k (restrictFunctorIsoPullback i)

/-- The full bounded coherent subcategory reflects exceptionality. -/
theorem exceptional_of_obj [Linear k X.Modules] (A : CoherentDerived X)
    (hA : IsExceptional k A.obj) : IsExceptional k A := by
  let F := coherentDerivedInclusion X
  let hF : F.FullyFaithful := (boundedCoherentProperty X).fullyFaithfulι
  have e : (A ⟶ A) ≃ₗ[k] (F.obj A ⟶ F.obj A) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) hF.homEquiv.bijective
  refine ⟨e.finrank_eq.trans hA.1, fun n hn ↦ ?_⟩
  have : Subsingleton (F.obj A ⟶ (F.obj A)⟦n⟧) := hA.2 n hn
  exact (shiftedHomEquiv k F hF A A n).injective.subsingleton

/-- Exceptional objects pull back to exceptional objects along isomorphisms
over the ground field. -/
theorem exceptional_isoPullback (x : X ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k))
    (hi : i ≫ x = y) (A : CoherentDerived X)
    (hA : letI := schemeGroundFieldLinear x; IsExceptional k A) :
    letI := schemeGroundFieldLinear y
    IsExceptional k (isoPullback i A) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear y
  have : (pullback i).Linear k := linear_isoPullback i x y hi
  have h := exceptional_obj k (coherentDerivedInclusion X)
    (boundedCoherentProperty X).fullyFaithfulι hA
  exact exceptional_of_obj _ (exceptional_obj k (pullback i).mapDerivedCategory (isoPullbackFullyFaithful i) h)

end CoherentDerived

/-- Existence of an exceptional object is preserved by a complex isomorphism. -/
theorem hasComplexExceptional_of_iso {d n : ℕ} (X : SmoothProjectiveComplex d)
    (Y : SmoothProjectiveComplex n) (i : Y.scheme ⟶ X.scheme) [IsIso i]
    (hi : i ≫ X.toBase = Y.toBase) (h : HasComplexExceptional X) :
    HasComplexExceptional Y := by
  let _ := HasDerivedCategory.standard X.scheme.Modules
  let _ := HasDerivedCategory.standard Y.scheme.Modules
  obtain ⟨A, hA⟩ := h
  exact ⟨CoherentDerived.isoPullback i A,
    CoherentDerived.exceptional_isoPullback i X.toBase Y.toBase hi A hA⟩

/-- A complex isomorphism preserves the existence of exceptional objects
in both directions. -/
theorem hasComplexExceptional_iff_of_iso {d n : ℕ} (X : SmoothProjectiveComplex d)
    (Y : SmoothProjectiveComplex n) (i : Y.scheme ⟶ X.scheme) [IsIso i]
    (hi : i ≫ X.toBase = Y.toBase) :
    HasComplexExceptional Y ↔ HasComplexExceptional X :=
  ⟨hasComplexExceptional_of_iso Y X (inv i) (by rw [← hi, IsIso.inv_hom_id_assoc]),
    hasComplexExceptional_of_iso X Y i hi⟩

/-- The rank-one symmetric algebra identifies the actual projective
zero-space structure map with an isomorphism. -/
theorem isIso_projectiveSpaceMap_zero (k : Type) [Field k] : IsIso (projectiveSpaceMap k 0) := by
  let e : k ≃ₗ[k] (Fin (0 + 1) → k) := (LinearEquiv.funUnique (Fin 1) k k).symm
  have := isIso_projToSpec_symSelf k
  unfold projectiveSpaceMap
  rw [← Proj.symmetricAlgebraMapIso_hom_projToSpec k e]
  infer_instance

/-- The projection from a product with projective zero-space is a complex
isomorphism, so the two existence statements are equivalent. -/
theorem hasComplexExceptional_product_zero_iff {d : ℕ} (Y : SmoothProjectiveComplex d) :
    HasComplexExceptional (projectiveProductVariety Y 0 (projectiveProductGeometry Y 0)) ↔
      HasComplexExceptional Y := by
  have := isIso_projectiveSpaceMap_zero ℂ
  exact hasComplexExceptional_iff_of_iso Y _
    (Limits.pullback.fst Y.toBase (projectiveSpaceMap ℂ 0)) rfl

/-- The exceptional object on the original variety pulls back along the
projection from its product with projective zero-space. -/
theorem hasComplexExceptional_product_zero {d : ℕ} (Y : SmoothProjectiveComplex d)
    (h : HasComplexExceptional Y) :
    HasComplexExceptional (projectiveProductVariety Y 0 (projectiveProductGeometry Y 0)) :=
  (hasComplexExceptional_product_zero_iff Y).mpr h

end DKInequality