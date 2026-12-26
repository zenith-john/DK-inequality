module

public import DKInequality.ThreefoldCanonicalImageGluing
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Hom

/-! The intrinsic canonical image comparison gives the blowup formula in the Picard group. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace CanonicalPicard

variable {X : Scheme.{u}}

private def tensorDual (L : InvertibleSheaf X) : L.obj ⊗ L.dual.obj ≅ 𝟙_ X.Modules :=
  (L.tensorProductObjIso L.dual).symm ≪≫ L.tensorDualIsoSheaf ≪≫ InvertibleSheaf.trivialObjIsoUnit X

private def cancelRight {M N : X.Modules} (e : M ⊗ N ≅ 𝟙_ X.Modules) :
    tensorRight M ⋙ tensorRight N ≅ 𝟭 X.Modules :=
  (tensorRightTensor M N).symm ≪≫ (tensoringRight X.Modules).mapIso e ≪≫
    rightUnitorNatIso X.Modules

private def tensorEquiv (L : InvertibleSheaf X) : X.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (tensorRight L.obj) (tensorRight L.dual.obj)
    (cancelRight (tensorDual L)).symm (cancelRight ((β_ _ _) ≪≫ tensorDual L))

/-- Tensoring a Cartier ideal inclusion with a line bundle is still injective. -/
theorem idealAction_mono (I : X.IdealSheafData) (L : InvertibleSheaf X) :
    Mono (idealAction I L.obj) := by
  have h : Mono (I.sheafι ▷ L.obj) := (tensorEquiv L).functor.map_mono I.sheafι
  unfold idealAction
  exact mono_comp _ _

/-- An epimorphism of line bundles on an integral scheme is an isomorphism.
Tensor with the dual of the target to reduce to a nonzero homomorphism to
the structure sheaf. -/
theorem class_eq_of_epi [IsIntegral X] (L N : InvertibleSheaf X)
    (f : L.obj ⟶ N.obj) [Epi f] : LineBundleClass.mk L = LineBundleClass.mk N := by
  let K := L.tensorProduct N.dual
  let F := (tensorEquiv N.dual).functor
  let φ : K.obj ⟶ 𝟙_ X.Modules :=
    (L.tensorProductObjIso N.dual).hom ≫ F.map f ≫ (tensorDual N).hom
  have : Epi φ := by unfold φ; infer_instance
  have hφ : φ ≠ 0 := by
    intro hz
    have he : 𝟙 (𝟙_ X.Modules) = 0 := by rw [← cancel_epi φ, hz, zero_comp, zero_comp]
    have hh := congrArg (fun t ↦ Scheme.Modules.Hom.app t ⊤ (1 : Γ(X, ⊤))) he
    rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at hh
    exact (one_ne_zero : (1 : Γ(X, ⊤)) ≠ 0) hh
  have : Mono φ := K.mono_of_ne_zero_to_unit φ hφ
  have : IsIso φ := isIso_of_mono_of_epi φ
  have h : LineBundleClass.mk K = 1 := LineBundleClass.mk_eq_one_iff.mpr ⟨asIso φ⟩
  rw [show K = L.tensorProduct N.dual from rfl, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.inv_mk] at h
  exact mul_inv_eq_one.mp h

/-- Comparing images inside the canonical line bundle computes its class
without choosing a rational trivialization. -/
theorem class_eq_of_image [IsIntegral X] (L N : InvertibleSheaf X)
    {A M : X.Modules} (hL : L.obj = A) (hN : N.obj = M)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (f : A ⟶ M)
    (h : imageSubobject f = imageSubobject (idealAction I M)) :
    LineBundleClass.mk L =
      LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk N := by
  subst A M
  let g := idealAction I N.obj
  have : Mono g := idealAction_mono I N
  let e : (imageSubobject f : X.Modules) ≅ (hI.toInvertibleSheaf.tensorProduct N).obj :=
    eqToIso (congrArg (fun s : Subobject N.obj ↦ (s : X.Modules)) h) ≪≫
      imageSubobjectIso g ≪≫ imageMonoIsoSource g ≪≫
      (eqToIso (congrArg (· ⊗ N.obj) hI.toInvertibleSheaf_obj.symm)) ≪≫
      (hI.toInvertibleSheaf.tensorProductObjIso N).symm
  rw [← LineBundleClass.mk_tensorProduct]
  exact class_eq_of_epi _ _ (factorThruImageSubobject f ≫ e.hom)

variable (k : Type u) [Field k] (n : ℕ)

/-- The canonical bundle of a smooth scheme of pure relative dimension `n`. -/
@[expose] def bundle (T : Scheme.{u}) [T.Over (Spec (.of k))]
    [SmoothOfRelativeDimension n (T ↘ Spec (.of k))] : InvertibleSheaf T := by
  have : Smooth (T ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n _
  exact (FiniteLocallyFreeSheaf.determinant T n).obj
    ⟨FiniteLocallyFreeSheaf.relativeDifferentials k T,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
        (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply k n)⟩

theorem bundle_obj (T : Scheme.{u}) [T.Over (Spec (.of k))]
    [SmoothOfRelativeDimension n (T ↘ Spec (.of k))] :
    (bundle k n T).obj =
      (SheafOfModules.exteriorPower T.sheaf n).obj (T.relativeDifferentials k) := by
  have : Smooth (T ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n _
  rw [bundle, FiniteLocallyFreeSheaf.determinant_obj_obj]
  exact congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj k T)

/-- Picard form of the canonical image computation for a morphism of smooth
schemes of the same dimension. The ideal class appears with negative sign
because it represents the line bundle of the negative divisor. -/
theorem canonical_class_of_image {Y : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (h : imageSubobject (canonicalPullbackMap k f n) = imageSubobject
      (idealAction I ((SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials k)))) :
    LineBundleClass.pullback f (LineBundleClass.mk (bundle k n Y)) =
      LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk (bundle k n X) := by
  rw [LineBundleClass.pullback_mk]
  exact class_eq_of_image _ _ (by rw [InvertibleSheaf.pullback_obj_obj, bundle_obj])
    (bundle_obj k n X) hI (canonicalPullbackMap k f n) h

/-- Canonical classes pull back without discrepancy along open immersions. -/
theorem canonical_class_open {Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsOpenImmersion f] :
    LineBundleClass.pullback f (LineBundleClass.mk (bundle k n Y)) =
      LineBundleClass.mk (bundle k n X) := by
  have := isIso_canonicalPullbackMap_of_isOpenImmersion k f n
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj, bundle_obj, bundle_obj]
  exact ⟨asIso (canonicalPullbackMap k f n)⟩

/-- Transport an image calculation on a blowup across any isomorphism
over the target, without changing the exceptional ideal. -/
theorem canonical_class_of_image_iso {Y T : Scheme.{u}} [IsIntegral T]
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension n (T ↘ Spec (.of k))]
    (f : X ⟶ Y) (g : T ⟶ Y) [g.IsOver (Spec (.of k))]
    (e : X ≅ T) [e.hom.IsOver (Spec (.of k))] (he : e.hom ≫ g = f)
    (I : Y.IdealSheafData) (hf : (I.comap f).IsEffectiveCartier)
    (hg : (I.comap g).IsEffectiveCartier)
    (h : imageSubobject (canonicalPullbackMap k g n) = imageSubobject
      (idealAction (I.comap g) ((SheafOfModules.exteriorPower T.sheaf n).obj
        (T.relativeDifferentials k)))) :
    LineBundleClass.pullback f (LineBundleClass.mk (bundle k n Y)) =
      LineBundleClass.mk hf.toInvertibleSheaf * LineBundleClass.mk (bundle k n X) := by
  have h' := congrArg (LineBundleClass.pullback e.hom) (canonical_class_of_image k n g hg h)
  rw [LineBundleClass.pullback_comp, he, LineBundleClass.pullback_mul,
    hg.pullback_mk_toInvertibleSheaf (hg.comap e.hom), canonical_class_open k n e.hom] at h'
  refine h'.trans (congrArg (· * _) (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_))
  rw [← Scheme.IdealSheafData.comap_comp, he]

/-- In the Picard group the equations for the three blowups cancel the
common strict transform and leave twice the other exceptional divisor. -/
theorem discrepancy_two {Y U W : Scheme.{u}}
    (β : U ⟶ X) (u : W ⟶ U) (q : W ⟶ Y)
    (KX : LineBundleClass X) (KY : LineBundleClass Y) (KU : LineBundleClass U)
    (KW : LineBundleClass W) {D : U.IdealSheafData} {P F : W.IdealSheafData}
    (hD : D.IsEffectiveCartier) (hP : P.IsEffectiveCartier) (hF : F.IsEffectiveCartier)
    (ht : D.comap u = P * F)
    (hβ : LineBundleClass.pullback β KX = LineBundleClass.mk hD.toInvertibleSheaf * KU)
    (hu : LineBundleClass.pullback u KU = LineBundleClass.mk hF.toInvertibleSheaf * KW)
    (hq : LineBundleClass.pullback q KY = LineBundleClass.mk hP.toInvertibleSheaf * KW) :
    LineBundleClass.pullback q KY = LineBundleClass.pullback (u ≫ β) KX *
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ ^ 2 := by
  have hPF := TauCeti.isEffectiveCartier_mul hP hF
  have huD : (D.comap u).IsEffectiveCartier := ht.symm ▸ hPF
  rw [← LineBundleClass.pullback_comp, hβ, LineBundleClass.pullback_mul,
    hD.pullback_mk_toInvertibleSheaf huD, LineBundleClass.mk_toInvertibleSheaf_congr huD hPF ht,
    LineBundleClass.mk_toInvertibleSheaf_mul hP hF, hu, hq, inv_pow, eq_mul_inv_iff_mul_eq]
  simp only [pow_two]
  ac_rfl

/-- The canonical image formula on the actual blowup, using the structure
morphism induced by the base. -/
@[expose] def BlowupImage {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (I : Y.IdealSheafData) : Prop :=
  letI : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ (Y ↘ Spec (.of k))⟩
  haveI : I.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  imageSubobject (canonicalPullbackMap k I.blowupToBase n) =
    imageSubobject (idealAction (I.comap I.blowupToBase)
      ((SheafOfModules.exteriorPower I.blowup.sheaf n).obj (I.blowup.relativeDifferentials k)))

/-- Apply the blowup calculation directly to any smooth integral model
isomorphic to the blowup over the base. -/
theorem canonical_class_blowup {Y : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [hX : SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) (hf : f ≫ (Y ↘ Spec (.of k)) = (X ↘ Spec (.of k)))
    (I : Y.IdealSheafData) (e : X ≅ I.blowup) (he : e.hom ≫ I.blowupToBase = f)
    {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) (hIE : I.comap f = E)
    (h : BlowupImage k n I) :
    LineBundleClass.pullback f (LineBundleClass.mk (bundle k n Y)) =
      LineBundleClass.mk hE.toInvertibleSheaf * LineBundleClass.mk (bundle k n X) := by
  subst E
  let _ : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ (Y ↘ Spec (.of k))⟩
  have : I.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hover : e.hom ≫ (I.blowup ↘ Spec (.of k)) = (X ↘ Spec (.of k)) := by
    change e.hom ≫ I.blowupToBase ≫ (Y ↘ Spec (.of k)) = _
    rw [← Category.assoc, he, hf]
  have : e.hom.IsOver (Spec (.of k)) := ⟨hover⟩
  have : IsIntegral I.blowup := IsIntegral.of_isIso e.hom
  have : SmoothOfRelativeDimension n (I.blowup ↘ Spec (.of k)) := by
    apply (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n) e.hom _).mp
    rwa [hover]
  exact canonical_class_of_image_iso k n f I.blowupToBase e he I hE
    I.isEffectiveCartier_comap_blowupToBase h

end CanonicalPicard

/-- The signed section in the intermediate product has the canonical
image formula needed for the discrepancy computation. -/
theorem threefoldCenterIdeal_blowupImage {k : Type u} [Field k] {S : Scheme.{u}}
    {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
    {L : InvertibleSheaf (threefoldExceptional o)} (a b : Γ(L.obj, ⊤))
    (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    [SmoothOfRelativeDimension 2 p] :
    letI : (threefoldIntermediate o).Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
    CanonicalPicard.BlowupImage k 3 (threefoldCenterIdeal o a b hab) := by
  exact threefoldFirstResolutionCanonicalMap_image_eq_exceptional o a b hab

end DKInequality
