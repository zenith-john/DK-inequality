module

public import DKInequality.ThreefoldCanonicalImageGluing
public import DKInequality.ThreefoldResolution
public import DKInequality.ThreefoldPointBlowupSmooth
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! The canonical image for the blowup of the fibre over the rational point. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Polynomial RingTheory.Sequence

@[expose] public section
noncomputable section
namespace DKInequality

universe u
variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

local notation "pLine" => TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)

abbrev threefoldProductCenterIdeal : (threefoldProduct p).IdealSheafData :=
  (threefoldPointIdeal o).comap (pullback.fst p pLine)

def threefoldProductCenterIso : threefoldIntermediate o ≅ (threefoldProductCenterIdeal o).blowup :=
  (threefoldIntermediateToSource_isPullback o).isoIsPullback _ _
    (threefold_product_blowup_cartesian p (threefoldPointIdeal o)).flip

theorem threefoldProductCenterIso_hom_comp :
    (threefoldProductCenterIso o).hom ≫ (threefoldProductCenterIdeal o).blowupToBase =
      threefoldIntermediateToSource o :=
  (threefoldIntermediateToSource_isPullback o).isoIsPullback_hom_fst _ _
    (threefold_product_blowup_cartesian p (threefoldPointIdeal o)).flip

theorem threefoldProductCenterIdeal_comap :
    (threefoldProductCenterIdeal o).comap (threefoldIntermediateToSource o) =
      (threefoldExceptionalProductι o).ker := by
  have : IsClosedImmersion o.left := isClosedImmersion_of_comp_eq_id p o.left (Over.w o)
  have he := congrArg Scheme.Hom.ker (threefoldExceptionalFiberIso_hom_fst o)
  rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← threefoldPointIdeal_eq_ker, threefoldExceptionalι, Scheme.IdealSheafData.ker_subschemeι] at he
  rw [threefoldProductCenterIdeal, threefoldExceptionalProduct_ker,
    ← Scheme.IdealSheafData.comap_comp, (threefoldIntermediateToSource_isPullback o).w,
    Scheme.IdealSheafData.comap_comp, he]

private theorem planeOrigin_regularPair {R : Type u} [CommRing R]
    (φ : k[X][X] →+* R) (hf : φ.Flat) :
    ∃ a b : R, (elementaryCenter (X : k[X])).map φ = Ideal.span {a, b} ∧
      IsWeaklyRegular R [a, b] := by
  let e := evalRingHom (0 : k[X])
  have he : RingHom.ker e = Ideal.span {X} := by simp [e, ker_evalRingHom]
  have hs : Function.Surjective e := fun x ↦ ⟨C x, by simp [e]⟩
  obtain ⟨b, _, hb, hr⟩ := exists_regularPair_of_nested_principal e hs
    (elementaryCenter (X : k[X])) (by rw [he]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_elementaryCenter_X _)))
    X (IsSMulRegular.of_ne_zero X_ne_zero) he X (IsSMulRegular.of_ne_zero X_ne_zero)
    (by simp [elementaryCenter, Ideal.map_span, Set.image_insert_eq, e])
  let := φ.toAlgebra
  have : Module.Flat k[X][X] R := RingHom.flat_algebraMap_iff.mp hf
  refine ⟨φ X, φ b, ?_, hr.of_flat (S := R)⟩
  rw [hb, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

private theorem productCenter_regularPair [SmoothOfRelativeDimension 2 p]
    {T : Scheme.{u}} (f : T ⟶ S) [Flat f] (x : T) (hx : f x ∈ Set.range o.left) :
    ∃ (U : T.affineOpens), x ∈ U.val ∧ ∃ a b : Γ(T, U),
      ((threefoldPointIdeal o).comap f).ideal U = Ideal.span {a, b} ∧
      IsWeaklyRegular Γ(T, U) [a, b] := by
  obtain ⟨V, W, g, hg, hc, _, hker⟩ := threefoldPoint_exists_etale_origin o
  let i := W.ι ≫ V.ι
  obtain ⟨U, hU, hxU, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ i.opensRange from i.mem_opensRange.mpr (hc hx))
  have hi : Set.range (hU.fromSpec ≫ f) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact i.mem_opensRange.mp (hle (hU.range_fromSpec.le ⟨z, rfl⟩))
  let l := IsOpenImmersion.lift i (hU.fromSpec ≫ f) hi
  have hl : l ≫ i = hU.fromSpec ≫ f := IsOpenImmersion.lift_fac _ _ _
  have := hasOfPostcompProperty_isOpenImmersion_of_morphismRestrict (@Flat : MorphismProperty Scheme.{u})
    (fun _ _ _ ↦ inferInstance)
  have hflat : Flat l := MorphismProperty.of_postcomp @Flat (W' := @IsOpenImmersion) l i
    (inferInstance : IsOpenImmersion i) (by rw [hl]; infer_instance)
  let φ := Spec.preimage (l ≫ g)
  have hφ : Spec.map φ = l ≫ g := Spec.map_preimage _
  have hf : φ.hom.Flat := Flat.SpecMap_iff.mp (by rw [hφ]; infer_instance)
  obtain ⟨a, b, hab, hr⟩ := planeOrigin_regularPair φ.hom hf
  refine ⟨⟨U, hU⟩, hxU, a, b, ?_, hr⟩
  let I := (threefoldPointIdeal o).comap f
  have h : I.comap hU.fromSpec = (planeOrigin k).ker.comap (Spec.map φ) := by
    rw [hφ, Scheme.IdealSheafData.comap_comp, hker,
      ← Scheme.IdealSheafData.comap_comp (threefoldPointIdeal o) l (W.ι ≫ V.ι), hl,
      Scheme.IdealSheafData.comap_comp]
  rw [I.comap_fromSpec_eq_ofIdealTop, planeOrigin_ker,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, hab] at h
  have h₁ := congrArg (fun J : (Spec Γ(T, U)).IdealSheafData ↦
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at h₁
  have h₂ := congrArg (Ideal.map (Scheme.ΓSpecIso Γ(T, U)).hom.hom) h₁
  simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.map_id] using h₂

theorem threefoldProductCenter_smoothCurveCenter [SmoothOfRelativeDimension 2 p] :
    SmoothCurveCenter (pullback.fst p pLine ≫ p) (threefoldProductCenterIdeal o).subschemeι := by
  let I := threefoldPointIdeal o
  let f := pullback.fst p pLine
  let J := I.comap f
  let t := Scheme.IdealSheafData.subschemeMap J I f (I.le_map_comap f)
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have : Smooth pLine := SmoothOfRelativeDimension.smooth 1 _
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · change SmoothOfRelativeDimension (1 + 2) (pullback.fst p pLine ≫ p)
    infer_instance
  · have ht : Smooth t := MorphismProperty.of_isPullback
      (threefold_center_cartesian p I).flip (inferInstance : Smooth pLine)
    have hi : I.subschemeι ≫ p = (threefoldPointSubschemeIso o).inv := by
      rw [← cancel_epi (threefoldPointSubschemeIso o).hom, ← Category.assoc,
        threefoldPointSubschemeIso_hom, Iso.hom_inv_id]
      exact Over.w o
    rw [← Category.assoc, ← Scheme.IdealSheafData.subschemeMap_subschemeι J I f
      (I.le_map_comap f), Category.assoc, hi]
    exact inferInstanceAs (Smooth (t ≫ (threefoldPointSubschemeIso o).inv))
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    apply productCenter_regularPair o f
    have hy : J.subschemeι y ∈ (J.support : Set (threefoldProduct p)) := by
      rw [← J.range_subschemeι]
      exact Set.mem_range_self y
    rw [show J.support = _ from I.support_comap f] at hy
    have : IsClosedImmersion o.left := isClosedImmersion_of_comp_eq_id p o.left (Over.w o)
    change f (J.subschemeι y) ∈ ((threefoldPointIdeal o).support : Set S) at hy
    rw [threefoldPointIdeal_eq_ker, o.left.support_ker,
      o.left.isClosedEmbedding.isClosed_range.closure_eq] at hy
    exact hy

theorem threefoldProductBlowupCanonicalMap_image_eq_exceptional
    [SmoothOfRelativeDimension 2 p] :
    let U := threefoldProduct p
    let J := threefoldProductCenterIdeal o
    let W := J.blowup
    let q := J.blowupToBase
    letI : U.Over (Spec (.of k)) := ⟨pullback.fst p pLine ≫ p⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ pullback.fst p pLine ≫ p⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let f : _ ⟶ N := canonicalPullbackMap k q 3
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g) := by
  have h := (threefoldProductCenter_smoothCurveCenter o).image_eq_exceptional
  rw [Scheme.IdealSheafData.ker_subschemeι] at h
  exact h

end DKInequality
