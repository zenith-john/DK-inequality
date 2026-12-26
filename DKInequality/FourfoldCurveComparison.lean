module

public import DKInequality.FourfoldVertexSelfIntersection
public import DKInequality.PointProductEuler
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! Moving a fiber on the trivial model for the exceptional divisor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem integral_product_comp {X T C : Scheme.{0}}
    (a : X ⟶ Spec (.of ℂ)) (p : T ⟶ C) (q : C ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [Smooth p] [Smooth q]
    [GeometricallyIntegral p] [GeometricallyIntegral q] :
    IsIntegral (pullback a (p ≫ q)) := by
  let h := IsPullback.of_hasPullback a (p ≫ q)
  let g := IsPullback.of_hasPullback a q
  let l := pullback.lift (pullback.fst a (p ≫ q)) (pullback.snd a (p ≫ q) ≫ p)
    (by rw [Category.assoc]; exact h.w)
  have hl : IsPullback l (pullback.snd a (p ≫ q)) (pullback.snd a q) p :=
    IsPullback.of_right (by rw [show l ≫ _ = _ from pullback.lift_fst _ _ _]; exact h)
      (pullback.lift_snd _ _ _) g
  have : GeometricallyIntegral l := MorphismProperty.of_isPullback hl.flip inferInstance
  have : Smooth l := MorphismProperty.of_isPullback hl.flip inferInstance
  have : IsLocallyNoetherian (pullback a q) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst a q)
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian l

theorem ambientEuler_point_product {n d : ℕ} (X : SmoothProjectiveComplex d)
    {T : Scheme.{0}} (t : T ⟶ Spec (.of ℂ)) [Smooth t]
    (Z : SmoothProjectiveComplex n) (p : Z.scheme ⟶ X.scheme) (q : Z.scheme ⟶ T)
    (h : IsPullback p q X.toBase t) (hq : Z.toBase = q ≫ t)
    (hn : 0 < n) (hd : 0 < d) (y : Spec (.of ℂ) ⟶ X.scheme) [IsClosedImmersion y]
    (hy : y ≫ X.toBase = 𝟙 _) (i : T ⟶ Z.scheme) (hp : i ≫ p = t ≫ y)
    (hi : i ≫ q = 𝟙 _) (E F : FiniteLocallyFreeSheaf T) :
    ambientEuler Z i E.obj F.obj = 0 := by
  have : X.scheme.IsProjectiveOver ℂ := X.projective
  have : IsProper X.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have hy₀ : SmoothOfRelativeDimension 0 (y ≫ X.toBase) := by rw [hy]; infer_instance
  obtain ⟨_, z, _, he, hdis⟩ := move_point X y hd hy₀
  have : Flat p := MorphismProperty.of_isPullback h.flip inferInstance
  have hi' : IsPullback i t p y := by
    refine IsPullback.of_right ?_ hp h.flip
    rw [hi, hy]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have : IsClosedImmersion i := MorphismProperty.of_isPullback hi'.flip inferInstance
  let j := h.lift (t ≫ z) (𝟙 T) (by rw [Category.assoc, ← he, hy, Category.comp_id, Category.id_comp])
  have hj : j ≫ p = t ≫ z := h.lift_fst _ _ _
  have hjq : j ≫ q = 𝟙 _ := h.lift_snd _ _ _
  have : IsSeparated q := MorphismProperty.of_isPullback h inferInstance
  have : IsClosedImmersion j := j.isClosedImmersion_of_comp_eq_id hjq
  have hij : i ≫ Z.toBase = j ≫ Z.toBase := by
    rw [hq, ← Category.assoc, hi, ← Category.assoc, hjq]
  have hd' : Disjoint (Set.range i) (Set.range j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    have hy' : p (i u) ∈ Set.range y := ⟨t u, congrArg (fun f ↦ f u) hp.symm⟩
    apply Set.disjoint_left.mp hdis hy'
    rw [← hv]
    exact ⟨t v, congrArg (fun f ↦ f v) hj.symm⟩
  exact ambientEuler_zero_of_move Z i j hn hij hd' q hi hjq X p t y z hi' hj E F

namespace ProjectiveFourfold.AbelianFourfoldModel

variable (B : AbelianFourfoldModel) (m : ℕ) (c : Spec (.of ℂ) ⟶ B.I.subscheme)
local notation "a" => B.I.subschemeι ≫ B.Z.toBase
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "t" => B.curveProductι m c ≫ SmoothProjectiveComplex.toBase (Ym)
local notation "Zc" => pullback (a) (t)

def centerVariety : SmoothProjectiveComplex 2 where
  scheme := B.I.subscheme
  toBase := a
  smoothDimension := B.I_smoothDimension
  integral := by
    have := B.I_connected
    have := B.I_smoothDimension
    have := SmoothOfRelativeDimension.smooth 2 (a)
    have : IsLocallyNoetherian B.I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (a)
    have : ∀ x : B.I.subscheme, IsRegularLocalRing (B.I.subscheme.presheaf.stalk x) :=
      isRegularLocalRing_stalk_of_smooth (a)
    exact isIntegral_of_connected_of_isRegularLocalRing_stalk _
  projective := by
    let _ : B.I.subscheme.Over (Spec (.of ℂ)) := ⟨a⟩
    have : B.I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    have : B.Z.scheme.IsProjectiveOver ℂ := B.Z.projective
    exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ B.I.subschemeι

variable (hc : c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _)
include hc in
theorem curveProduct_structure :
    (t) = pullback.fst (B.exceptionalCurveι c ≫ B.Y.toBase) (projectiveSpaceMap ℂ m) ≫
      B.exceptionalCurveToPoint c := by
  have he : B.exceptionalCurveι c ≫ B.Y.toBase = B.exceptionalCurveToPoint c := by
    change B.exceptionalCurveι c ≫ B.π ≫ B.Z.toBase = _
    rw [← Category.assoc, (B.exceptionalCurve_cartesian c).w, Category.assoc,
      Category.assoc, hc, Category.comp_id]
  exact ((projectiveSpaceProductMap_cartesian B.Y.toBase (B.exceptionalCurveι c) m).w_assoc
    B.Y.toBase).trans (by rw [he])

include hc in
theorem curveProduct_dimension : SmoothOfRelativeDimension (1+m) (t) := by
  rw [B.curveProduct_structure m c hc]
  exact (B.targetProduct_geometry m (B.exceptionalCurveι c) (B.exceptionalCurveToPoint c)
    (n := 1)).1

variable [IsClosedImmersion c]

def curveComparisonVariety (hc : c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _) :
    SmoothProjectiveComplex (2 + (1 + m)) where
  scheme := Zc
  toBase := pullback.snd (a) (t) ≫ (t)
  smoothDimension := by
    have := B.I_smoothDimension
    have := B.curveProduct_dimension m c hc
    infer_instance
  integral := by
    have : IsIntegral B.I.subscheme := B.centerVariety.integral
    have := B.I_smoothDimension
    have := SmoothOfRelativeDimension.smooth 2 (a)
    have : IsLocallyNoetherian B.I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (a)
    have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
      symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
    have := SmoothOfRelativeDimension.smooth m (projectiveSpaceMap ℂ m)
    have := projectiveSpaceMap_geometricallyIntegral ℂ m
    have := SmoothOfRelativeDimension.smooth 1 (B.exceptionalCurveToPoint c)
    rw [B.curveProduct_structure m c hc]
    exact integral_product_comp _ _ _
  projective := by
    let _ : B.I.subscheme.Over (Spec (.of ℂ)) := ⟨a⟩
    let _ : (B.curveProduct m c).Over (Spec (.of ℂ)) := ⟨t⟩
    have : B.I.subscheme.IsProjectiveOver ℂ := B.centerVariety.projective
    let _ : (projectiveSpaceProduct B.Y.toBase m).Over (Spec (.of ℂ)) := ⟨(Ym).toBase⟩
    have : (projectiveSpaceProduct B.Y.toBase m).IsProjectiveOver ℂ := (Ym).projective
    have : (B.curveProductι m c).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    have : IsClosedImmersion (B.curveProductι m c) :=
      MorphismProperty.of_isPullback
        (projectiveSpaceProductMap_cartesian B.Y.toBase (B.exceptionalCurveι c) m).flip inferInstance
    have : (B.curveProduct m c).IsProjectiveOver ℂ :=
      Scheme.IsProjectiveOver.of_isClosedImmersion ℂ (B.curveProductι m c)
    exact @isProjectiveOver_pullback_of_over ℂ _ B.I.subscheme (B.curveProduct m c)
      ⟨a⟩ ⟨t⟩ _ _ ⟨pullback.snd (a) (t) ≫ (t)⟩ pullback.condition

end ProjectiveFourfold.AbelianFourfoldModel
end DKInequality
