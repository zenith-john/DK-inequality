module

public import DKInequality.ThreefoldCanonicalExample
public import DKInequality.Threefold

/-! The obstruction arguments in the actual bounded coherent categories.
The threefold theorem keeps the outstanding geometric inputs separate. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

theorem no_complex_embedding_of_exceptional {n : ℕ} {X Y : SmoothProjectiveComplex n}
    (hx : HasComplexExceptional X) (hy : ¬ HasComplexExceptional Y) :
    ¬ HasComplexDerivedEmbedding X Y := by
  obtain ⟨Q, hQ⟩ := hx
  rintro ⟨F, _, _, _, ⟨hF⟩, _⟩
  exact hy ⟨F.obj Q, exceptional_obj ℂ F hF hQ⟩

variable {K P : Type*} [AddCommGroup K] [AddCommGroup P] {m : ℤ}

/-- The three source objects and the two target Riemann–Roch identities
in the modular argument. The support consequence is required only for
functors preserving distinguished triangles in the ambient derived categories. -/
structure ThreefoldEulerComparison (X Y : SmoothProjectiveComplex 3)
    (D : ThreefoldEulerData K P m) where
  fiber : CoherentDerived X.scheme
  sectionObj : CoherentDerived X.scheme
  structureObj : CoherentDerived X.scheme
  classOf : CoherentDerived Y.scheme → K
  classEuler : ∀ U V, D.euler (classOf U) (classOf V) = homEuler ℂ U V
  fiberSelf : homEuler ℂ fiber fiber = 0
  sectionSelf : homEuler ℂ sectionObj sectionObj = 0
  structureFiber : homEuler ℂ structureObj fiber + homEuler ℂ fiber structureObj = 2
  sectionFiberSymm : homEuler ℂ sectionObj fiber + homEuler ℂ fiber sectionObj = 0
  sectionFiber : homEuler ℂ sectionObj fiber = -1
  locate : ∀ (F : CoherentDerived X.scheme ⥤ CoherentDerived Y.scheme)
    [F.Additive] [F.Linear ℂ] [F.CommShift ℤ],
    F.FullyFaithful → CoherentDerived.PreservesDistinguished F →
    let q := classOf (F.obj fiber)
    D.rank q = 0 ∧ D.xiCoeff q = 0 ∧ D.baseClass q = 0
  rr : ∀ Q, let q := classOf Q
    D.rank q = 0 → D.xiCoeff q = 0 → D.baseClass q = 0 → D.exceptionalCoeff q = 0 →
      ∃ kγ x y : ℤ, (∀ v, D.euler v q + D.euler q v = -(D.rank v) * kγ) ∧
        (∀ v, D.rank v = 0 → D.euler v q = -(D.xiCoeff v * x + D.exceptionalCoeff v * y))

theorem ThreefoldEulerComparison.square {X Y : SmoothProjectiveComplex 3}
    {D : ThreefoldEulerData K P m} (C : ThreefoldEulerComparison X Y D)
    {d : ℕ} (hd : ∀ b c, (d : ℤ) ∣ D.intersection b c)
    (h : HasComplexDerivedEmbedding X Y) : ∃ r : ZMod d, r ^ 2 = -(m : ZMod d) := by
  obtain ⟨F, _, _, _, ⟨hF⟩, hT⟩ := h
  obtain ⟨hr, hx, hb⟩ := C.locate F hF hT
  have e (U V : CoherentDerived X.scheme) :
      D.euler (C.classOf (F.obj U)) (C.classOf (F.obj V)) = homEuler ℂ U V :=
    (C.classEuler _ _).trans (homEuler_obj ℂ F hF _ _)
  exact D.modular_obstruction hd (w := C.classOf (F.obj C.sectionObj))
    (v₀ := C.classOf (F.obj C.structureObj)) hr hx hb (C.rr _ hr hx hb)
    ((e _ _).trans C.fiberSelf) ((e _ _).trans C.sectionSelf)
    (by rw [e, e]; exact C.structureFiber)
    (by rw [e, e]; exact C.sectionFiberSymm) ((e _ _).trans C.sectionFiber)

/-- Reduction for a specified member of the linear system. The restriction
map here is pullback of actual line bundles along the inclusion into E³. -/
theorem paperThreefold_of_picard_and_euler
    (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (t : ℕ)
    (ht : (t : ZMod 3) = 1)
    (a b : Γ((threefoldExceptionalTwist o t).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o t) a b))
    (hab : (threefoldExceptionalTwist o t).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o t).obj.nonvanishingLocus b = ⊤)
    (D : ThreefoldEulerData K (Additive (LineBundleClass (threefoldSurface σ))) (t : ℤ))
    (C : ThreefoldEulerComparison (threefoldSourceVariety σ)
      (threefoldTargetVariety σ o t a b hV hab) D)
    (hs : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)))
    (ambient : LineBundleClass threefoldAbelianBase.toScheme →
      LineBundleClass threefoldAbelianBase.toScheme → ℤ)
    (hres : ∀ x y, D.intersection
      (Additive.ofMul (LineBundleClass.pullback (threefoldSurfaceInclusion σ) x))
      (Additive.ofMul (LineBundleClass.pullback (threefoldSurfaceInclusion σ) y)) =
        3 * ambient x y) : PaperThreefold := by
  have hs' : Function.Surjective (fun x ↦
      Additive.ofMul (LineBundleClass.pullback (threefoldSurfaceInclusion σ) x)) :=
    Additive.ofMul.surjective.comp hs
  have hd := intersection_divisible_of_restriction 3 _ hs'
    (fun x y ↦ D.intersection x y) ambient hres
  obtain ⟨q, _, F, hF, _, _, hcan⟩ := threefold_primeDifference_for_sections σ o t a b hab
  exact ⟨threefoldSourceVariety σ, threefoldTargetVariety σ o t a b hV hab,
    threefoldResolutionVariety σ o t a b hab, threefoldFirstResolutionToSource o a b hab,
    q, ⟨F, hF, hcan⟩, threefold_no_embedding_mod_three (m := t) (by simpa using ht) (C.square hd)⟩

end DKInequality
