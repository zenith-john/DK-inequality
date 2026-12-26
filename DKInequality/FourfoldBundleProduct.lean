module

public import DKInequality.FourfoldFlagEuler
public import DKInequality.PlaneKoszulBaseChange

/-! Flat pullbacks and tensor products of vector bundle classes. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Scheme.{0}}

/-- Flat pullback respects every defining exact sequence. -/
def bundlePullback (f : Y ⟶ X) [Flat f] : BundleK₀ X →+ BundleK₀ Y := by
  refine PresentedK0.map (FiniteLocallyFreeSheaf.pullback f) ?_
  rintro _ ⟨A,B,C,S,h,⟨a⟩,⟨b⟩,⟨c⟩,rfl⟩
  have qc (E : FiniteLocallyFreeSheaf X) : E.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
  have := qc A
  have := qc B
  have : S.X₁.IsQuasicoherent := CoherentDerived.KoszulPair.qc a
  have : S.X₂.IsQuasicoherent := CoherentDerived.KoszulPair.qc b
  let F := Scheme.Modules.pullback f
  let G := FiniteLocallyFreeSheaf.pullback f
  refine AddSubgroup.subset_closure (show _ ∈ bundleRelations Y from
    ⟨G.obj A, G.obj B, G.obj C, S.map F, f.shortExact_map_pullback_of_flat S h,
    ⟨F.mapIso a ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f A)).symm⟩,
    ⟨F.mapIso b ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f B)).symm⟩,
    ⟨F.mapIso c ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f C)).symm⟩, ?_⟩)
  simp only [map_sub, freeMap_freeOf, G]

theorem bundlePullback_class (f : Y ⟶ X) [Flat f] (E : FiniteLocallyFreeSheaf X) :
    bundlePullback f (bundleClass E) = bundleClass ((FiniteLocallyFreeSheaf.pullback f).obj E) :=
  PresentedK0.map_of _ _ _

def tensorByBundle (E : FiniteLocallyFreeSheaf X) : BundleK₀ X →+ BundleK₀ X := by
  refine PresentedK0.map (tensorLeft E) ?_
  rintro _ ⟨A,B,C,S,h,⟨a⟩,⟨b⟩,⟨c⟩,rfl⟩
  have : E.obj.IsLocallyFree := E.property.1
  have : E.obj.IsFiniteType := by
    let M : SheafOfModules X.ringCatSheaf := E.obj
    have : M.IsFinitePresentation := E.property.2
    exact inferInstanceAs M.IsFiniteType
  let F := tensorLeft E.obj
  refine AddSubgroup.subset_closure (show _ ∈ bundleRelations X from
    ⟨E ⊗ A, E ⊗ B, E ⊗ C, S.map F, Scheme.Modules.shortExact_map_tensorLeft E.obj h,
     ⟨F.mapIso a⟩, ⟨F.mapIso b⟩, ⟨F.mapIso c⟩, ?_⟩)
  simp only [map_sub, freeMap_freeOf]
  rfl

theorem tensorByBundle_class (E A : FiniteLocallyFreeSheaf X) :
    tensorByBundle E (bundleClass A) = bundleClass (E ⊗ A) :=
  PresentedK0.map_of _ _ _

theorem tensorByBundle_swap (E A : FiniteLocallyFreeSheaf X) :
    tensorByBundle E (bundleClass A) = tensorByBundle A (bundleClass E) := by
  rw [tensorByBundle_class, tensorByBundle_class]
  exact PresentedK0.of_congr (β_ E A)

/-- Tensoring extends additively in both arguments, including virtual bundles. -/
def bundleProduct (X : Scheme.{0}) : BundleK₀ X →+ BundleK₀ X →+ BundleK₀ X := by
  have hi : ∀ ⦃E A : FiniteLocallyFreeSheaf X⦄, (E ≅ A) → tensorByBundle E = tensorByBundle A := by
    intro E A e
    apply PresentedK0.hom_ext
    intro B
    change tensorByBundle E (bundleClass B) = tensorByBundle A (bundleClass B)
    rw [tensorByBundle_swap, tensorByBundle_swap A, show bundleClass E = bundleClass A from
      PresentedK0.of_congr e]
  refine PresentedK0.lift ⟨tensorByBundle, hi, ?_⟩
  rintro _ ⟨A,B,C,S,h,⟨a⟩,⟨b⟩,⟨c⟩,rfl⟩
  simp only [map_sub, freeLift_freeOf.{1} hi]
  apply PresentedK0.hom_ext
  intro E
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.zero_apply]
  change tensorByBundle B (bundleClass E) - tensorByBundle A (bundleClass E) -
    tensorByBundle C (bundleClass E) = 0
  rw [tensorByBundle_swap, tensorByBundle_swap A, tensorByBundle_swap C,
    bundleClass_exact A B C S h a b c, map_add, add_sub_cancel_left, sub_self]

theorem bundleProduct_class (E A : FiniteLocallyFreeSheaf X) :
    bundleProduct X (bundleClass E) (bundleClass A) = bundleClass (E ⊗ A) := by
  unfold bundleProduct bundleClass
  rw [PresentedK0.lift_of]
  exact tensorByBundle_class E A

namespace ProjectiveFourfold.AbelianFourfoldModel

variable (B : AbelianFourfoldModel) (m : ℕ)

abbrev surfaceProjection : B.vertexSurfaceProduct m ⟶ B.vertexSurface :=
  pullback.fst (B.vertexSurfaceι ≫ B.Y.toBase) (projectiveSpaceMap ℂ m)

instance surfaceProjection_flat : Flat (B.surfaceProjection m) := by
  have : SmoothOfRelativeDimension m (projectiveSpaceMap ℂ m) :=
    symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth m (projectiveSpaceMap ℂ m)
  unfold surfaceProjection
  infer_instance

/-- The numerical part of self-intersection for this fiber, with arbitrary
virtual bundle coefficient on the entire product. -/
theorem vertexProduct_euler_divisible (w : BundleK₀ (B.vertexSurfaceProduct m))
    (χ : BundleK₀ (B.vertexSurfaceProduct m) →+ ℤ) :
    (2 : ℤ) ∣ χ (bundleProduct _ w (bundlePullback (B.surfaceProjection m) B.flagEulerClass)) :=
  B.flagEuler_divisible ((χ.comp (bundleProduct _ w)).comp (bundlePullback (B.surfaceProjection m)))

end ProjectiveFourfold.AbelianFourfoldModel
end DKInequality
