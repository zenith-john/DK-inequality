module

public import DKInequality.AbelianTwists
public import DKInequality.ThreefoldTwistDescent

/-! Descent of retractions of self-extensions from the elementary
transform to the ambient abelian variety via the surface ideal. -/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open DKInequality.CoherentDerived

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem split_of_quotient {C : Type*} [Category* C] [Abelian C] [HasExt.{1} C]
    {S : ShortComplex C} (hs : S.ShortExact) (T : SelfExt S.X₂)
    (he : Subsingleton (Ext.{1} S.X₂ S.X₁ 1)) (l : T.V ⟶ S.X₃)
    (hl : T.a ≫ l = S.g) : IsSplitMono T.a := by
  have hz : T.exact.extClass.comp (Ext.mk₀ S.g) (add_zero 1) = 0 := by
    rw [← hl, ← Ext.mk₀_comp_mk₀]
    exact T.exact.extClass_comp_assoc (Ext.mk₀ l)
  obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₂ _ hs T.exact.extClass hz
  have h : T.exact.extClass = 0 := by
    rw [← hx, he.elim x 0, Ext.zero_comp]
  obtain ⟨e,he⟩ := Ext.covariant_sequence_exact₃ _ T.exact (Ext.mk₀ (𝟙 S.X₂)) (zero_add 1)
    (by rw [h, Ext.comp_zero])
  obtain ⟨s,rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
  rw [Ext.mk₀_comp_mk₀] at he
  have hr : s ≫ T.b = 𝟙 _ := (Ext.mk₀_bijective _ _).injective he
  exact (ShortComplex.Splitting.ofExactOfSection _ T.exact.exact s hr T.exact.mono_f).isSplitMono_f

theorem split_of_ideal_vanishing {X Y : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))
    (i : Y ⟶ X) [IsClosedImmersion i]
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology i.ker.sheaf 1)) (T : UnitExtension X)
    (ht : IsSplitMono ((Scheme.Modules.pullback i).map T.a)) : IsSplitMono T.a := by
  let _ : X.Over (Spec (.of ℂ)) := ⟨p⟩
  let _ : HasExt.{1} X.Modules := HasExt.standard X.Modules
  let adj := pullbackPushforwardAdjunction i
  let r := retraction ((Scheme.Modules.pullback i).map T.a)
  let l := adj.homEquiv T.V (𝟙_ Y.Modules) (r ≫ (pullbackObjUnitIso i).hom)
  have hl : T.a ≫ l = restrictClosed i := by
    unfold l r
    rw [← adj.homEquiv_naturality_left, IsSplitMono.id_assoc]
    exact pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom i
  exact split_of_quotient (closedSequence_shortExact i) T
    (nonempty_extUnitEquiv ℂ i.ker.sheaf 1).some.injective.subsingleton l hl

variable (σ : LineSection threefoldSurfaceLine)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
  (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

def targetToAbelian :
    threefoldExampleTarget σ o m a b hV ⟶ threefoldAbelianBase.toScheme :=
  (threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o) ≫ threefoldSurfaceInclusion σ

omit [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
theorem targetToAbelian_over :
    targetToAbelian σ o m a b hV ≫ threefoldAbelianBase.toOver.hom =
      threefoldExampleTargetToComplex σ o m a b hV := by
  rw [targetToAbelian, Category.assoc, Category.assoc]
  rfl

theorem split_of_target
    (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (threefoldSurfaceInclusion σ).ker.sheaf 1))
    (T : UnitExtension threefoldAbelianBase.toScheme)
    (ht : IsSplitMono ((Scheme.Modules.pullback (targetToAbelian σ o m a b hV)).map T.a)) :
    IsSplitMono T.a := by
  let f := threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o
  let i := threefoldSurfaceInclusion σ
  let e := pullbackComp f i
  have he : IsSplitMono ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullback i).map T.a)) := by
    let F := Scheme.Modules.pullback i ⋙ Scheme.Modules.pullback f
    let G := Scheme.Modules.pullback (f ≫ i)
    have : IsSplitMono (G.map T.a) := ht
    change IsSplitMono (F.map T.a)
    rw [show F.map T.a = e.hom.app _ ≫ G.map T.a ≫ e.inv.app _ from by
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app, Category.comp_id]]
    infer_instance
  have hl : IsSplitMono (T.baseChange i).a := by
    apply threefoldTarget_isSplitMono_of_pullback o m a b hV
    change IsSplitMono ((Scheme.Modules.pullback f).map
      ((pullbackObjUnitIso i).inv ≫ (Scheme.Modules.pullback i).map T.a))
    rw [Functor.map_comp]
    infer_instance
  apply split_of_ideal_vanishing threefoldAbelianBase.toOver.hom i h T
  rw [show (Scheme.Modules.pullback i).map T.a = (pullbackObjUnitIso i).hom ≫
      (T.baseChange i).a by simp only [SelfExt.baseChange, Iso.hom_inv_id_assoc]]
  infer_instance

end DKInequality.InfinitesimalTwist
