module

public import DKInequality.ExceptionalTwist
public import DKInequality.BundleHomEuler
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! A family of connecting maps detecting independent first-order deformations. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

def Lifts {A B D : C} (f : A ⟶ D) (b : B ⟶ D) : Prop :=
  ∃ g : A ⟶ B, f = g ≫ b

omit [Abelian C] [HasDerivedCategory C] in
theorem Lifts.congr {A B D A' B' D' : C} {f : A ⟶ D} {b : B ⟶ D}
    (h : Lifts f b) (i : A ≅ A') (j : B ≅ B') (l : D ≅ D')
    (f' : A' ⟶ D') (b' : B' ⟶ D')
    (hf : f ≫ l.hom = i.hom ≫ f') (hb : b ≫ l.hom = j.hom ≫ b') :
    Lifts f' b' := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨i.inv ≫ g ≫ j.hom, ?_⟩
  rw [Category.assoc, Category.assoc, ← hb, ← Category.assoc g, hf, i.inv_hom_id_assoc]

variable {F G H : C ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]

abbrev onComplex {U V : C ⥤ C} [U.Additive] [V.Additive] (f : U ⟶ V)
    (K : CochainComplex C ℤ) :=
  (NatTrans.mapHomologicalComplex f (ComplexShape.up ℤ)).app K

theorem lifts_on_homology (f : F ⟶ H) (b : G ⟶ H) (K : CochainComplex C ℤ)
    (h : Lifts (Q.map (onComplex f K)) (Q.map (onComplex b K))) (n : ℤ) :
    Lifts (f.app (K.homology n)) (b.app (K.homology n)) := by
  obtain ⟨g,hg⟩ := h
  have hl : Lifts ((homologyFunctor C n).map (Q.map (onComplex f K)))
      ((homologyFunctor C n).map (Q.map (onComplex b K))) :=
    ⟨(homologyFunctor C n).map g, by rw [hg, Functor.map_comp]⟩
  have hm : Lifts (ShortComplex.homologyMap ((K.sc n).mapNatTrans f))
      (ShortComplex.homologyMap ((K.sc n).mapNatTrans b)) :=
    hl.congr ((homologyFunctorFactors C n).app _) ((homologyFunctorFactors C n).app _)
      ((homologyFunctorFactors C n).app _) _ _
      (homologyFunctorFactors_hom_naturality _ n) (homologyFunctorFactors_hom_naturality _ n)
  change Lifts (f.app (K.sc n).homology) (b.app (K.sc n).homology)
  apply hm.congr ((K.sc n).mapHomologyIso F) ((K.sc n).mapHomologyIso G)
    ((K.sc n).mapHomologyIso H)
  · rw [NatTrans.app_homology, Iso.hom_inv_id_assoc]
  · rw [NatTrans.app_homology, Iso.hom_inv_id_assoc]

variable {k : Type*} [Field k] [Linear k C]

def onComplexLinear (k : Type*) [Field k] [Linear k C] (K : CochainComplex C ℤ) :
    (F ⟶ H) →ₗ[k] (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      Q.obj ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) where
  toFun f := Q.map (onComplex f K)
  map_add' f g := by
    rw [← Functor.map_add]
    rfl
  map_smul' r f := by
    change _ = r • Q.map _
    rw [← Functor.map_smul]
    rfl

/-- If d independent maps into the quotient are detected on one homology
object modulo lifts, the original complex has at least d first-order
self-deformations. No representability of a derived functor is assumed. -/
theorem le_self_ext (a : F ⟶ G) (b : G ⟶ H) (e : F ≅ 𝟭 C)
    (w : ∀ A, a.app A ≫ b.app A = 0)
    (hs : ∀ A, (ShortComplex.mk _ _ (w A)).ShortExact)
    {d : ℕ} (u : (Fin d → k) →ₗ[k] (F ⟶ H))
    (P : DerivedCategory C) (hf : Module.Finite k (P ⟶ P⟦(1 : ℤ)⟧)) (n : ℤ)
    (hu : ∀ x, Lifts ((u x).app ((homologyFunctor C n).obj P))
      (b.app ((homologyFunctor C n).obj P)) → x = 0) :
    d ≤ Module.finrank k (P ⟶ P⟦(1 : ℤ)⟧) := by
  let K := Q.objPreimage P
  let S := ShortComplex.mk (onComplex a K) (onComplex b K)
    (by apply HomologicalComplex.hom_ext; intro i; exact w (K.X i))
  have hS : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact S fun i ↦ hs (K.X i)
  let eK : S.X₁ ≅ K := (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).app K
  let eP : Q.obj S.X₁ ≅ P := Q.mapIso eK ≪≫ Q.objObjPreimageIso P
  let T := triangleOfSES hS
  let z : (Fin d → k) →ₗ[k] (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
    (Linear.rightComp k T.obj₁ T.mor₃).comp ((onComplexLinear k K).comp u)
  have hz : Function.Injective z := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hl : Lifts (Q.map (onComplex (u x) K)) (Q.map (onComplex b K)) :=
      T.coyoneda_exact₃ (triangleOfSES_distinguished hS) _ hx
    let i : K.homology n ≅ (homologyFunctor C n).obj P :=
      (homologyFunctorFactors C n).symm.app K ≪≫ (homologyFunctor C n).mapIso (Q.objObjPreimageIso P)
    exact hu x ((lifts_on_homology (u x) b K hl n).congr
      (F.mapIso i) (G.mapIso i) (H.mapIso i) _ _
      ((u x).naturality i.hom).symm (b.naturality i.hom).symm)
  let l := Linear.homCongr k eP ((shiftFunctor _ (1 : ℤ)).mapIso eP)
  have ht := LinearMap.finrank_le_finrank_of_injective
    (f := l.toLinearMap.comp z) (l.injective.comp hz)
  simpa only [Module.finrank_fin_fun] using ht

end DKInequality.InfinitesimalTwist
