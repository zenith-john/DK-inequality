module

public import DKInequality.ThreefoldNegativePowersPencil
public import DKInequality.ThreefoldNegativePowersFactors
import Mathlib.Tactic.Abel

/-! Detection of degree-three cohomology classes by multiplication maps. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {X : Scheme.{0}}

theorem cohomology_comp {L M N : X.Modules} (f : L ⟶ M) (g : M ⟶ N) (z : Cohomology L 3) :
    cohomologyMap (f ≫ g) 3 z = cohomologyMap g 3 (cohomologyMap f 3 z) := by
  have h := ConcreteCategory.congr_hom ((cohomologyFunctor X 3).map_comp f g) z
  rw [cohomologyFunctor_map, cohomologyFunctor_map, cohomologyFunctor_map] at h
  exact h

/-- All morphisms from the first line to the second line jointly detect H³. -/
def Joint (a b : LineBundleClass X) : Prop :=
  ∀ (L M : InvertibleSheaf X), LineBundleClass.mk L = a → LineBundleClass.mk M = b →
    ∀ z : Cohomology L.obj 3, (∀ f : L.obj ⟶ M.obj, cohomologyMap f 3 z = 0) → z = 0

theorem Joint.trans {a b c : LineBundleClass X} (h : Joint a b) (h' : Joint b c) :
    Joint a c := by
  intro L N hL hN z hz
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective b
  refine h L M hL hM z fun f ↦ h' M N hM hN _ fun g ↦ ?_
  rw [← cohomology_comp, hz]

theorem cohomology_iso_zero {L M : X.Modules} (e : L ≅ M) (z : Cohomology L 3)
    (h : cohomologyMap e.hom 3 z = 0) : z = 0 := by
  have he := cohomology_comp e.hom e.inv z
  rw [h, map_zero, e.hom_inv_id] at he
  have h' := ConcreteCategory.congr_hom ((cohomologyFunctor X 3).map_id L) z
  rw [cohomologyFunctor_map] at h'
  exact h'.symm.trans he

theorem Joint.refl (a : LineBundleClass X) : Joint a a := by
  intro L M hL hM z hz
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (hL.trans hM.symm)
  exact cohomology_iso_zero e z (hz _)

private theorem vanish_pair {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ AddCommGrpCat.{0}) [F.Additive] {A B : C} (s t : A ⟶ B) (z : F.obj A)
    (hs : F.map s z = 0) (ht : F.map t z = 0) :
    F.map (biprod.lift s t) z = 0 := by
  rw [biprod.lift_eq, F.map_add, F.map_comp, F.map_comp]
  change F.map biprod.inl (F.map s z) + F.map biprod.inr (F.map t z) = 0
  rw [hs, ht, map_zero, map_zero, zero_add]

/-- The pencil argument. If the twice-twisted term has no H², multiplication
by the two generating sections is jointly injective on H³. -/
theorem joint_pencil (a b : LineBundleClass X) (T : InvertibleSheaf X)
    (s t : LineSection T) (hst : lineSectionOpen s ⊔ lineSectionOpen t = ⊤)
    (hb : b = a * LineBundleClass.mk T)
    (h₂ : ∀ N : InvertibleSheaf X, LineBundleClass.mk N = b * LineBundleClass.mk T →
      Subsingleton (Cohomology N.obj 2)) :
    Joint a b := by
  intro L M hL hM z hz
  have he : LineBundleClass.mk (L.tensorProduct T) = LineBundleClass.mk M := by
    rw [LineBundleClass.mk_tensorProduct, hL, hM, hb]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  let u : L.obj ⊗ T.obj ≅ M.obj := (L.tensorProductObjIso T).symm ≪≫ e
  let K := L.tensorProduct (T.tensorProduct T)
  have hK : LineBundleClass.mk K = b * LineBundleClass.mk T := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, hL, hb, mul_assoc]
  let d : K.obj ≅ L.obj ⊗ (T.obj ⊗ T.obj) := L.tensorProductObjIso _ ≪≫
    (tensorLeft L.obj).mapIso (T.tensorProductObjIso T)
  obtain ⟨g, w, h⟩ := pencil_exact s t hst
  let S := (ShortComplex.mk _ _ w).map (tensorLeft L.obj)
  have : SheafOfModules.isInvertible X L.obj := L.property
  have hs : S.ShortExact := shortExact_map_tensorLeft L.obj h
  have hS : Subsingleton (Cohomology S.X₃ 2) :=
    @Function.Injective.subsingleton _ _ _
      ((cohomologyFunctor _ 2).mapIso d).symm.addCommGroupIsoToAddEquiv.injective (h₂ K hK)
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let adj : tensorLeft E.dual.obj ⊣ tensorLeft L.obj := tensorLeftAdjunction E.obj E.dual.obj
  have : PreservesLimits (tensorLeft L.obj) := adj.rightAdjoint_preservesLimits
  have : (tensorLeft L.obj).Additive := Functor.additive_of_preserves_binary_products _
  let F := tensorLeft L.obj ⋙ cohomologyFunctor X 3
  let z' := cohomologyMap (ρ_ L.obj).inv 3 z
  have hu (r : LineSection T) : F.map r z' = 0 := by
    have hv := hz ((ρ_ L.obj).inv ≫ (tensorLeft L.obj).map r ≫ u.hom)
    rw [cohomology_comp, cohomology_comp] at hv
    have h₀ := cohomology_iso_zero u _ hv
    change (cohomologyFunctor X 3).map ((tensorLeft L.obj).map r) z' = 0
    rw [cohomologyFunctor_map]
    exact h₀
  have hz' : cohomologyMap S.f 3 z' = 0 := by
    have h' := vanish_pair F s t z' (hu s) (hu t)
    change (cohomologyFunctor X 3).map S.f z' = 0 at h'
    rw [cohomologyFunctor_map] at h'
    exact h'
  obtain ⟨x,hx⟩ := (exact_cohomologyδ_cohomologyMap hs 2 3 rfl z').mp hz'
  apply cohomology_iso_zero (ρ_ L.obj).symm z
  exact hx.symm.trans ((congrArg _ (Subsingleton.elim x 0)).trans (map_zero _))

end DKInequality.ThreefoldNegativePowers
