module

public import DKInequality.EulerLongExact
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! Euler pairings in linear pretriangulated categories. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

@[expose] public section
noncomputable section
namespace DKInequality

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear k]

abbrev HomFinite (X Y : C) := EulerFinite k (fun i : ℤ ↦ X ⟶ Y⟦i⟧)

def shiftBoth (X Y : C) (n : ℤ) : (X ⟶ Y) ≃ₗ[k] (X⟦n⟧ ⟶ Y⟦n⟧) :=
  LinearEquiv.ofBijective ((shiftFunctor C n).mapLinearMap k)
    ⟨(shiftFunctor C n).map_injective, (shiftFunctor C n).map_surjective⟩

def shiftOne (X Y : C) (i : ℤ) : (X ⟶ Y⟦i⟧) ≃ₗ[k] (X⟦(1 : ℤ)⟧ ⟶ Y⟦i+1⟧) :=
  (shiftBoth k X _ 1).trans
    (Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd C i 1).symm.app Y))

theorem shiftOne_comp {X Y Z : C} (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z⟦i⟧) :
    shiftOne k X Z i (f ≫ g) = f⟦(1 : ℤ)⟧' ≫ shiftOne k Y Z i g := by
  change (𝟙 _ ≫ (f ≫ g)⟦(1 : ℤ)⟧') ≫ _ = _ ≫ (𝟙 _ ≫ g⟦(1 : ℤ)⟧') ≫ _
  simp

variable [HasZeroObject C] [Pretriangulated C] (T : Triangle C) (hT : T ∈ distTriang C)
  (X : C)

include hT

theorem homEuler_triangle_left
    (h₁ : HomFinite k T.obj₁ X) (h₃ : HomFinite k T.obj₃ X) :
    HomFinite k T.obj₂ X ∧ homEuler k T.obj₂ X =
      homEuler k T.obj₁ X + homEuler k T.obj₃ X := by
  rw [add_comm]
  let f (i : ℤ) := Linear.leftComp k (X⟦i⟧) T.mor₂
  let g (i : ℤ) := Linear.leftComp k (X⟦i⟧) T.mor₁
  let δ (i : ℤ) := (Linear.leftComp k (X⟦i+1⟧) T.mor₃).comp
    (shiftOne k T.obj₁ X i).toLinearMap
  refine euler_long_exact f g δ ?_ ?_ ?_ h₃ h₁
  · intro i v
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := T.yoneda_exact₂ hT v hv
      exact ⟨w, hw.symm⟩
    · rintro ⟨w,rfl⟩
      exact (comp_distTriang_mor_zero₁₂_assoc T hT w).trans (Limits.zero_comp)
  · intro i v
    change T.mor₃ ≫ shiftOne k _ X i v = 0 ↔ _
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := T.rotate.rotate.yoneda_exact₂
        (rot_of_distTriang _ (rot_of_distTriang _ hT)) (shiftOne k _ X i v) hv
      change _ = (-T.mor₁⟦(1 : ℤ)⟧') ≫ w at hw
      refine ⟨(shiftOne k _ X i).symm (-w), (shiftOne k _ X i).injective ?_⟩
      change shiftOne k _ X i (T.mor₁ ≫ _) = _
      rw [shiftOne_comp, LinearEquiv.apply_symm_apply, hw, Preadditive.neg_comp,
        Preadditive.comp_neg]
    · rintro ⟨w,rfl⟩
      change T.mor₃ ≫ shiftOne k _ X i (T.mor₁ ≫ w) = _
      rw [shiftOne_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ T hT, zero_comp]
  · intro i v
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := T.yoneda_exact₃ hT v hv
      refine ⟨(shiftOne k _ X i).symm w, ?_⟩
      change T.mor₃ ≫ shiftOne k _ X i _ = v
      rw [LinearEquiv.apply_symm_apply, ← hw]
    · rintro ⟨w,rfl⟩
      change T.mor₂ ≫ T.mor₃ ≫ _ = _
      rw [← Category.assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp]

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] in
theorem shifted_coyoneda_exact (i : ℤ) :
    Function.Exact (Linear.rightComp k X (T.mor₁⟦i⟧')) (Linear.rightComp k X (T.mor₂⟦i⟧')) := by
  intro v
  change v ≫ T.mor₂⟦i⟧' = 0 ↔ ∃ w, w ≫ T.mor₁⟦i⟧' = v
  constructor
  · intro hv
    let e := (shiftFunctorCompIsoId C (-i) i (neg_add_cancel i)).app X
    obtain ⟨a, ha⟩ := (shiftFunctor C i).map_surjective
      (show (shiftFunctor C i).obj (X⟦-i⟧) ⟶ (shiftFunctor C i).obj T.obj₂ from e.hom ≫ v)
    have hz : a ≫ T.mor₂ = 0 := by
      apply (shiftFunctor C i).map_injective
      rw [Functor.map_comp, ha, Category.assoc, hv, comp_zero, Functor.map_zero]
    obtain ⟨b, rfl⟩ := T.coyoneda_exact₂ hT a hz
    refine ⟨e.inv ≫ b⟦i⟧', ?_⟩
    rw [Category.assoc, ← Functor.map_comp, ha, Iso.inv_hom_id_assoc]
  · rintro ⟨w, rfl⟩
    rw [Category.assoc, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT,
      Functor.map_zero, comp_zero]

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] in
theorem homEuler_triangle_right
    (h₁ : HomFinite k X T.obj₁) (h₃ : HomFinite k X T.obj₃) :
    HomFinite k X T.obj₂ ∧ homEuler k X T.obj₂ =
      homEuler k X T.obj₁ + homEuler k X T.obj₃ := by
  let f (i : ℤ) := Linear.rightComp k X (T.mor₁⟦i⟧')
  let g (i : ℤ) := Linear.rightComp k X (T.mor₂⟦i⟧')
  let e (i : ℤ) := shiftFunctorAdd' C 1 i (i+1) (add_comm _ _)
  let δ (i : ℤ) := Linear.rightComp k X (T.mor₃⟦i⟧' ≫ (e i).inv.app T.obj₁)
  refine euler_long_exact f g δ (shifted_coyoneda_exact k T hT X) ?_ ?_ h₁ h₃
  · intro i v
    change v ≫ T.mor₃⟦i⟧' ≫ (e i).inv.app T.obj₁ = 0 ↔ _
    rw [← Category.assoc, comp_eq_zero_iff_of_mono]
    exact shifted_coyoneda_exact k _ (rot_of_distTriang _ hT) X i v
  · intro i v
    have hex := shifted_coyoneda_exact k _ (rot_of_distTriang _
      (rot_of_distTriang _ hT)) X i (v ≫ (e i).hom.app T.obj₁)
    change (v ≫ (e i).hom.app T.obj₁) ≫ (-T.mor₁⟦(1 : ℤ)⟧')⟦i⟧' = 0 ↔
      ∃ w, w ≫ T.mor₃⟦i⟧' = v ≫ (e i).hom.app T.obj₁ at hex
    have hn : (e i).hom.app T.obj₁ ≫ T.mor₁⟦(1 : ℤ)⟧'⟦i⟧' =
        T.mor₁⟦i+1⟧' ≫ (e i).hom.app T.obj₂ := ((e i).hom.naturality T.mor₁).symm
    rw [Functor.map_neg, Preadditive.comp_neg, neg_eq_zero, Category.assoc, hn,
      ← Category.assoc, comp_eq_zero_iff_of_mono] at hex
    change v ≫ T.mor₁⟦i+1⟧' = 0 ↔ ∃ w, w ≫ T.mor₃⟦i⟧' ≫ (e i).inv.app T.obj₁ = v
    rw [hex]
    exact exists_congr fun w ↦ by
      rw [← Category.assoc, ← cancel_mono ((e i).hom.app T.obj₁), Category.assoc,
        Iso.inv_hom_id_app]
      exact iff_of_eq (congrArg (· = v ≫ (e i).hom.app T.obj₁) (Category.comp_id _).symm)

end DKInequality
