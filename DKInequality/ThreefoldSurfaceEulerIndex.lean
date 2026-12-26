module

public import DKInequality.ThreefoldSurfaceEulerTest
public import DKInequality.DivisorEuler

/-! Linear relations among all line twists of the Euler characteristic.
We use generic comparison of two rank-one sheaves to lower the dimension
of the support in each finite difference. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DerivedCategory
open scoped ZeroObject

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "𝔽" => ZMod 3

section Indexed

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k]
    {ι : Type*} (A : ι → C) (f : (ι → 𝔽) →+ 𝔽)

/-- An additive test on an indexed family of Euler pairings. -/
def indexed : ObjectProperty C := fun X ↦
  (∀ i, HomFinite k (A i) X) ∧ f (fun i ↦ (homEuler k (A i) X : 𝔽)) = 0

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
private theorem indexed_reindex {X Y : C} (h : indexed k A f X) (n : ℤ)
    (e : ∀ i (d : ℤ), (A i ⟶ X⟦d+n⟧) ≃ₗ[k] (A i ⟶ Y⟦d⟧)) : indexed k A f Y := by
  have hf i := (h.1 i).reindex n (e i)
  refine ⟨fun i ↦ (hf i).1, ?_⟩
  have he : (fun i ↦ (homEuler k (A i) Y : 𝔽)) =
      (n.negOnePow : ℤ) • (fun i ↦ (homEuler k (A i) X : 𝔽)) := by
    funext i
    rw [Pi.smul_apply, zsmul_eq_mul, (hf i).2, Int.cast_mul]
  rw [he, map_zsmul, h.2, smul_zero]

instance : (indexed k A f).IsClosedUnderIsomorphisms where
  of_iso e h := indexed_reindex k A f h 0 (fun _ d ↦
    Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd C d 0).app _ ≪≫
      (shiftFunctorZero C ℤ).app _ ≪≫ (shiftFunctor C d).mapIso e))

variable [HasZeroObject C] [Pretriangulated C]

instance : (indexed k A f).IsTriangulated where
  exists_zero := by
    have hz (T : C) : DivisiblePair k 1 T 0 := DivisiblePair.of_vanish fun i ↦
      ⟨fun x y ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt x y⟩
    refine ⟨0, isZero_zero _, fun i ↦ (hz _).1, ?_⟩
    have ht (T : C) (i : ℤ) : Subsingleton (T ⟶ (0 : C)⟦i⟧) :=
      ⟨fun x y ↦ ((shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_tgt x y⟩
    have h0 : (fun i ↦ (homEuler k (A i) 0 : 𝔽)) = 0 := by
      funext i
      simp [homEuler, Module.finrank_zero_of_subsingleton]
    rw [h0, map_zero]
  isStableUnderShiftBy n := ⟨fun X h ↦ indexed_reindex k A f h n (fun _ d ↦
    Linear.homCongr k (Iso.refl _) ((shiftFunctorAdd' C n d (d+n) (add_comm _ _)).app X))⟩
  toIsTriangulatedClosed₂ := .mk' (by
    intro T hT h₁ h₃
    have h i := homEuler_triangle_right k T hT (A i) (h₁.1 i) (h₃.1 i)
    refine ⟨fun i ↦ (h i).1, ?_⟩
    have he : (fun i ↦ (homEuler k (A i) T.obj₂ : 𝔽)) =
        (fun i ↦ (homEuler k (A i) T.obj₁ : 𝔽)) + (fun i ↦ (homEuler k (A i) T.obj₃ : 𝔽)) := by
      funext i
      rw [Pi.add_apply, (h i).2, Int.cast_add]
    rw [he, map_add, h₁.2, h₃.2, zero_add])

end Indexed

namespace Ambient

local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

variable {d : ℕ} (Y : SmoothProjectiveComplex (d+1))

abbrev Line := InvertibleSheaf Y.scheme
abbrev Functional := (Line Y → 𝔽) →+ 𝔽

/-- The index function of all line twists of a coefficient sheaf. -/
def values (M : Y.scheme.Modules) (L : Line Y) : 𝔽 :=
  sheafEuler Y L.dual.obj M

theorem values_iso {M N : Y.scheme.Modules} (e : M ≅ N) : values Y M = values Y N := by
  funext L
  exact congrArg Int.cast (sheafEuler_iso_right Y _ e)

theorem values_add {A B C : Y.scheme.Modules} [A.IsFinitePresentation]
    [C.IsFinitePresentation] (h : CartierRestriction.Extension A B C) :
    values Y B = values Y A + values Y C := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension (d+1) (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  obtain ⟨u,v,w,hs⟩ := h
  funext L
  have : SheafOfModules.isInvertible Y.scheme L.dual.obj := L.dual.property
  let S := singleFunctor Y.scheme.Modules 0
  have he : sheafEuler Y L.dual.obj B = sheafEuler Y L.dual.obj A + sheafEuler Y L.dual.obj C :=
    (homEuler_triangle_right ℂ _ hs.singleTriangle_distinguished (S.obj L.dual.obj)
      (single_homFinite ℂ (d+1) (Nat.succ_pos _) L.dual.obj A)
      (single_homFinite ℂ (d+1) (Nat.succ_pos _) L.dual.obj C)).2
  simp only [values, he, Int.cast_add, Pi.add_apply]

variable (f : Functional Y)

/-- An index relation on a prescribed support locus reduces to line bundles
restricted to its integral closed subschemes. -/
theorem index_on_support (D : Set Y.scheme)
    (h : ∀ x ∈ D, ∀ L : Line Y, let i := (pointIdeal x).subschemeι
      f (values Y ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))) = 0)
    (M : Y.scheme.Modules) [M.IsFinitePresentation]
    (hs : ∀ x, Nontrivial (M.presheaf.stalk x) → x ∈ D) : f (values Y M) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension (d+1) (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  let S := singleFunctor Y.scheme.Modules 0
  let P := indexed ℂ (fun L : Line Y ↦ S.obj L.dual.obj) f
  suffices P (S.obj M) from this.2
  refine of_supported_integral_subschemes P D ?_ M hs
  intro x hx L
  let i := (pointIdeal x).subschemeι
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  refine ⟨fun K ↦ ?_, h x hx L⟩
  have : SheafOfModules.isInvertible Y.scheme K.dual.obj := K.dual.property
  exact single_homFinite ℂ (d+1) (Nat.succ_pos _) K.dual.obj
    ((pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj))

/-- A functional kills all coefficients supported in codimension at least n. -/
def Vanishes (n : ℕ) : Prop :=
  ∀ (M : Y.scheme.Modules) [M.IsFinitePresentation],
    (∀ y, Nontrivial (M.presheaf.stalk y) → n ≤ Order.coheight y) → f (values Y M) = 0

section Comparison
variable {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ Y.scheme) [IsClosedImmersion i]
    {n : ℕ} (hi : n ≤ Order.coheight (i (genericPoint X))) (h : Vanishes Y f (n+1))

include hi h in
private theorem zero_on_boundary (M : X.Modules) [M.IsFinitePresentation] (hm : rank M = 0) :
    f (values Y ((pushforward i).obj M)) = 0 := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : SmoothOfRelativeDimension (d+1) Y.toBase := Y.smoothDimension
  apply h
  intro y hy
  obtain ⟨x,hx,rfl⟩ := support_pushforward i M hy
  have hne : x ≠ genericPoint X := by
    intro he
    subst x
    exact (rank_pos_of_generic M hx).ne' hm
  have hlt : i x < i (genericPoint X) := by
    have hs : i x ≤ i (genericPoint X) := (genericPoint_specializes x).map i.continuous
    exact ⟨hs, fun hs' ↦ hne (i.isClosedEmbedding.injective (Specializes.antisymm hs' hs).eq)⟩
  have hfin : Order.coheight (i (genericPoint X)) < ⊤ :=
    (coheight_le_of_relativeDimensionLE_of_field (d := d+1) Y.toBase _).trans_lt (ENat.natCast_lt_top (d+1))
  rw [Nat.cast_add, Nat.cast_one]
  exact (ENat.add_one_le_iff (ENat.natCast_lt_top n).ne).mpr
    (hi.trans_lt (Order.coheight_strictAnti hlt hfin))

include hi h in
private theorem compare_map {A B : X.Modules} [A.IsFinitePresentation] [B.IsFinitePresentation]
    (ha : rank A = 1) (hb : rank B = 1) (u : A ⟶ B) (hu : (fiber X).map u ≠ 0) :
    f (values Y ((pushforward i).obj A)) = f (values Y ((pushforward i).obj B)) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ Y.toBase)
  obtain ⟨K,I,Q,hK,hI,hQ,hk,hq,s,t⟩ := rank_push_cut i u hu ha
  rw [values_add Y s, values_add Y t, map_add, map_add, zero_on_boundary Y f i hi h K hk,
    zero_on_boundary Y f i hi h Q (by omega), zero_add, add_zero]

include hi h in
/-- Modulo indices of sheaves of smaller support, all rank-one sheaves
on an integral subscheme give the same value. -/
theorem compare_rank_one (A B : X.Modules) [A.IsFinitePresentation] [B.IsFinitePresentation]
    (ha : rank A = 1) (hb : rank B = 1) :
    f (values Y ((pushforward i).obj A)) = f (values Y ((pushforward i).obj B)) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  obtain ⟨L,⟨u,hu⟩,⟨v,hv⟩⟩ := exists_common_line_map i A B (by omega) (by omega)
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  have hL : rank ((Scheme.Modules.pullback i).obj L.obj) = 1 := by
    rw [← InvertibleSheaf.pullback_obj_obj, rank_line]
  exact (compare_map Y f i hi h hL ha u hu).symm.trans (compare_map Y f i hi h hL hb v hv)

end Comparison

end Ambient
end DKInequality.SurfaceEuler
