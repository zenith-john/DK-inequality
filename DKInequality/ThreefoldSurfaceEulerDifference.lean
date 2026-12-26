module

public import DKInequality.ThreefoldSurfaceEulerIndex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite differences of the Euler index on a smooth complex projective
threefold. Each difference lowers the required codimension by one, so the
third difference takes the same value on every rank-one coefficient. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ENat

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler.Ambient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "𝔽" => ZMod 3
section Positive
variable {d : ℕ} (Y : SmoothProjectiveComplex (d+1))
local notation "O" => 𝟙_ Y.scheme.Modules

theorem values_eq (M : Y.scheme.Modules) [M.IsFinitePresentation] (L : Line Y) :
    values Y M L = (eulerCharBelow ℂ Y.scheme (L.obj ⊗ M) (d+2) : 𝔽) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj L.dual
  have hL : LineBundleClass.mk L.dual.dual = LineBundleClass.mk L := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  have he : E.dual.obj = L.dual.dual.obj := by
    rw [InvertibleSheaf.dual_obj, FiniteLocallyFreeSheaf.dual_obj]
    rfl
  unfold values
  apply congrArg Int.cast
  refine (bundle_sheafEuler Y E M).trans ?_
  rw [he]
  exact eulerCharBelow_congr ℂ ((tensorRight M).mapIso e) _

variable (H : Line Y)

/-- The difference in the line bundle direction H. -/
def diff (f : Functional Y) : Functional Y where
  toFun g := f g - f (fun L ↦ g (L.tensorProduct H))
  map_zero' := by
    change f 0 - f 0 = 0
    exact sub_self _
  map_add' g h := by
    change f (g + h) - f ((fun L ↦ g (L.tensorProduct H)) + (fun L ↦ h (L.tensorProduct H))) = _
    rw [map_add, map_add]
    ring

theorem values_twist (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    (fun L : Line Y ↦ values Y M (L.tensorProduct H)) = values Y (H.obj ⊗ M) := by
  have : SheafOfModules.isInvertible Y.scheme H.obj := H.property
  have : (H.obj ⊗ M).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := Y.scheme.sheaf)
      (M := H.obj) (N := M)
  funext L
  rw [values_eq, values_eq]
  exact congrArg Int.cast (eulerCharBelow_congr ℂ
    ((tensorRight M).mapIso (L.tensorProductObjIso H) ≪≫ α_ L.obj H.obj M) _)

private theorem twisted_image {X : Scheme.{0}} (i : X ⟶ Y.scheme)
    (L : Line Y) :
    Nonempty (H.obj ⊗ (pushforward i).obj ((Scheme.Modules.pullback i).obj L.obj) ≅
      (pushforward i).obj ((Scheme.Modules.pullback i).obj (H.tensorProduct L).obj)) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj H
  let G := Scheme.Modules.pullback i
  have h : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj = G.obj H.obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj i E
  refine ⟨(FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app (G.obj L.obj) ≪≫
    (pushforward i).mapIso ?_⟩
  change ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ⊗ G.obj L.obj ≅ _
  rw [h]
  exact ((pullbackTensorLeftIso i H.obj).app L.obj).symm ≪≫ G.mapIso (H.tensorProductObjIso L).symm

/-- Every finite difference makes the vanishing assertion valid for
one more stratum of the codimension filtration. -/
theorem diff_vanishes {f : Functional Y} {n : ℕ} (h : Vanishes Y f (n+1)) :
    Vanishes Y (diff Y H f) n := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : IsProper Y.toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  intro M hM hs
  refine index_on_support Y (diff Y H f) {x | n ≤ Order.coheight x} ?_ M hs
  intro x hx L
  let i := (pointIdeal x).subschemeι
  let G := Scheme.Modules.pullback i
  have hg : i (genericPoint (pointIdeal x).subscheme) ≤ x :=
    specializes_iff_mem_closure.mpr ((pointIdeal x).range_subschemeι.le
      ⟨genericPoint (pointIdeal x).subscheme,rfl⟩)
  have hi : n ≤ Order.coheight (i (genericPoint (pointIdeal x).subscheme)) :=
    le_trans hx (Order.coheight_anti hg)
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  have : SheafOfModules.isInvertible Y.scheme (H.tensorProduct L).obj :=
    (H.tensorProduct L).property
  let N := (pushforward i).obj (G.obj L.obj)
  change f (values Y N) - f (fun K ↦ values Y N (K.tensorProduct H)) = 0
  obtain ⟨e⟩ := twisted_image Y H i L
  rw [values_twist, values_iso Y e, sub_eq_zero]
  refine compare_rank_one Y f i hi h (G.obj L.obj) (G.obj (H.tensorProduct L).obj) ?_ ?_
  · dsimp only [G]
    rw [← InvertibleSheaf.pullback_obj_obj, rank_line]
  · dsimp only [G]
    rw [← InvertibleSheaf.pullback_obj_obj, rank_line]

/-- Evaluation at the trivial twist. -/
def value₀ : Functional Y where
  toFun g := g (InvertibleSheaf.trivial Y.scheme)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem value₀_eq (M : Y.scheme.Modules) [M.IsFinitePresentation] :
    value₀ Y (values Y M) = (eulerCharBelow ℂ Y.scheme M (d+2) : 𝔽) := by
  change values Y M (InvertibleSheaf.trivial Y.scheme) = _
  rw [values_eq]
  exact congrArg Int.cast (eulerCharBelow_congr ℂ
    ((tensorRight M).mapIso (InvertibleSheaf.trivialObjIsoUnit _) ≪≫ λ_ M) _)

theorem vanishes_above_dimension (f : Functional Y) : Vanishes Y f (d+2) := by
  have : SmoothOfRelativeDimension (d+1) Y.toBase := Y.smoothDimension
  intro M hM hs
  refine index_on_support Y f {x | (d+2 : ℕ) ≤ Order.coheight x} ?_ M hs
  intro x hx
  have hh : ((d+2 : ℕ) : ℕ∞) ≤ ((d+1 : ℕ) : ℕ∞) :=
    le_trans hx (coheight_le_of_relativeDimensionLE_of_field (d := d+1) Y.toBase x)
  have : d+2 ≤ d+1 := by exact_mod_cast hh
  omega

private theorem cube (a b c d : 𝔽) :
    ((a - b) - (b - c)) - ((b - c) - (c - d)) = a - d := by
  have h : (3 : 𝔽) = 0 := by decide
  linear_combination (c - b) * h

theorem third_diff_eq (I : Line Y) (hI : LineBundleClass.mk I = LineBundleClass.mk H ^ 3)
    (L : Line Y) :
    diff Y H (diff Y H (diff Y H (value₀ Y))) (values Y L.obj) =
      (eulerCharBelow ℂ Y.scheme L.obj (d+2) : 𝔽) -
      (eulerCharBelow ℂ Y.scheme (I.obj ⊗ L.obj) (d+2) : 𝔽) := by
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  let T := InvertibleSheaf.trivial Y.scheme
  let U := T.tensorProduct H
  let V := U.tensorProduct H
  let W := V.tensorProduct H
  let v := values Y L.obj
  have hw : LineBundleClass.mk W = LineBundleClass.mk I := by
    simp only [W,V,U,T,LineBundleClass.mk_tensorProduct, LineBundleClass.mk_trivial, hI]
    rw [one_mul, pow_succ, pow_two]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hw
  refine (cube (v T) (v U) (v V) (v W)).trans ?_
  refine congrArg₂ HSub.hSub (value₀_eq Y L.obj) ?_
  change values Y L.obj W = _
  rw [values_eq]
  exact congrArg Int.cast (eulerCharBelow_congr ℂ ((tensorRight L.obj).mapIso e) _)

end Positive

/-- On any smooth projective complex surface, tensoring with a cube
preserves the Euler characteristic modulo three. -/
theorem cube_invariant (S : SmoothProjectiveComplex 2) (H I L : InvertibleSheaf S.scheme)
    (hI : LineBundleClass.mk I = LineBundleClass.mk H ^ 3) :
    (eulerCharBelow ℂ S.scheme (I.obj ⊗ L.obj) 3 : 𝔽) =
    (eulerCharBelow ℂ S.scheme L.obj 3 : 𝔽) := by
  have h₁ := diff_vanishes S H (n := 2) (vanishes_above_dimension S (value₀ S))
  have h₂ := diff_vanishes S H (n := 1) h₁
  have h₃ := diff_vanishes S H (n := 0) h₂
  have : SheafOfModules.isInvertible S.scheme L.obj := L.property
  have h := h₃ L.obj (by simp)
  rw [third_diff_eq S H I hI L] at h
  exact (sub_eq_zero.mp h).symm

variable (Y : SmoothProjectiveComplex 3) (H : Line Y)

theorem vanishes_four (f : Functional Y) : Vanishes Y f 4 :=
  vanishes_above_dimension Y f

/-- The third difference of the Euler characteristic is independent of
the coefficient line. -/
theorem third_diff (L K : Line Y) :
    diff Y H (diff Y H (diff Y H (value₀ Y))) (values Y L.obj) =
    diff Y H (diff Y H (diff Y H (value₀ Y))) (values Y K.obj) := by
  have h₁ := diff_vanishes Y H (n := 3) (vanishes_four Y (value₀ Y))
  have h₂ := diff_vanishes Y H (n := 2) h₁
  have h₃ := diff_vanishes Y H (n := 1) h₂
  have : SheafOfModules.isInvertible Y.scheme L.obj := L.property
  have : SheafOfModules.isInvertible Y.scheme K.obj := K.property
  have h := compare_rank_one Y _ (𝟙 Y.scheme) (n := 0) (by simp) h₃
    L.obj K.obj (rank_line L) (rank_line K)
  rw [values_iso Y ((pushforwardId Y.scheme).app L.obj),
    values_iso Y ((pushforwardId Y.scheme).app K.obj)] at h
  exact h

/-- In characteristic three the third difference equals the difference
by the cube. Its value on any line equals its value on the unit. -/
theorem cubic_index (I : Line Y) (hI : LineBundleClass.mk I = LineBundleClass.mk H ^ 3)
    (L K : Line Y) :
    (eulerCharBelow ℂ Y.scheme L.obj 4 : 𝔽) -
      (eulerCharBelow ℂ Y.scheme (I.obj ⊗ L.obj) 4 : 𝔽) =
    (eulerCharBelow ℂ Y.scheme K.obj 4 : 𝔽) -
      (eulerCharBelow ℂ Y.scheme (I.obj ⊗ K.obj) 4 : 𝔽) := by
  rw [← third_diff_eq Y H I hI L, ← third_diff_eq Y H I hI K, third_diff Y H L K]

end DKInequality.SurfaceEuler.Ambient
