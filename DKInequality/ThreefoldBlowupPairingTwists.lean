module

public import DKInequality.ThreefoldBlowupPairingCurve
import all DKInequality.ThreefoldTarget

/-! Exceptional divisor twists in both arguments of the Euler form. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.SurfaceEuler.Blowup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "B" => threefoldBlownUpBase o
local notation "D" => threefoldExceptional o
local notation "j" => threefoldExceptionalι o
local notation "g" => threefoldBaseBlowupMap o
local notation "π" => threefoldExceptionalProjection o
local notation "I" => threefoldExceptionalIdealLine o
local notation "J" => (threefoldExceptionalIdealLine o).dual
local notation "O" => 𝟙_ (B).Modules
local notation "X" => blownUp σ o
local notation "S" => threefoldSurface σ
local notation "P" => Scheme.Modules.pullback (g)
local notation "𝔽" => ZMod 3


local instance (T : Scheme.{0}) : HasDerivedCategory T.Modules :=
  HasDerivedCategory.standard T.Modules

local instance (T : Scheme.{0}) [T.Over (Spec (.of ℂ))] : Linear ℂ T.Modules :=
  schemeGroundFieldLinear (T ↘ Spec (.of ℂ))

abbrev χ (M : (B).Modules) := sheafEuler (X) (O) M
local notation "Z" => χ σ o

theorem χ_eq (M : (B).Modules) [M.IsFinitePresentation] :
    (Z) M = threefoldBaseEuler o M := unit_value (X) M

theorem χ_iso {M N : (B).Modules} (e : M ≅ N) : (Z) M = (Z) N :=
  sheafEuler_iso_right (X) _ e

theorem χ_add {A B' C : (B).Modules} [A.IsFinitePresentation] [C.IsFinitePresentation]
    (h : CartierRestriction.Extension A B' C) : (Z) B' = (Z) A + (Z) C := by
  let _ : (B).Over (Spec (.of ℂ)) := ⟨(X).toBase⟩
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  have : (X).scheme.IsProjectiveOver ℂ := (X).projective
  have : SmoothOfRelativeDimension 2 ((X).scheme ↘ Spec (.of ℂ)) := (X).smoothDimension
  obtain ⟨u,v,w,hs⟩ := h
  let T := DerivedCategory.singleFunctor (X).scheme.Modules 0
  exact (homEuler_triangle_right ℂ _ hs.singleTriangle_distinguished (T.obj (O))
    (single_homFinite ℂ 2 (by decide) (O) A) (single_homFinite ℂ 2 (by decide) (O) C)).2

theorem χ_push (M : (D).Modules) [M.IsFinitePresentation] :
    letI : (D).Over (Spec (.of ℂ)) := ⟨π⟩
    (Z) ((pushforward (j)).obj M) = eulerCharBelow ℂ (D) M 2 := by
  let L : InvertibleSheaf (B) := ⟨(O), inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree (B)).obj L
  let Y := exceptional σ o
  let _ : (D).Over (Spec (.of ℂ)) := ⟨π⟩
  have hj : (j) ≫ (X).toBase = Y.toBase := threefoldExceptionalToField_eq_projection o
  refine (sheafEuler_restrict (X) Y (j) hj E M).trans ?_
  refine (sheafEuler_iso_left Y (pullbackObjUnitIso (j)) M).trans ?_
  let L' : InvertibleSheaf (D) := ⟨𝟙_ (D).Modules, inferInstance⟩
  let E' := (InvertibleSheaf.toFiniteLocallyFree (D)).obj L'
  have e : E'.dual.obj ≅ 𝟙_ (D).Modules :=
    (λ_ E'.dual.obj).symm ≪≫ L'.evaluationDualIsoSheaf
  exact (bundle_sheafEuler Y E' M).trans (eulerCharBelow_congr ℂ
    ((tensorRight M).mapIso e ≪≫ λ_ M) _)

omit [IsIntegral (S)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
private theorem divisor_sequence (E : FiniteLocallyFreeSheaf (B)) :
    CartierRestriction.Extension ((I).obj ⊗ E.obj) E.obj
      ((pushforward (j)).obj ((Scheme.Modules.pullback (j)).obj E.obj)) := by
  let A := (CoherentDerived.closedSequence (j)).map (tensorLeft E.obj)
  have hA : A.ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft E.obj (CoherentDerived.closedSequence_shortExact (j))
  have h : CartierRestriction.Extension A.X₁ A.X₂ A.X₃ := ⟨A.f,A.g,A.zero,hA⟩
  have e : (j).ker.sheaf ≅ (I).obj := by
    rw [threefoldExceptionalι, Scheme.IdealSheafData.ker_subschemeι, threefoldExceptionalIdealLine,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
  exact h.transport ((tensorLeft E.obj).mapIso e ≪≫ β_ E.obj (I).obj)
    (ρ_ E.obj) (CoherentDerived.tensorClosedIso (j) E)

theorem χ_I_tensor (E : FiniteLocallyFreeSheaf (B)) :
    (Z) ((I).obj ⊗ E.obj) = (Z) E.obj - onCurve σ o E.obj := by
  let _ : (B).Over (Spec (.of ℂ)) := ⟨(X).toBase⟩
  have : IsProper (X).toBase := by
    have : (X).scheme.IsProjectiveOver ℂ := (X).projective
    exact Scheme.IsProjectiveOver.isProper ℂ
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian (X).toBase
  let T := (InvertibleSheaf.toFiniteLocallyFree (B)).obj (I)
  have : ((I).obj ⊗ E.obj).IsFinitePresentation := (T ⊗ E).property.2
  have h := χ_add σ o (divisor_sequence σ o E)
  exact eq_sub_of_add_eq ((congrArg ((Z) ((I).obj ⊗ E.obj) + ·)
    (χ_push σ o ((Scheme.Modules.pullback (j)).obj E.obj)).symm).trans h.symm)

theorem χ_J_tensor (E : FiniteLocallyFreeSheaf (B)) :
    (Z) ((J).obj ⊗ E.obj) = (Z) E.obj + onCurve σ o ((J).obj ⊗ E.obj) := by
  let T := (InvertibleSheaf.toFiniteLocallyFree (B)).obj (J)
  have h := χ_I_tensor σ o (T ⊗ E)
  have e : (I).obj ⊗ ((J).obj ⊗ E.obj) ≅ E.obj := by
    rw [InvertibleSheaf.dual_obj]
    exact (α_ _ _ _).symm ≪≫ (tensorRight E.obj).mapIso (I).evaluationDualIsoSheaf ≪≫ λ_ _
  exact (eq_sub_iff_add_eq.mp ((χ_iso σ o e).symm.trans h)).symm

/-- Pairing out of the negative exceptional line. -/
theorem I_pair (E : FiniteLocallyFreeSheaf (B)) :
    sheafEuler (X) (I).obj E.obj = (Z) E.obj + onCurve σ o ((J).obj ⊗ E.obj) := by
  let T := (InvertibleSheaf.toFiniteLocallyFree (B)).obj (I)
  let U := (InvertibleSheaf.toFiniteLocallyFree (B)).obj (J)
  have : ((J).obj ⊗ E.obj).IsFinitePresentation := (U ⊗ E).property.2
  have he : T.dual.obj = (J).obj := by
    rw [FiniteLocallyFreeSheaf.dual_obj, InvertibleSheaf.dual_obj]
    rfl
  rw [← χ_J_tensor, χ_eq]
  refine (bundle_sheafEuler (X) T E.obj).trans ?_
  rw [he]
  rfl

/-- Pairing out of the positive exceptional line. -/
theorem J_pair (E : FiniteLocallyFreeSheaf (B)) :
    sheafEuler (X) (J).obj E.obj = (Z) E.obj - onCurve σ o E.obj := by
  let T := (InvertibleSheaf.toFiniteLocallyFree (B)).obj (J)
  let U := (InvertibleSheaf.toFiniteLocallyFree (B)).obj (I)
  have : ((I).obj ⊗ E.obj).IsFinitePresentation := (U ⊗ E).property.2
  have he : T.dual.obj = (J).dual.obj := by
    rw [FiniteLocallyFreeSheaf.dual_obj, InvertibleSheaf.dual_obj]
    rfl
  have hL : LineBundleClass.mk (J).dual = LineBundleClass.mk (I) := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  rw [← χ_I_tensor, χ_eq]
  refine (bundle_sheafEuler (X) T E.obj).trans ?_
  rw [he]
  let _ : (B).Over (Spec (.of ℂ)) := ⟨(X).toBase⟩
  exact eulerCharBelow_congr ℂ ((tensorRight E.obj).mapIso e) 3

theorem χ_I : (Z) (I).obj = (Z) (O) - 1 := by
  let L : InvertibleSheaf (B) := ⟨(O),inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree (B)).obj L
  have h : (Z) ((I).obj ⊗ (O)) = (Z) (O) - onCurve σ o (O) := χ_I_tensor σ o E
  rw [χ_iso σ o (ρ_ _), onCurve_unit] at h
  exact h

theorem χ_J : (Z) (J).obj = (Z) (O) := by
  let L : InvertibleSheaf (B) := ⟨(O),inferInstance⟩
  let E := (InvertibleSheaf.toFiniteLocallyFree (B)).obj L
  have h : (Z) ((J).obj ⊗ (O)) = (Z) (O) + onCurve σ o ((J).obj ⊗ (O)) := χ_J_tensor σ o E
  rw [χ_iso σ o (ρ_ _), onCurve_iso σ o (ρ_ _), onCurve_J, add_zero] at h
  exact h


private theorem pull_source (E : FiniteLocallyFreeSheaf (S)) (M : (B).Modules)
    [M.IsFinitePresentation] :
    sheafEuler (X) ((P).obj E.obj) M = (Z) (M ⊗ (P).obj E.dual.obj) := by
  let _ : (B).Over (Spec (.of ℂ)) := ⟨(X).toBase⟩
  let T := (FiniteLocallyFreeSheaf.pullback (g)).obj E
  let d : T.dual.obj ≅ (P).obj E.dual.obj :=
    (Scheme.Modules.isFiniteLocallyFree (B)).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso (g) E).symm ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (g) E.dual)
  have : E.dual.obj.IsFinitePresentation := E.dual.property.2
  have : (M ⊗ (P).obj E.dual.obj).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := (B).sheaf)
      (M := M) (N := (P).obj E.dual.obj)
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (g) E, χ_eq]
  refine (bundle_sheafEuler (X) T M).trans ?_
  exact eulerCharBelow_congr ℂ ((tensorRight M).mapIso d ≪≫ β_ _ _) 3

private theorem pull_dual_χ (E : FiniteLocallyFreeSheaf (S)) :
    (Z) ((P).obj E.dual.obj) =
      sheafEuler (surface σ) E.obj (𝟙_ (S).Modules) := by
  rw [← pull_dual_value σ o E, pull_source, χ_iso σ o (λ_ _)]

theorem pull_I (E : FiniteLocallyFreeSheaf (S)) :
    sheafEuler (X) ((P).obj E.obj) (I).obj =
      sheafEuler (surface σ) E.obj (𝟙_ (S).Modules) - (rank E.obj : ℤ) := by
  have : SheafOfModules.isInvertible (B) (I).obj := (I).property
  have h := χ_I_tensor σ o ((FiniteLocallyFreeSheaf.pullback (g)).obj E.dual)
  have hd : rank E.dual.obj = rank E.obj := by
    rw [rank_bundle, rank_bundle, finiteLocallyFree_rank_dual]
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, pull_dual_χ, onCurve_pull, hd] at h
  exact (pull_source σ o E (I).obj).trans h

theorem pull_J (E : FiniteLocallyFreeSheaf (S)) :
    sheafEuler (X) ((P).obj E.obj) (J).obj =
      sheafEuler (surface σ) E.obj (𝟙_ (S).Modules) := by
  have : SheafOfModules.isInvertible (B) (J).obj := (J).property
  have h := χ_J_tensor σ o ((FiniteLocallyFreeSheaf.pullback (g)).obj E.dual)
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, pull_dual_χ, onCurve_J_pull, add_zero] at h
  exact (pull_source σ o E (J).obj).trans h

end DKInequality.SurfaceEuler.Blowup
