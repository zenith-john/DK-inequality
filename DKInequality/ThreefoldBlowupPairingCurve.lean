module

public import DKInequality.ThreefoldBlowupPairingBase
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import all DKInequality.ThreefoldExceptionalDegree

/-! Restricted Euler values of the generators on the exceptional line. -/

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


/-- Euler characteristic after underived restriction to the exceptional line. -/
def onCurve (M : (B).Modules) : ℤ :=
  letI : (D).Over (Spec (.of ℂ)) := ⟨π⟩
  eulerCharBelow ℂ (D) ((Scheme.Modules.pullback (j)).obj M) 2

omit [IsIntegral (S)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
theorem onCurve_iso {M N : (B).Modules} (e : M ≅ N) :
    onCurve σ o M = onCurve σ o N := by
  let _ : (D).Over (Spec (.of ℂ)) := ⟨π⟩
  exact eulerCharBelow_congr ℂ ((Scheme.Modules.pullback (j)).mapIso e) 2

theorem onCurve_zpow (L : InvertibleSheaf (B)) (n : ℤ)
    (h : LineBundleClass.mk L = LineBundleClass.mk (I) ^ n) :
    onCurve σ o L.obj = n + 1 := by
  let _ : (D).Over (Spec (.of ℂ)) := ⟨π⟩
  have ht := threefoldExceptionalTwist_euler o 0
  rw [threefoldExceptionalTwist_def, InvertibleSheaf.tensorPow_zero, Nat.cast_zero, zero_add] at ht
  have hd := threefoldExceptional_intersection_zpow o n
  unfold threefoldExceptionalIntersection at hd
  rw [← h, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_def, ht, InvertibleSheaf.pullback_obj_obj] at hd
  exact sub_eq_iff_eq_add.mp hd

theorem onCurve_unit : onCurve σ o (O) = 1 := by
  let L : InvertibleSheaf (B) := ⟨(O),inferInstance⟩
  have h : LineBundleClass.mk L = LineBundleClass.mk (I) ^ (0 : ℤ) := by
    rw [zpow_zero, LineBundleClass.mk_eq_one_iff]
    exact ⟨Iso.refl _⟩
  exact (onCurve_zpow σ o L 0 h).trans (zero_add _)

theorem onCurve_I : onCurve σ o (I).obj = 2 :=
  (onCurve_zpow σ o (I) 1 (zpow_one _).symm).trans (by decide)

theorem onCurve_J : onCurve σ o (J).obj = 0 := by
  have h : LineBundleClass.mk (J) = LineBundleClass.mk (I) ^ (-1 : ℤ) := by
    rw [← LineBundleClass.inv_mk, zpow_neg_one]
  exact (onCurve_zpow σ o (J) (-1) h).trans (by decide)

theorem onCurve_JJ : onCurve σ o ((J).obj ⊗ (J).obj) = -1 := by
  have h : LineBundleClass.mk ((J).tensorProduct (J)) = LineBundleClass.mk (I) ^ (-2 : ℤ) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, zpow_neg, zpow_ofNat, pow_two,
      mul_inv]
  exact (onCurve_iso σ o ((J).tensorProductObjIso (J)).symm).trans
    ((onCurve_zpow σ o _ (-2) h).trans (by decide))

theorem onCurve_JI : onCurve σ o ((J).obj ⊗ (I).obj) = 1 := by
  have e : (J).obj ⊗ (I).obj ≅ (O) := by
    rw [InvertibleSheaf.dual_obj]
    exact β_ _ _ ≪≫ (I).evaluationDualIsoSheaf
  exact (onCurve_iso σ o e).trans (onCurve_unit σ o)

omit [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
private theorem pull_free (E : FiniteLocallyFreeSheaf (S)) :
    Nonempty ((Scheme.Modules.pullback (j)).obj ((P).obj E.obj) ≅
      (SheafOfModules.free (ULift (Fin (rank E.obj))) : (D).Modules)) := by
  let r := rank E.obj
  obtain ⟨e⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum
    ((FiniteLocallyFreeSheaf.pullback o.left).obj E) (n := r) (fun t ↦ by
      rw [FiniteLocallyFreeSheaf.rank_pullback_apply]
      exact (E.rank.apply_eq_of_preconnectedSpace _ _).trans (rank_bundle E).symm)
  let d : (Scheme.Modules.pullback o.left).obj E.obj ≅
      (SheafOfModules.free (ULift (Fin r)) : (Spec (.of ℂ)).Modules) :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj o.left E)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)
  exact ⟨(pullbackComp (j) (g)).app E.obj ≪≫
    (pullbackCongr (threefoldExceptional_over_point o)).app E.obj ≪≫
    ((pullbackComp (π) o.left).app E.obj).symm ≪≫ (Scheme.Modules.pullback (π)).mapIso d ≪≫
    SheafOfModules.pullbackObjFreeIso (π).toRingCatSheafHom _⟩

omit [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
/-- A pulled-back bundle is free along the contracted curve, hence contributes
only its rank to the Euler characteristic of a tensor product there. -/
theorem onCurve_tensor_pull (M : (B).Modules) [M.IsQuasicoherent]
    (E : FiniteLocallyFreeSheaf (S)) :
    onCurve σ o (M ⊗ (P).obj E.obj) = (rank E.obj : ℤ) * onCurve σ o M := by
  let _ : (D).Over (Spec (.of ℂ)) := ⟨π⟩
  have : HasFiniteBiproducts (D).Modules := Abelian.hasFiniteBiproducts
  have : MonoidalPreadditive (D).Modules := TauCeti.SheafOfModules.monoidalPreadditive (D).sheaf
  let T := ULift.{0} (Fin (rank E.obj))
  let N := (Scheme.Modules.pullback (j)).obj M
  obtain ⟨e⟩ := pull_free σ o E
  let b : (Scheme.Modules.pullback (j)).obj ((P).obj E.obj) ≅
      ⨁ fun _ : T ↦ 𝟙_ (D).Modules :=
    e ≪≫ (TauCeti.SheafOfModules.biproductIsoFree (R := (D).sheaf) T).symm
  let d : (Scheme.Modules.pullback (j)).obj (M ⊗ (P).obj E.obj) ≅ ⨁ fun _ : T ↦ N :=
    (pullbackTensorLeftIso (j) M).app _ ≪≫ β_ _ _ ≪≫ whiskerRightIso b N ≪≫
      rightDistributor _ N ≪≫ biproduct.mapIso (fun _ ↦ λ_ N)
  refine (eulerCharBelow_congr ℂ d 2).trans ?_
  rw [eulerCharBelow_biproduct_const, show Fintype.card T = rank E.obj by simp [T]]
  rfl

theorem onCurve_pull (E : FiniteLocallyFreeSheaf (S)) :
    onCurve σ o ((P).obj E.obj) = (rank E.obj : ℤ) := by
  have h := onCurve_tensor_pull σ o (O) E
  rw [onCurve_unit, mul_one, onCurve_iso σ o (λ_ _)] at h
  exact h

theorem onCurve_J_pull (E : FiniteLocallyFreeSheaf (S)) :
    onCurve σ o ((J).obj ⊗ (P).obj E.obj) = 0 := by
  have : SheafOfModules.isInvertible (B) (J).obj := (J).property
  rw [onCurve_tensor_pull, onCurve_J, mul_zero]

end DKInequality.SurfaceEuler.Blowup
