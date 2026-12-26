module

public import DKInequality.ThreefoldProjEulerBundle
public import DKInequality.ThreefoldCanonicalDiscrepancy
public import DKInequality.ThreefoldElementaryEuler
public import DKInequality.SheafEuler
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Noetherian

/-! Euler pairings on the projective bundle obtained from the elementary
transform on the blown-up surface. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

/-- Compare the sheaf Euler pairing on the total space with the Euler
characteristic of the bundle of homomorphisms on the base. -/
theorem AcyclicProjection.sheafEuler_pullback {n : ℕ} (Y : SmoothProjectiveComplex n)
    {X : Scheme.{0}} [X.IsSeparated] [CompactSpace X] [X.Over (Spec (.of ℂ))]
    (p : Y.scheme ⟶ X) [p.IsOver (Spec (.of ℂ))] (h : AcyclicProjection p)
    (E F : FiniteLocallyFreeSheaf X) :
    sheafEuler Y ((Scheme.Modules.pullback p).obj E.obj) ((Scheme.Modules.pullback p).obj F.obj) =
      eulerCharBelow ℂ X (E.dual.obj ⊗ F.obj) (n + 1) := by
  let G := Scheme.Modules.pullback p
  let P := FiniteLocallyFreeSheaf.pullback p
  have : (G.obj F.obj).IsFinitePresentation := by
    rw [show G.obj F.obj = (P.obj F).obj from (FiniteLocallyFreeSheaf.pullback_obj_obj p F).symm]
    exact (P.obj F).property.2
  have : E.dual.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E.dual).property
  let d : G.obj E.dual.obj ≅ (P.obj E).dual.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y.scheme).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso p E)
  let e : G.obj (E.dual.obj ⊗ F.obj) ≅ (P.obj E).dual.obj ⊗ G.obj F.obj :=
    (pullbackTensorLeftIso p E.dual.obj).app F.obj ≪≫ (tensorRight _).mapIso d
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj p E, bundle_sheafEuler Y]
  exact (eulerCharBelow_congr ℂ e.symm _).trans (h.euler_pullback ℂ (E.dual ⊗ F) _)

section Projection

variable {S : Scheme.{0}} {s : S ⟶ Spec (.of ℂ)} (o : ThreefoldRationalPoint s)
  (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
  (hV : Scheme.Modules.isFiniteLocallyFree _
    (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
  (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "π" => threefoldTargetProjection o m a b hV
local notation "B" => threefoldBlownUpBase o
local notation "Y" => threefoldTarget o m a b hV

include hab in
theorem threefoldTargetProjection_acyclic : AcyclicProjection (π) := by
  let V : FiniteLocallyFreeSheaf (B) :=
    ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩
  exact AcyclicProjection.symmetric V.dual fun x ↦
    (finiteLocallyFree_rank_dual V x).trans
      (threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab x)

include hab in
theorem threefoldTargetProjection_isZero_higherDirectImage_succ (q : ℕ) :
    IsZero (((π).higherDirectImage (q + 1)).obj (SheafOfModules.unit (Y).ringCatSheaf)) :=
  (threefoldTargetProjection_acyclic o m a b hV hab).higher q

def threefoldTargetProjection_pushforwardUnitIso :
    𝟙_ (B).Modules ≅ (pushforward (π)).obj (𝟙_ (Y).Modules) :=
  (threefoldTargetProjection_acyclic o m a b hV hab).pushforwardUnitIso

include hab in
theorem threefoldTargetProjection_higher_bundle (E : FiniteLocallyFreeSheaf (B)) (q : ℕ) :
    IsZero (((π).higherDirectImage (q + 1)).obj ((Scheme.Modules.pullback (π)).obj E.obj)) :=
  (threefoldTargetProjection_acyclic o m a b hV hab).higher_bundle E q

end Projection

variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "π" => threefoldTargetProjection o m a b hV
local notation "B" => threefoldBlownUpBase o

/-- The actual target projection preserves the Euler pairing of any two
vector bundles on the blown-up surface. -/
theorem threefoldTarget_sheafEuler_pullback (E F : FiniteLocallyFreeSheaf (B)) :
    sheafEuler (threefoldTargetVariety σ o m a b hV hab)
      ((Scheme.Modules.pullback (π)).obj E.obj) ((Scheme.Modules.pullback (π)).obj F.obj) =
      threefoldBaseEuler o (E.dual.obj ⊗ F.obj) := by
  let g := threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ
  let _ : (B).Over (Spec (.of ℂ)) := ⟨g⟩
  have : (B).IsProjectiveOver ℂ :=
    blowup_projective _ (threefoldSurface_projective σ) (threefoldPointIdeal o)
  have : IsProper g := Scheme.IsProjectiveOver.isProper ℂ
  have : AlgebraicGeometry.IsNoetherian (B) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType g
  have : (B).IsSeparated := ⟨by rw [← terminal.comp_from g]; infer_instance⟩
  have : SmoothOfRelativeDimension 2 g := threefoldBaseBlowup_smooth o
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  let Y := threefoldTargetVariety σ o m a b hV hab
  let p : Y.scheme ⟶ B := π
  have : p.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hp : AcyclicProjection p := threefoldTargetProjection_acyclic o m a b hV hab
  refine (AcyclicProjection.sheafEuler_pullback Y p hp E F).trans ?_
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension g (n := 2)
  have : (E.dual.obj ⊗ F.obj).IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (B)).obj (E.dual ⊗ F)).property
  have := projective_cohomology_vanish ℂ (E.dual.obj ⊗ F.obj) 3 (by rw [hd]; norm_num)
  rw [eulerCharBelow_succ, Module.finrank_zero_of_subsingleton]
  simp [threefoldBaseEuler]

end DKInequality