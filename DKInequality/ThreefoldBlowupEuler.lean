module

public import DKInequality.ThreefoldBlowupEulerAffine
public import DKInequality.ThreefoldBlowupEulerPoint
public import DKInequality.ThreefoldProjEuler
import TauCeti.AlgebraicGeometry.Noetherian

/-! Pulling a vector bundle through the actual point blowup in the
threefold example preserves its Euler characteristic. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] {S : Scheme.{0}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p] [IsIntegral S] [IsProper p]

theorem threefoldBaseBlowupMap_acyclic : AcyclicProjection (threefoldBaseBlowupMap o) := by
  intro x
  obtain ⟨V,hx,hV⟩ := threefoldPointIdeal_local_pair o x
  refine ⟨V,hx,fun U hu hU ↦ ⟨threefoldBaseBlowupMap_isIso_app o _, ?_⟩⟩
  obtain ⟨a,b,hab⟩ := hV ⟨U,hU⟩ hu
  exact TwoGeneratorBlowup.vanish (threefoldPointIdeal o) ⟨U,hU⟩ a b hab

theorem threefoldBaseBlowupMap_higher_bundle (E : FiniteLocallyFreeSheaf S) (q : ℕ) :
    IsZero (((threefoldBaseBlowupMap o).higherDirectImage (q + 1)).obj
      ((Scheme.Modules.pullback (threefoldBaseBlowupMap o)).obj E.obj)) :=
  (threefoldBaseBlowupMap_acyclic o).higher_bundle E q

/-- The numerical comparison holds over any field for a proper smooth integral surface. -/
theorem threefoldBaseEuler_pullback (E : FiniteLocallyFreeSheaf S) :
    letI : S.Over (Spec (.of k)) := ⟨p⟩
    threefoldBaseEuler o ((Scheme.Modules.pullback (threefoldBaseBlowupMap o)).obj E.obj) =
      eulerCharBelow k S E.obj 3 := by
  let _ : S.Over (Spec (.of k)) := ⟨p⟩
  let _ : (threefoldBlownUpBase o).Over (Spec (.of k)) := ⟨threefoldBaseBlowupMap o ≫ p⟩
  have : (threefoldBaseBlowupMap o).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : S.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  exact (threefoldBaseBlowupMap_acyclic o).euler_pullback k E 3

/-- In particular this computes the Euler characteristic on the blown-up
base of the elementary transform in the complex threefold example. -/
theorem threefoldSurface_blownUp_euler (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (z : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (E : FiniteLocallyFreeSheaf (threefoldSurface σ)) :
    letI : (threefoldSurface σ).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩
    threefoldBaseEuler z ((Scheme.Modules.pullback (threefoldBaseBlowupMap z)).obj E.obj) =
      eulerCharBelow ℂ (threefoldSurface σ) E.obj 3 :=
  threefoldBaseEuler_pullback z E

end DKInequality