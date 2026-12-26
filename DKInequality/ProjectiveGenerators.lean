module

public import DKInequality.ProjectiveBundleCharts
public import DKInequality.ThreefoldBundlePairing
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! Resolution on the base reduces the two projective bundle blocks to
pullbacks of vector bundles and their twists. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules DerivedCategory MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveGeneration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B Y : Scheme.{0}} (π : Y ⟶ B) (L : FiniteLocallyFreeSheaf Y)

abbrev Index (B : Scheme.{0}) := FiniteLocallyFreeSheaf B ⊕ FiniteLocallyFreeSheaf B

def generator : Index B → FiniteLocallyFreeSheaf Y
  | .inl E => (FiniteLocallyFreeSheaf.pullback π).obj E
  | .inr E => L ⊗ (FiniteLocallyFreeSheaf.pullback π).obj E

theorem generator_rank [IsIntegral B] [IsIntegral Y] (K : InvertibleSheaf Y)
    (i : Index B) :
    let L := (InvertibleSheaf.toFiniteLocallyFree Y).obj K
    (generator π L i).rank (genericPoint Y) =
      (Sum.elim id id i).rank (genericPoint B) := by
  intro L
  have hL : L.rank (genericPoint Y) = 1 :=
    (SurfaceEuler.rank_bundle L).symm.trans (SurfaceEuler.rank_line K)
  cases i with
  | inl E =>
    exact (FiniteLocallyFreeSheaf.rank_pullback_apply π E _).trans
      (E.rank.apply_eq_of_preconnectedSpace _ _)
  | inr E =>
    rw [generator, FiniteLocallyFreeSheaf.rank_tensor_apply, hL, one_mul,
      FiniteLocallyFreeSheaf.rank_pullback_apply]
    exact E.rank.apply_eq_of_preconnectedSpace _ _

variable [HasDerivedCategory Y.Modules] [Flat π] [B.Over (Spec (.of ℂ))]
    [B.IsProjectiveOver ℂ] [Nonempty B]
    [SmoothOfRelativeDimension 2 (B ↘ Spec (.of ℂ))]
    (P : ObjectProperty (DerivedCategory Y.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

local notation "S" => singleFunctor Y.Modules 0

theorem blocks_of_generators
    (hg : ∀ t, P ((S).obj (generator π L t).obj))
    (M : B.Modules) (hM : M.IsFinitePresentation) : blocks π L P M := by
  let T : B.Modules → Prop := fun A ↦
    P ((S).obj ((Scheme.Modules.pullback π).obj A)) ∧
    P ((S).obj (L.obj ⊗ (Scheme.Modules.pullback π).obj A))
  have hb (E : FiniteLocallyFreeSheaf B) : T E.obj := by
    unfold T
    rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ⟨hg (.inl E), hg (.inr E)⟩
  suffices T M from ⟨this.1, P.prop_of_iso ((S).mapIso (β_ _ _)) this.2⟩
  refine bundle_resolution_induction ℂ T hb ?_ 2 M (smooth_localProjectiveBound ℂ 2 _)
  intro A hA E p hp ih
  have h : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have hs := π.shortExact_map_pullback_of_flat _ h
  have : L.obj.IsLocallyFree := L.property.1
  have : L.obj.IsFinitePresentation := L.property.2
  have ht := shortExact_map_tensorLeft L.obj hs
  exact ⟨P.ext_of_isTriangulatedClosed₃ _ hs.singleTriangle_distinguished ih.1 (hb E).1,
    P.ext_of_isTriangulatedClosed₃ _ ht.singleTriangle_distinguished ih.2 (hb E).2⟩

end DKInequality.ProjectiveGeneration
