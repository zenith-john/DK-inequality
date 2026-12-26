module

public import DKInequality.ThreefoldProjectiveFiniteness
public import DKInequality.ProjectiveBundles
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-! Finite locally free resolutions on smooth projective varieties.
The induction parameter bounds the projective dimension on every affine
open. One global epimorphism from a vector bundle lowers it everywhere. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{0}}

/-- The local projective-dimension bound, in a form stable under taking
the kernel of a vector bundle cover. -/
def LocalProjectiveBound (M : X.Modules) (d : ℕ) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U →
    HasProjectiveDimensionLE ((sectionsFunctor U).obj M) d

theorem LocalProjectiveBound.bundle {M : X.Modules} [M.IsFinitePresentation]
    (h : LocalProjectiveBound M 0) : Scheme.Modules.isFiniteLocallyFree X M := by
  apply (isFiniteLocallyFree_iff_forall_isAffineOpen M).mpr
  intro U hU
  have := M.finitePresentation_sections_of_isAffineOpen U hU
  refine ⟨inferInstance, ?_⟩
  exact (IsProjective.iff_projective _).mpr
    ((projective_iff_hasProjectiveDimensionLE_zero _).mpr (h U hU))

theorem LocalProjectiveBound.kernel {M : X.Modules} [M.IsFinitePresentation]
    {d : ℕ} (h : LocalProjectiveBound M (d+1)) (E : FiniteLocallyFreeSheaf X)
    (p : E.obj ⟶ M) [Epi p] : LocalProjectiveBound (kernel p) d := by
  intro U hU
  let F : X.Modules ⥤ ModuleCat Γ(X, U) :=
    SheafOfModules.evaluation X.ringCatSheaf (Opposite.op U)
  have : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf _))
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have hS : (S.map F).ShortExact := by
    have : Epi (F.map p) := (ModuleCat.epi_iff_surjective _).mpr
      (p.app_surjective_of_epi_of_isAffineOpen U hU)
    exact { exact := (ShortComplex.exact_kernel p).map_of_mono_of_preservesKernel F
              (inferInstanceAs (Mono (kernel.ι p))) inferInstance
            mono_f := F.map_mono (kernel.ι p)
            epi_g := this }
  have hp : Projective (F.obj E.obj) :=
    (IsProjective.iff_projective _).mp
      (((isFiniteLocallyFree_iff_forall_isAffineOpen E.obj).mp E.property U hU).2)
  exact (hS.hasProjectiveDimensionLT_X₃_iff d hp).mp (h U hU)

variable (k : Type) [Field k] [X.Over (Spec (.of k))]

theorem smooth_localProjectiveBound [Nonempty X] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] (M : X.Modules) :
    LocalProjectiveBound M d := by
  let f := X ↘ Spec (.of k)
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  intro U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have : IsRegularRing Γ(X, U) := (isRegularRing_iff_isRegularLocalRing_stalk hU).mpr
    fun x _ ↦ isRegularLocalRing_stalk_of_smooth f x
  apply TauCeti.IsRegularRing.hasProjectiveDimensionLE
  refine le_trans ?_ (topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := d)).le
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
  change topologicalKrullDim (Spec Γ(X, U)) ≤ _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
  exact topologicalKrullDim_subspace_le X U

variable [X.IsProjectiveOver k]

include k in
theorem exists_bundle_cover (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (E : FiniteLocallyFreeSheaf X) (p : E.obj ⟶ M), Epi p := by
  have : IsProper (X ↘ Spec (.of k)) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  obtain ⟨L, hL⟩ := exists_ample_lineBundle_of_projective (k := k) (X := X)
  obtain ⟨m, J, hJ, q, hq⟩ := exists_epi_free_twist_of_ample M L hL
  obtain ⟨p, hp⟩ := ProjectiveFiniteness.untwist (rightPow L m) q
  exact ⟨FiniteLocallyFreeSheaf.free X J ⊗
    (InvertibleSheaf.toFiniteLocallyFree X).obj (rightPow L m).dual, p, hp⟩

include k in
/-- Finite resolution induction, with a bound of `d` kernel steps. -/
theorem bundle_resolution_induction (P : X.Modules → Prop)
    (hb : ∀ E : FiniteLocallyFreeSheaf X, P E.obj)
    (hs : ∀ (M : X.Modules) [M.IsFinitePresentation] (E : FiniteLocallyFreeSheaf X)
      (p : E.obj ⟶ M) [Epi p], P (kernel p) → P M)
    (d : ℕ) (M : X.Modules) [M.IsFinitePresentation] (h : LocalProjectiveBound M d) :
    P M := by
  have : IsProper (X ↘ Spec (.of k)) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  induction d generalizing M with
  | zero => exact hb ⟨M,h.bundle⟩
  | succ d ih =>
    obtain ⟨E,p,hp⟩ := exists_bundle_cover k M
    have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := E.obj) p
    exact hs M E p (ih _ (h.kernel E p))

end DKInequality
