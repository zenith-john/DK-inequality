module

public import DKInequality.ThreefoldProjEuler
public import DKInequality.ThreefoldProjEulerDirect
public import DKInequality.ThreefoldProjEulerCoefficients
public import DKInequality.ThreefoldBundleProjective
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Noetherian

/-! The two cross terms for the projective bundle of lines in the elementary
transform. Twisting by minus one kills all cohomology, and twisting by one
introduces precisely the dual of the elementary transform. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

theorem ProjectiveTwist.acyclic {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    (hr : ∀ x : X, E.rank x = 2) (m : ℤ) (hm : -1 ≤ m) :
    let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
    let A := ((gradedSymmetricAlgebra X).obj F).obj
    AcyclicCoefficients A.relativeProjToBase (A.relativeProjTwistingSheaf m) := by
  intro F A x
  obtain ⟨V, hx, hv⟩ := frames E hr x
  exact ⟨V, hx, fun U hu hU n ↦
    frame_vanishing F (hv U hu hU) m hm _ (Or.inl (Nat.succ_pos n))⟩

variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)

local notation "A" => (threefoldTargetAlgebra o m a b hV).obj
local notation "Y" => threefoldTargetVariety σ o m a b hV hab
local notation "π" => threefoldTargetProjection o m a b hV
local notation "B" => threefoldBlownUpBase o

local notation "V₀" => (⟨_, hV⟩ : FiniteLocallyFreeSheaf (B))

/-- The relative twist as an actual line bundle on the threefold target. -/
@[expose] def threefoldTargetTwist (n : ℤ) : InvertibleSheaf (threefoldTarget o m a b hV) :=
  ⟨(A).relativeProjTwistingSheaf n, (A).isInvertible_relativeProjTwistingSheaf
    (symmetricAlgebraGeneratedInDegreeOne
      ((FiniteLocallyFreeSheaf.toQuasicoherent (B)).obj (FiniteLocallyFreeSheaf.dual (V₀)))) n⟩

/-- Multiplication of twists for the actual relative Proj. -/
def threefoldTargetTwistTensorIso (r t : ℤ) :
    (A).relativeProjTwistingSheaf r ⊗ (A).relativeProjTwistingSheaf t ≅
      (A).relativeProjTwistingSheaf (r + t) := by
  have hg : (A).IsGeneratedInDegreeOne := symmetricAlgebraGeneratedInDegreeOne
      ((FiniteLocallyFreeSheaf.toQuasicoherent (B)).obj (FiniteLocallyFreeSheaf.dual (V₀)))
  refine ((A).relativeProjTwistingSheaf r).tensorUnderlyingIso _ ≪≫
    (TauCeti.SheafOfModules.tensorProductIso (A).relativeProj.sheaf _ _).symm ≪≫ ?_
  exact (A).relativeProjTwistingSheafTensorProductIso r t fun U hU ↦
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp hg U hU)

omit [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
include hab in
theorem threefoldTarget_twist_higher (E : FiniteLocallyFreeSheaf (B)) (n : ℤ) (hn : -1 ≤ n)
    (q : ℕ) : IsZero (((π).higherDirectImage (q + 1)).obj
      ((Scheme.Modules.pullback (π)).obj E.obj ⊗ (A).relativeProjTwistingSheaf n)) := by
  let V : FiniteLocallyFreeSheaf (B) := ⟨_, hV⟩
  have hr : ∀ x, V.dual.rank x = 2 := fun x ↦ (finiteLocallyFree_rank_dual V x).trans
    (threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab x)
  exact ((ProjectiveTwist.acyclic V.dual hr n hn).tensor E).higher q

/-- The tautological direct image is the dual of the actual elementary kernel. -/
def threefoldTarget_pushforward_one :
    (FiniteLocallyFreeSheaf.dual (V₀)).obj ≅
      (pushforward (π)).obj ((A).relativeProjTwistingSheaf 1) := by
  let V : FiniteLocallyFreeSheaf (B) := ⟨_, hV⟩
  have hr : ∀ x, V.dual.rank x = 2 := fun x ↦ (finiteLocallyFree_rank_dual V x).trans
    (threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab x)
  exact ProjectiveTwist.pushforward_one V.dual hr

theorem threefoldTarget_twist_neg_one_vanish (E : FiniteLocallyFreeSheaf (B)) (q : ℕ) :
    Subsingleton (Cohomology (X := (Y).scheme)
      ((Scheme.Modules.pullback (π)).obj E.obj ⊗ (A).relativeProjTwistingSheaf (-1)) q) := by
  let g := threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ
  let _ : (B).Over (Spec (.of ℂ)) := ⟨g⟩
  have : (B).IsProjectiveOver ℂ :=
    blowup_projective _ (threefoldSurface_projective σ) (threefoldPointIdeal o)
  have : IsProper g := Scheme.IsProjectiveOver.isProper ℂ
  have : AlgebraicGeometry.IsNoetherian (B) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType g
  have : (B).IsSeparated := ⟨by rw [← terminal.comp_from g]; infer_instance⟩
  let T := threefoldTargetVariety σ o m a b hV hab
  let p : T.scheme ⟶ B := π
  have : p.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  let V : FiniteLocallyFreeSheaf (B) := ⟨_, hV⟩
  have hr : ∀ x, V.dual.rank x = 2 := fun x ↦ (finiteLocallyFree_rank_dual V x).trans
    (threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab x)
  have : IsProper p := threefoldTargetProjection_isProper o m a b hV
  let M : T.scheme.Modules := (A).relativeProjTwistingSheaf (-1)
  have : M.IsQuasicoherent := (A).isQuasicoherent_relativeProjTwistingSheaf (-1)
  have h : AcyclicCoefficients p M := ProjectiveTwist.acyclic V.dual hr (-1) le_rfl
  exact h.tensor_vanish ℂ E (ProjectiveTwist.pushforward_negative V.dual hr (-1) (by decide)) q

theorem threefoldTarget_twist_neg_one_euler (E : FiniteLocallyFreeSheaf (B)) :
    eulerCharBelow ℂ (Y).scheme
      ((Scheme.Modules.pullback (π)).obj E.obj ⊗ (A).relativeProjTwistingSheaf (-1)) 4 = 0 := by
  have hz (q : ℕ) := threefoldTarget_twist_neg_one_vanish σ o m a b hV hab E q
  suffices ∀ d, eulerCharBelow ℂ (Y).scheme
      ((Scheme.Modules.pullback (π)).obj E.obj ⊗ (A).relativeProjTwistingSheaf (-1)) d = 0 from this 4
  intro d
  induction d with
  | zero => rw [eulerCharBelow_zero]
  | succ d ih =>
    have := hz d
    rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton]
    simp

theorem threefoldTarget_twist_one_euler (E : FiniteLocallyFreeSheaf (B)) :
    eulerCharBelow ℂ (Y).scheme
      ((Scheme.Modules.pullback (π)).obj E.obj ⊗ (A).relativeProjTwistingSheaf 1) 4 =
      threefoldBaseEuler o (E.obj ⊗ (FiniteLocallyFreeSheaf.dual (V₀)).obj) := by
  let g := threefoldBaseBlowupMap o ≫ threefoldSurfaceToComplex σ
  let _ : (B).Over (Spec (.of ℂ)) := ⟨g⟩
  have : (B).IsProjectiveOver ℂ :=
    blowup_projective _ (threefoldSurface_projective σ) (threefoldPointIdeal o)
  have : IsProper g := Scheme.IsProjectiveOver.isProper ℂ
  have : AlgebraicGeometry.IsNoetherian (B) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType g
  have : (B).IsSeparated := ⟨by rw [← terminal.comp_from g]; infer_instance⟩
  have : SmoothOfRelativeDimension 2 g := threefoldBaseBlowup_smooth o
  have : IsIntegral (B) := threefoldBlownUpBase_integral o
  let T := threefoldTargetVariety σ o m a b hV hab
  let p : T.scheme ⟶ B := π
  have : p.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  let V : FiniteLocallyFreeSheaf (B) := ⟨_, hV⟩
  have hr : ∀ x, V.dual.rank x = 2 := fun x ↦ (finiteLocallyFree_rank_dual V x).trans
    (threefoldElementaryKernel_rank_of_noCommonZero o _ a b hV hab x)
  let M : T.scheme.Modules := (A).relativeProjTwistingSheaf 1
  have h : AcyclicCoefficients p M := ProjectiveTwist.acyclic V.dual hr 1 (by decide)
  let e := (tensorLeft E.obj).mapIso (ProjectiveTwist.pushforward_one V.dual hr)
  have : (E.obj ⊗ V.dual.obj).IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (B)).obj (E ⊗ V.dual)).property
  refine (h.euler_tensor ℂ E (E.obj ⊗ V.dual.obj) e 4).trans ?_
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension g (n := 2)
  have := projective_cohomology_vanish ℂ (E.obj ⊗ V.dual.obj) 3 (by rw [hd]; norm_num)
  rw [eulerCharBelow_succ, Module.finrank_zero_of_subsingleton]
  simp [threefoldBaseEuler, V]

end DKInequality