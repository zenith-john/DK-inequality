module

public import DKInequality.AffineLineResolution
public import DKInequality.ThreefoldDerivedKoszul
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-! Coherent sheaves on the affine line over a Noetherian affine
scheme are cokernels of injections between two pullbacks. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.AffineLine

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (R : CommRingCat.{0}) [IsNoetherianRing R]

def projection : Spec (.of R[X]) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R R[X]))

open TensorProduct

omit [IsNoetherianRing R] in
private theorem extend_eq (S : Type) [CommRing S] [h : Algebra R S] (A : ModuleCat.{0} R) :
    ModuleCat.of S (S ⊗[R] A) = (ModuleCat.extendScalars (algebraMap R S)).obj A := by
  let obj (a : Algebra R S) := let _ := a; ModuleCat.of S (S ⊗[R] A)
  have he : ((algebraMap S S).comp (algebraMap R S)).toAlgebra = h :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  exact congrArg obj he.symm

theorem sheaf_resolution (M : (Spec (.of R[X])).Modules) [M.IsFinitePresentation] :
    ∃ (A B : (Spec R).Modules), A.IsFinitePresentation ∧ B.IsFinitePresentation ∧
      ∃ S : ShortComplex (Spec (.of R[X])).Modules, S.ShortExact ∧
        Nonempty (S.X₁ ≅ (Scheme.Modules.pullback (projection R)).obj A) ∧
        Nonempty (S.X₂ ≅ (Scheme.Modules.pullback (projection R)).obj B) ∧
        Nonempty (S.X₃ ≅ M) := by
  let N := moduleSpecΓFunctor.obj M
  let _ := Module.compHom N (algebraMap R R[X])
  have : IsScalarTower R R[X] N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite R[X] N := M.finite_moduleSpecΓ
  obtain ⟨A,B,hA,hB,f,g,hf,he,hg⟩ := induced_resolution R N
  have : Module.Finite R A := Module.Finite.iff_fg.mpr hA
  have : Module.Finite R B := Module.Finite.iff_fg.mpr hB
  have : Module.FinitePresentation R A := Module.finitePresentation_of_finite _ _
  have : Module.FinitePresentation R B := Module.finitePresentation_of_finite _ _
  let S : ShortComplex (ModuleCat.{0} R[X]) := ShortComplex.mk
    (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun a ↦ (he _).mpr ⟨a,rfl⟩)
  have hs : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hf)
      ((ModuleCat.epi_iff_surjective _).mpr hg)
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx ↦ (he x).mp hx
  let φ : R ⟶ CommRingCat.of R[X] := CommRingCat.ofHom (algebraMap R R[X])
  refine ⟨tilde (ModuleCat.of R A), tilde (ModuleCat.of R B),
    isFinitePresentation_tilde _, isFinitePresentation_tilde _,
    ThreefoldKoszul.sheafify (B := .of R[X]) S, ThreefoldKoszul.sheafify_exact _ hs,
    ⟨(tilde.functor (.of R[X])).mapIso (eqToIso (extend_eq R R[X] (ModuleCat.of R A))) ≪≫
      ((tildeFunctorCompPullbackIso φ).app (ModuleCat.of R A)).symm⟩,
    ⟨(tilde.functor (.of R[X])).mapIso (eqToIso (extend_eq R R[X] (ModuleCat.of R B))) ≪≫
      ((tildeFunctorCompPullbackIso φ).app (ModuleCat.of R B)).symm⟩, ?_⟩
  exact ⟨@asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent M)⟩

end DKInequality.AffineLine
