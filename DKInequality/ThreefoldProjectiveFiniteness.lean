module

public import DKInequality.ThreefoldAmpleGeneration
public import DKInequality.ThreefoldSource
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal

/-! Finiteness of coherent cohomology via finite sums of negative twists on projective space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFiniteness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{0}}

/-- A tensor power as used in the generation theorem represents the corresponding Picard power. -/
theorem rightPow_class (L : InvertibleSheaf X) (n : ℕ) :
    LineBundleClass.mk (rightPow L n) = LineBundleClass.mk L ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LineBundleClass.mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  | succ n ih =>
    have h : LineBundleClass.mk (L.tensorProduct (rightPow L n)) =
        LineBundleClass.mk (rightPow L (n + 1)) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨L.tensorProductObjIso (rightPow L n)⟩
    rw [← h, LineBundleClass.mk_tensorProduct, ih, pow_succ']

variable (k : Type) [Field k] [X.Over (Spec (.of k))]

/-- A finite free sheaf tensored with a line bundle has finite-dimensional
cohomology wherever the line bundle does. -/
theorem finite_free_tensor (J : Type) [Finite J] (L : X.Modules)
    (n : ℕ) (h : Module.Finite k (Cohomology L n)) :
    Module.Finite k (Cohomology ((SheafOfModules.free J : X.Modules) ⊗ L) n) := by
  classical
  let _ := Fintype.ofFinite J
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let A := fun _ : J ↦ 𝟙_ X.Modules
  let e : (⨁ A) ≅ (SheafOfModules.free J : X.Modules) :=
    TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) J
  let f : (SheafOfModules.free J : X.Modules) ⊗ L ≅ ⨁ (fun _ : J ↦ L) :=
    whiskerRightIso e.symm L ≪≫ rightDistributor _ L ≪≫
      biproduct.mapIso (fun _ ↦ λ_ L)
  apply (finiteDimensional_cohomology_congr k f n).mpr
  exact Module.Finite.equiv (cohomologyBiproductLinearEquiv k (fun _ : J ↦ L) n).symm

/-- A quotient inherits finiteness from the middle sheaf and the next
cohomology of its kernel. -/
theorem finite_quotient {P M : X.Modules} (f : P ⟶ M) [Epi f]
    (n : ℕ) (hP : Module.Finite k (Cohomology P n))
    (hK : Module.Finite k (Cohomology (kernel f) (n + 1))) :
    Module.Finite k (Cohomology M n) := by
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
  let d := cohomologyδBaseLinear k X hS n (n+1) rfl
  have hex : Function.Exact (cohomologyMapBaseLinear k X f n) d.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
    exact exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS n
  exact Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict _)

/-- Untwist a finite free epimorphism by tensoring with the inverse line bundle. -/
theorem untwist {F : X.Modules} (L : InvertibleSheaf X) {J : Type}
    (q : (SheafOfModules.free J : X.Modules) ⟶ F ⊗ L.obj) [Epi q] :
    ∃ p : (SheafOfModules.free J : X.Modules) ⊗ L.dual.obj ⟶ F, Epi p := by
  let e : L.obj ⊗ L.dual.obj ≅ 𝟙_ X.Modules :=
    (L.tensorProductObjIso L.dual).symm ≪≫ L.tensorDualIsoSheaf ≪≫ InvertibleSheaf.trivialObjIsoUnit X
  have cancel {M N : X.Modules} (h : M ⊗ N ≅ 𝟙_ X.Modules) :
      tensorRight M ⋙ tensorRight N ≅ 𝟭 X.Modules :=
    (tensorRightTensor M N).symm ≪≫ (tensoringRight X.Modules).mapIso h ≪≫
      rightUnitorNatIso X.Modules
  let T := CategoryTheory.Equivalence.mk (tensorRight L.obj) (tensorRight L.dual.obj)
    (cancel e).symm (cancel ((β_ _ _) ≪≫ e))
  let a : (F ⊗ L.obj) ⊗ L.dual.obj ≅ F :=
    (α_ _ _ _) ≪≫ (tensorLeft F).mapIso e ≪≫ ρ_ F
  exact ⟨T.inverse.map q ≫ a.hom, inferInstance⟩

/-- Finiteness descends from the top possible cohomological degree, by
resolving each coherent sheaf by a finite sum of negative twists. -/
theorem finite_of_ample [IsLocallyNoetherian X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple)
    (hpow : ∀ m n : ℕ, Module.Finite k (Cohomology (rightPow L m).dual.obj n))
    (d : ℕ) (hd : ∀ (M : X.Modules) [M.IsQuasicoherent] (n : ℕ), d ≤ n →
      Subsingleton (Cohomology M n))
    (M : X.Modules) [M.IsFinitePresentation] (n : ℕ) :
    Module.Finite k (Cohomology M n) := by
  suffices aux : ∀ r : ℕ, ∀ (N : X.Modules) [N.IsFinitePresentation] (j : ℕ),
      d ≤ j + r → Module.Finite k (Cohomology N j) from aux d M n (by omega)
  intro r
  induction r with
  | zero =>
    intro N hN j hj
    have : N.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N
    have := hd N j hj
    infer_instance
  | succ r ih =>
    intro N hN j hj
    have : N.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N
    obtain ⟨m, J, hJ, q, hq⟩ := exists_epi_free_twist_of_ample N L hL
    obtain ⟨p, hp⟩ := untwist (rightPow L m) q
    have : SheafOfModules.isInvertible X (rightPow L m).dual.obj := (rightPow L m).dual.property
    have : (rightPow L m).dual.obj.IsFinitePresentation := inferInstance
    let P : X.Modules := (SheafOfModules.free J : X.Modules) ⊗ (rightPow L m).dual.obj
    have : P.IsFinitePresentation := by
      have : (SheafOfModules.free J : X.Modules).IsFinitePresentation :=
        TauCeti.SheafOfModules.isFinitePresentation_free J
      exact TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
        (M := (SheafOfModules.free J : X.Modules)) (N := (rightPow L m).dual.obj)
    have : P.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation P
    have : (kernel p).IsFinitePresentation :=
      Scheme.Modules.isFinitePresentation_kernel (M := P) p
    exact finite_quotient k p j (finite_free_tensor k J _ j (hpow m j))
      (ih (kernel p) (j+1) (by omega))

section ProjectiveSpace
variable (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
local notation "A" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k V

omit [Module.Finite k V] in
/-- On a projective space of positive dimension, all negative powers
of the hyperplane bundle have finite cohomology in every degree. -/
theorem finite_negative_twist {ι : Type} [Finite ι] [Nontrivial ι] (b : Module.Basis ι k V)
    (m n : ℕ) :
    let L : InvertibleSheaf (Proj A) := ⟨Proj.twistingSheaf A (1 : ℤ), inferInstance⟩
    Module.Finite k (Cohomology (rightPow L m).dual.obj n) := by
  intro L
  let K : InvertibleSheaf (Proj A) := ⟨Proj.twistingSheaf A (-(m : ℤ)), inferInstance⟩
  have he : LineBundleClass.mk K = LineBundleClass.mk L ^ (-(m : ℤ)) :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow
      (SymmetricAlgebra.ι k V) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k V)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k V id (by simp)) _
  rw [zpow_neg, zpow_natCast, ← rightPow_class, LineBundleClass.inv_mk,
    LineBundleClass.mk_eq_mk_iff] at he
  exact (finiteDimensional_cohomology_congr k he.some n).mp
    (b.finite_cohomology_twistingSheaf (-(m : ℤ)) n)

/-- Descending induction applies on projective space using its coordinate affine cover. -/
theorem finite_projectiveSpace {ι : Type} [Finite ι] [Nontrivial ι] (b : Module.Basis ι k V)
    (M : (Proj A).Modules) [M.IsFinitePresentation] (n : ℕ) :
    Module.Finite k (Cohomology M n) := by
  let _ := Fintype.ofFinite ι
  let p := TauCeti.SymmetricAlgebra.projToSpec k V
  have : IsLocallyNoetherian (Proj A) := LocallyOfFiniteType.isLocallyNoetherian p
  have : QuasiSeparatedSpace (Proj A) := (quasiSeparated_iff_quasiSeparatedSpace p).mp inferInstance
  let L : InvertibleSheaf (Proj A) := ⟨Proj.twistingSheaf A (1 : ℤ), inferInstance⟩
  refine finite_of_ample k L (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k V one_pos)
    (finite_negative_twist k V b) (Fintype.card ι) ?_ M n
  intro N hN j hj
  exact b.subsingleton_cohomology_proj_of_card_le N j hj

end ProjectiveSpace

/-- Positive cohomology of coherent sheaves on projective schemes is
finite over the ground field. An ambient projective space of dimension
at most zero is handled by the single affine chart. -/
theorem finite_projective_pos [X.IsProjectiveOver k]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) (hn : 0 < n) :
    Module.Finite k (Cohomology M n) := by
  obtain ⟨V, _, _, _, f, hf, hfk⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  by_cases hr : Module.finrank k V ≤ 1
  · obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hr
    have hs : Submodule.span k (Set.range (fun _ : Unit ↦ v)) = ⊤ := by
      apply top_unique
      intro w _
      obtain ⟨a,rfl⟩ := hv w
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨(), rfl⟩)
    have : Subsingleton (Cohomology M n) :=
      f.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
        (fun _ : Unit ↦ v) hs M n (by rw [Fintype.card_unit]; omega)
    infer_instance
  have : Nontrivial (Fin (Module.finrank k V)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have : IsLocallyNoetherian (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V)) :=
    LocallyOfFiniteType.isLocallyNoetherian (TauCeti.SymmetricAlgebra.projToSpec k V)
  exact (f.moduleFinite_cohomology_pushforward_iff k M n).mp
    (finite_projectiveSpace k V (Module.finBasis k V) ((pushforward f).obj M) n)

end DKInequality.ProjectiveFiniteness