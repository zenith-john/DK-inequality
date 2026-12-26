module

public import DKInequality.ThreefoldExceptionalConormal
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import all DKInequality.ThreefoldTarget

/-! Signed exceptional powers on the projective line presentation of the exceptional curve. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint s)

local notation "E" => threefoldExceptional o
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n)
    inferInstance : InvertibleSheaf (projectiveLine k))

/-- Top cohomology on the projective line counts the negative monomials of degree `a`. -/
private theorem projectiveLine_h₁ (k : Type u) [Field k] (a : ℤ) :
    Module.finrank k (Scheme.Modules.Cohomology
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) a) 1) =
      (-a - 1).toNat := by
  let b := Pi.basisFun k (Fin 2)
  by_cases h : -2 < a
  · have := b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := a) (q := 1) (by norm_num; omega) (by decide)
    rw [Module.finrank_zero_of_subsingleton]
    omega
  let j := (-a - 2).toNat
  have hj : (j : ℤ) = -a - Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    unfold j
    omega
  let e := (TauCeti.SymmetricAlgebra.negativeExponentsEquivFinsuppDegree (Fin 2) hj).trans
    (Sym.equivFinsuppDegree (Fin 2) j).symm
  rw [b.finrank_cohomology_top_twistingSheaf a (n := 0) (by decide), Nat.card_congr e,
    Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_two]
  unfold j
  omega

/-- The Euler characteristic on the exceptional model, for all integer twists. -/
private theorem exceptional_model_degree (a : ℤ) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk (ℒ 1) ^ a) = a := by
  have hclass : LineBundleClass.mk (ℒ a) = LineBundleClass.mk (ℒ 1) ^ a :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow
      (fun i : ULift.{u} (Fin 2) ↦ projectiveLine.coord k i.down)
      (fun i ↦ projectiveLine.coord_mem k i.down)
      (by simpa only [iSup_ulift] using projectiveLine.iSup_basicOpen_coord_eq_top k) a
  have h₀ : Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 0) = 1 :=
    (projectiveLine.cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)
  rw [← hclass, LineBundleClass.eulerDegree_mk]
  have h₁ : Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp only [InvertibleSheaf.eulerDegree_eq_finrank_sub,
    projectiveLine.finrank_cohomology_zero_twistingSheaf, projectiveLine_h₁,
    h₁, h₀]
  omega

variable [SmoothOfRelativeDimension 2 s] [IsIntegral S]

/-- The line of the elementary-transform quotient really is the ordinary
`𝒪(m)` under one common presentation, uniformly in `m`. -/
theorem threefoldExceptionalTwist_projectiveLine :
    ∃ e : projectiveLine k ≅ E,
      e.hom ≫ threefoldExceptionalProjection o =
        TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k) ∧
      ∀ m : ℕ, LineBundleClass.pullback e.hom
        (LineBundleClass.mk (threefoldExceptionalTwist o m)) = LineBundleClass.mk (ℒ m) := by
  obtain ⟨e, he, hc⟩ := threefoldExceptional_projectiveLine_conormal o
  refine ⟨e, he, fun m ↦ ?_⟩
  rw [threefoldExceptionalTwist, LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_pow, hc]
  have hclass : LineBundleClass.mk (ℒ m) = LineBundleClass.mk (ℒ 1) ^ (m : ℤ) :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow
      (fun i : ULift.{u} (Fin 2) ↦ projectiveLine.coord k i.down)
      (fun i ↦ projectiveLine.coord_mem k i.down)
      (by simpa only [iSup_ulift] using projectiveLine.iSup_basicOpen_coord_eq_top k) m
  rw [hclass, zpow_natCast]

/-- All integral powers of the exceptional ideal have the predicted restriction degree
on the projective line presentation. -/
theorem threefoldExceptional_projectiveLine_zpow :
    ∃ e : projectiveLine k ≅ E,
      e.hom ≫ threefoldExceptionalProjection o =
        TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k) ∧
      ∀ a : ℤ, LineBundleClass.eulerDegree k
        (LineBundleClass.pullback e.hom (LineBundleClass.pullback (threefoldExceptionalι o)
          (LineBundleClass.mk (threefoldExceptionalIdealLine o) ^ a))) = a := by
  obtain ⟨e, he, hc⟩ := threefoldExceptional_projectiveLine_conormal o
  refine ⟨e, he, fun a ↦ ?_⟩
  rw [LineBundleClass.pullback_zpow, LineBundleClass.pullback_zpow, LineBundleClass.pullback_mk]
  change LineBundleClass.eulerDegree k
    (LineBundleClass.pullback e.hom (LineBundleClass.mk (threefoldExceptionalConormal o)) ^ a) = a
  rw [hc, exceptional_model_degree]

/-- The exceptional multiplicity is independent of the choice of presentation. -/
theorem threefoldExceptional_coefficient_unique (D D' : LineBundleClass S) (a a' : ℤ)
    (h : LineBundleClass.pullback (threefoldBaseBlowupMap o) D *
        (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ ^ a =
      LineBundleClass.pullback (threefoldBaseBlowupMap o) D' *
        (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ ^ a') : a = a' := by
  obtain ⟨e, _, he⟩ := threefoldExceptional_projectiveLine_zpow o
  have hh := congrArg (LineBundleClass.pullback (threefoldExceptionalι o)) h
  simp only [inv_zpow, ← zpow_neg] at hh
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
    threefoldExceptional_pullback_trivial, threefoldExceptional_pullback_trivial,
    one_mul, one_mul] at hh
  apply neg_injective
  rw [← he (-a), ← he (-a'), hh]

end DKInequality