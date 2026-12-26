module

public import DKInequality.FourfoldRowLineClass
public import DKInequality.PlaneIdealSequence
public import DKInequality.FourfoldRowProductChart
import DKInequality.FourfoldPivotCoverage
import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-! The Koszul sequence of the ruling on an integral scheme over the projective line. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open scoped MonoidalCategory

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {T : Scheme.{0}} [IsIntegral T] (p : T ⟶ Proj (projectiveGrading ℂ 1))
  [Surjective p]

abbrev rulingLine := (InvertibleSheaf.pullback p).obj (projectiveOOne ℂ 1)
abbrev rulingIdeal (i : Fin 2) := (sectionZeroIdeal _ (projectiveCoordinate ℂ 1 i)).comap p

theorem rulingIdeal_class (i : Fin 2) :
    (rulingIdeal p i).IsEffectiveCartier ∧
    Nonempty ((rulingIdeal p i).sheaf ≅ (rulingLine p).dual.obj) := by
  let y := (incidenceOpenSpecIsoAt ℂ 1 i).hom
    (Classical.arbitrary (Spec (CommRingCat.of (MvPolynomial (Fin 1) ℂ))))
  obtain ⟨x, hx⟩ := p.surjective y.val
  have hn : x ∉ (rulingIdeal p i).support := by
    change x ∈ (rulingIdeal p i).support.compl
    rw [rulingIdeal, compl_support_comap, ← lineSectionOpen_eq_support_compl,
      lineSectionOpen_projectiveCoordinate]
    change p x ∈ (projectiveChartAt ℂ 1 i).val
    rw [hx]
    exact y.property
  rw [rulingIdeal, sectionZeroIdeal_comap] at hn ⊢
  obtain ⟨hI, he⟩ := row_section_class _ _ x hn
  rw [LineBundleClass.inv_mk] at he
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  exact ⟨hI, ⟨(eqToIso hI.toInvertibleSheaf_obj).symm ≪≫ e⟩⟩

omit [IsIntegral T] [Surjective p] in
theorem rulingIdeal_cover : rulingIdeal p 0 ⊔ rulingIdeal p 1 = ⊤ := by
  rw [← support_eq_bot_iff, support_sup]
  apply bot_unique
  intro x hx
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_projectiveChartAt ℂ 1).ge (Set.mem_univ (p x)))
  rw [← lineSectionOpen_projectiveCoordinate, lineSectionOpen_eq_support_compl] at hj
  have hm : x ∈ (rulingIdeal p j).support := by
    fin_cases j
    · exact hx.1
    · exact hx.2
  rw [rulingIdeal, support_comap] at hm
  exact hj hm

/-- The exact sequence giving the square-zero relation for 1 − [p*𝒪(-1)]. -/
theorem ruling_exact_sequence :
    let H := (rulingLine p).dual.obj
    ∃ S : ShortComplex T.Modules, S.ShortExact ∧ Nonempty (S.X₁ ≅ H ⊗ H) ∧
      Nonempty (S.X₂ ≅ H ⊞ H) ∧ Nonempty (S.X₃ ≅ 𝟙_ T.Modules) := by
  let I := rulingIdeal p 0
  let J := rulingIdeal p 1
  have ht : I ⊔ J = ⊤ := rulingIdeal_cover p
  obtain ⟨hI, ⟨a⟩⟩ := rulingIdeal_class p 0
  obtain ⟨hJ, ⟨b⟩⟩ := rulingIdeal_class p 1
  have hm : I ⊓ J = I * J := by
    ext U : 2
    apply Eq.symm
    apply Ideal.mul_eq_inf_of_isCoprime
    exact Ideal.isCoprime_iff_sup_eq.mpr (congrArg (fun K : T.IdealSheafData ↦ K.ideal U) ht)
  refine ⟨(IdealPair.intersection_square I J).shortComplex', IdealPair.short_exact I J,
    ⟨?_⟩, ⟨biprod.mapIso a b⟩, ⟨eqToIso (congrArg Scheme.IdealSheafData.sheaf ht) ≪≫
      asIso (⊤ : T.IdealSheafData).sheafι⟩⟩
  have e := hI.toInvertibleSheaf.tensorProductObjIso hJ.toInvertibleSheaf
  rw [InvertibleSheaf.tensorProduct_obj, IsEffectiveCartier.toInvertibleSheaf_obj,
    IsEffectiveCartier.toInvertibleSheaf_obj] at e
  exact eqToIso (congrArg Scheme.IdealSheafData.sheaf hm) ≪≫
    (tensorProductSheafIso I hJ).symm ≪≫ e ≪≫ (a ⊗ᵢ b)

end DKInequality.ProjectiveFourfold
