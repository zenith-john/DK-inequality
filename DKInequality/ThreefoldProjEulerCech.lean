module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import all TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! A linear version of the comparison of Čech complexes for a direct
image and the preimage cover. Affineness upstairs is replaced by acyclicity
on finite intersections of the preimage cover. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace AcyclicPreimages

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {ι : Type} [Finite ι] (U : ι → Y.Opens)
  (ha : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
  (hc : ⨆ i, U i = ⊤)
  (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
  (hv : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
    Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))

private def comparison (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (homologyCechComplexIsoCohomology U ha hc _ n).symm ≪≫
    HomologicalComplex.homologyMapIso (f.cechComplexPushforwardIso U M) n ≪≫
    TauCeti.Topology.homologyCechComplexIsoH (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hc)
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) hv n

include ha hc hv in
private theorem comparison_naturality (g : M ⟶ M) (n : ℕ) :
    (cohomologyFunctor Y n).map ((pushforward f).map g) ≫
        (comparison f U ha hc M hv n).hom =
      (comparison f U ha hc M hv n).hom ≫ (cohomologyFunctor X n).map g := by
  have h₁ := homologyMap_comp_homologyCechComplexIsoCohomology_hom U ha hc
    ((pushforward f).map g) n
  have h₂ := congrArg (HomologicalComplex.homologyMap · n)
    (f.cechComplexPushforwardIso_naturality U g)
  have h₃ := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom
    (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hc) hv hv
    ((SheafOfModules.toSheaf X.ringCatSheaf).map g) n
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  simp only [comparison, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.homologyMapIso_hom]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Iso.eq_inv_comp _).2 ?_
  exact (Category.assoc _ _ _).symm.trans <| (h₁.symm =≫ _).trans <|
    (Category.assoc _ _ _).trans <| (_ ≫= Iso.hom_inv_id_assoc _ _).trans <|
    (Category.assoc _ _ _).symm.trans <| (h₂ =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= h₃).trans (Category.assoc _ _ _).symm

variable (k : Type) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))]

/-- Comparing the two Čech complexes preserves the action of the ground field. -/
def linearEquiv (n : ℕ) : Cohomology ((pushforward f).obj M) n ≃ₗ[k] Cohomology M n where
  __ := (comparison f U ha hc M hv n).addCommGroupIsoToAddEquiv
  map_smul' r z := by
    have hr : f.appTop (baseRingToGlobalSections k Y r) = baseRingToGlobalSections k X r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
    have h := ConcreteCategory.congr_hom (comparison_naturality f U ha hc M hv
      (M.globalSectionsSmul (f.appTop (baseRingToGlobalSections k Y r))) n) z
    rw [pushforward_map_globalSectionsSmul, hr] at h
    erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
    change (comparison f U ha hc M hv n).hom (r • z) = r • (comparison f U ha hc M hv n).hom z
    simp only [base_smul_cohomology, cohomology_smul]
    exact h

include ha hc hv in
theorem euler_eq (n : ℕ) :
    eulerCharBelow k X M n = eulerCharBelow k Y ((pushforward f).obj M) n := by
  induction n with
  | zero => rw [eulerCharBelow_zero, eulerCharBelow_zero]
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih, (linearEquiv f U ha hc M hv k n).finrank_eq]

end AcyclicPreimages
end DKInequality