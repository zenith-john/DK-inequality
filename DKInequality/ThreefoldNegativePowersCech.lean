module

public import DKInequality.ThreefoldProjEulerCoefficients
import all DKInequality.ThreefoldProjEulerCech
import all TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! A splitting after direct image gives injectivity in cohomology when both
sheaves are acyclic on the preimages of a common basis of affine opens. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace AcyclicPreimages

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {ι : Type} [Finite ι] (U : ι → Y.Opens)
  (ha : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
  (hc : ⨆ i, U i = ⊤)
  (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
  (hv : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
    Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))

include ha hc hv in
private theorem comparison_map {N : X.Modules} [((pushforward f).obj N).IsQuasicoherent]
    (hw : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn N (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (g : M ⟶ N) (n : ℕ) :
    (cohomologyFunctor Y n).map ((pushforward f).map g) ≫
        (comparison f U ha hc N hw n).hom =
      (comparison f U ha hc M hv n).hom ≫ (cohomologyFunctor X n).map g := by
  have h₁ := homologyMap_comp_homologyCechComplexIsoCohomology_hom U ha hc
    ((pushforward f).map g) n
  have h₂ := congrArg (HomologicalComplex.homologyMap · n)
    (f.cechComplexPushforwardIso_naturality U g)
  have h₃ := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom
    (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hc) hv hw
    ((SheafOfModules.toSheaf X.ringCatSheaf).map g) n
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  simp only [comparison, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.homologyMapIso_hom]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Iso.eq_inv_comp _).2 ?_
  exact (Category.assoc _ _ _).symm.trans <| (h₁.symm =≫ _).trans <|
    (Category.assoc _ _ _).trans <| (_ ≫= Iso.hom_inv_id_assoc _ _).trans <|
    (Category.assoc _ _ _).symm.trans <| (h₂ =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= h₃).trans (Category.assoc _ _ _).symm

end AcyclicPreimages

namespace AcyclicCoefficients

variable {X Y : Scheme.{0}} {p : Y ⟶ X} [X.IsSeparated] [CompactSpace X]
    {M N : Y.Modules} [((pushforward p).obj M).IsQuasicoherent]
    [((pushforward p).obj N).IsQuasicoherent]

/-- A split monomorphism on direct images is injective on cohomology upstairs. -/
theorem injective_of_split (h : AcyclicCoefficients p M) (h' : AcyclicCoefficients p N)
    (g : M ⟶ N) [IsSplitMono ((pushforward p).map g)] (n : ℕ) :
    Function.Injective (cohomologyMap g n) := by
  classical
  choose D₁ hx₁ hv₁ using h
  choose D₂ hx₂ hv₂ using h'
  let D (x : X) := D₁ x ⊓ D₂ x
  have hx (x : X) : x ∈ D x := ⟨hx₁ x, hx₂ x⟩
  choose V ha hV hs using fun x ↦ exists_isAffineOpen_mem_and_subset (hx x)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hV x⟩)
  let U (i : J) := V i.val
  have hc : ⨆ i, U i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  have hai (b : Finset J) (hb : b.Nonempty) : IsAffineOpen (b.inf U) :=
    IsAffineOpen.finset_inf b hb (fun i _ ↦ ha i.val)
  have hM (b : Finset J) (hb : b.Nonempty) (q : ℕ) :
      Subsingleton (cohomologyOn M (q + 1) (b.inf fun i ↦ p ⁻¹ᵁ U i)) := by
    rw [← p.preimage_finset_inf b U]
    obtain ⟨i, hi⟩ := hb
    have hle : b.inf U ≤ V i.val := Finset.inf_le hi
    exact hv₁ i.val _ (hle.trans ((hs i.val).trans inf_le_left)) (hai b ⟨i, hi⟩) q
  have hN (b : Finset J) (hb : b.Nonempty) (q : ℕ) :
      Subsingleton (cohomologyOn N (q + 1) (b.inf fun i ↦ p ⁻¹ᵁ U i)) := by
    rw [← p.preimage_finset_inf b U]
    obtain ⟨i, hi⟩ := hb
    have hle : b.inf U ≤ V i.val := Finset.inf_le hi
    exact hv₂ i.val _ (hle.trans ((hs i.val).trans inf_le_right)) (hai b ⟨i, hi⟩) q
  let e := AcyclicPreimages.comparison p U hai hc M hM n
  let d := AcyclicPreimages.comparison p U hai hc N hN n
  have hn := AcyclicPreimages.comparison_map p U hai hc M hM hN g n
  have he : (cohomologyFunctor Y n).map g =
      e.inv ≫ (cohomologyFunctor X n).map ((pushforward p).map g) ≫ d.hom := by
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc]
    exact hn.symm
  have hi : Mono ((cohomologyFunctor Y n).map g) := by rw [he]; infer_instance
  rw [cohomologyFunctor_map] at hi
  exact (AddCommGrpCat.mono_iff_injective _).mp hi

/-- Dimension shifting with a map that becomes split after pushforward. -/
theorem vanish_kernel {S : ShortComplex Y.Modules} (hs : S.ShortExact)
    [((pushforward p).obj S.X₂).IsQuasicoherent] [((pushforward p).obj S.X₃).IsQuasicoherent]
    (h₂ : AcyclicCoefficients p S.X₂) (h₃ : AcyclicCoefficients p S.X₃)
    [IsSplitMono ((pushforward p).map S.g)] (n : ℕ)
    (hz : Subsingleton (Cohomology S.X₃ n)) :
    Subsingleton (Cohomology S.X₁ (n+1)) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  have h : cohomologyMap S.f (n+1) z = 0 := by
    apply injective_of_split h₂ h₃ S.g (n+1)
    rw [map_zero]
    exact (exact_cohomologyMap_cohomologyMap hs (n+1) _).mpr ⟨z, rfl⟩
  obtain ⟨t,rfl⟩ := (exact_cohomologyδ_cohomologyMap hs n (n+1) rfl z).mp h
  rw [Subsingleton.elim t 0, map_zero]

end AcyclicCoefficients
end DKInequality
