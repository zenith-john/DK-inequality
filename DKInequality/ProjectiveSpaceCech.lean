module

public import DKInequality.ProjectiveSpaceFrameCover

/-! A finite affine Čech cover compares the cohomology of line bundles
with that of their pullbacks to products with projective space. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory

public section
noncomputable section
namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (m : ℕ)

private def cohomologyIsoOfPreimageCover
    {X : Scheme.{u}} (f : X ⟶ S) {ι : Type u} [Finite ι] (U : ι → S.Opens)
    (ha : ∀ b : Finset ι, b.Nonempty → IsAffineOpen (b.inf U)) (hc : (⨆ i, U i) = ⊤)
    (M : X.Modules) (N : S.Modules) [N.IsQuasicoherent]
    (e : N ≅ (Scheme.Modules.pushforward f).obj M)
    (hv : ∀ b : Finset ι, b.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (f ⁻¹ᵁ b.inf U))) (n : ℕ) :
    AddCommGrpCat.of (Cohomology N n) ≅ AddCommGrpCat.of (Cohomology M n) := by
  let F := ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj
  let G := ((SheafOfModules.toSheaf S.ringCatSheaf).obj N).obj
  let H := ((SheafOfModules.toSheaf S.ringCatSheaf).obj ((Scheme.Modules.pushforward f).obj M)).obj
  let d : G ≅ H := ((SheafOfModules.toSheaf S.ringCatSheaf) ⋙
    sheafToPresheaf _ _).mapIso e
  let c : (cechComplexFunctor U).obj H ≅
      (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).obj F :=
    (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map f.base) U F
      fun _ _ ↦ inferInstance).symm
  have h (b : Finset ι) (hb : b.Nonempty) (q : ℕ) :
      Subsingleton (cohomologyOn M (q + 1) (b.inf fun i ↦ f ⁻¹ᵁ U i)) := by
    rw [← f.preimage_finset_inf b U]
    exact hv b hb q
  exact (Scheme.Modules.homologyCechComplexIsoCohomology U ha hc N n).symm ≪≫
    HomologicalComplex.homologyMapIso ((cechComplexFunctor U).mapIso d ≪≫ c) n ≪≫
    TauCeti.Topology.homologyCechComplexIsoH (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hc)
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) h n

variable [CompactSpace S] [S.IsSeparated]

/-- Pulling a line bundle back along the projection from a product with
projective space preserves its cohomology groups in every degree. -/
def projectiveSpaceProductCohomologyIso (L : InvertibleSheaf S) (n : ℕ) :
    AddCommGrpCat.of (Cohomology L.obj n) ≅
      AddCommGrpCat.of (Cohomology
        ((Scheme.Modules.pullback (pullback.fst s (projectiveSpaceMap k m))).obj L.obj) n) := by
  let π := pullback.fst s (projectiveSpaceMap k m)
  let U := (exists_affine_frame_cover L).choose_spec.choose
  have hc := (exists_affine_frame_cover L).choose_spec.choose_spec
  let E := (InvertibleSheaf.toFiniteLocallyFree S).obj L
  let e : L.obj ≅ (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj L.obj) :=
    projectiveSpaceProductBundlePushforwardIso s m E
  refine cohomologyIsoOfPreimageCover π U (fun b hb ↦ (hc.2 b hb).1) hc.1 _ _ e ?_ n
  intro b hb q
  obtain ⟨ha, v, hv⟩ := hc.2 b hb
  exact projectiveSpaceProduct_cohomologyOn_succ s m L ha v hv q

/-- The structure sheaf comparison for an arbitrary compact separated base. -/
def projectiveSpaceProductUnitCohomologyIso (n : ℕ) :
    AddCommGrpCat.of (Cohomology (SheafOfModules.unit S.ringCatSheaf) n) ≅
      AddCommGrpCat.of (Cohomology (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf) n) := by
  let π := pullback.fst s (projectiveSpaceMap k m)
  let 𝒰 := S.affineCover.finiteSubcover
  let U := fun i ↦ (𝒰.f i).opensRange
  have ha (b : Finset 𝒰.I₀) (hb : b.Nonempty) : IsAffineOpen (b.inf U) :=
    IsAffineOpen.finset_inf b hb fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  exact cohomologyIsoOfPreimageCover π U ha 𝒰.iSup_opensRange _ _
    (projectiveSpaceProductUnitPushforwardIso s m)
    (fun b hb q ↦ projectiveSpaceProduct_unit_cohomologyOn_succ s m (ha b hb) q) n

/-- Transport acyclicity without imposing a particular bundled presentation
of the line bundle. -/
theorem projectiveSpaceProduct_subsingleton_cohomology (L : InvertibleSheaf S) (n : ℕ)
    (h : Subsingleton (Cohomology L.obj n)) :
    Subsingleton (Cohomology
      ((Scheme.Modules.pullback (pullback.fst s (projectiveSpaceMap k m))).obj L.obj) n) :=
  (projectiveSpaceProductCohomologyIso s m L n).symm.addCommGroupIsoToAddEquiv.injective.subsingleton

theorem projectiveSpaceProduct_subsingleton_unit_cohomology (n : ℕ)
    (h : Subsingleton (Cohomology (SheafOfModules.unit S.ringCatSheaf) n)) :
    Subsingleton (Cohomology (SheafOfModules.unit (projectiveSpaceProduct s m).ringCatSheaf) n) :=
  (projectiveSpaceProductUnitCohomologyIso s m n).symm.addCommGroupIsoToAddEquiv.injective.subsingleton

end DKInequality
