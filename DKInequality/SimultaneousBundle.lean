module

public import DKInequality.SimultaneousExtension
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-! Simultaneous self-extensions are vector bundles. They remain exact
under arbitrary pullback. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts

theorem Presentation.split_of_all {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {O : C} {d : ℕ} {T : Fin d → SelfExt O}
    (P : Presentation T) (F : C ⥤ D) [F.Additive] (h : ∀ i, IsSplitEpi (F.map (T i).b)) :
    IsSplitEpi (F.map P.b) := by
  classical
  choose l hl using fun i ↦ P.lift_basis F i (h i)
  let p := fun _ : Fin d ↦ O
  refine IsSplitEpi.mk' ⟨∑ i, F.map (biproduct.π p i) ≫ l i, ?_⟩
  rw [Preadditive.sum_comp]
  simp only [Category.assoc, ← hl, basisMap, p, ← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]

variable {X Y : Scheme.{0}} {d : ℕ}

theorem copies_bundle (X : Scheme.{0}) (d : ℕ) :
    isFiniteLocallyFree X (copies (𝟙_ X.Modules) d) := by
  let e : copies (𝟙_ X.Modules) d ≅ (SheafOfModules.free (Fin d) : X.Modules) :=
    TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) (Fin d)
  exact (isFiniteLocallyFree X).prop_of_iso e.symm (FiniteLocallyFreeSheaf.free X (Fin d)).property

variable {T : Fin d → SelfExt (𝟙_ X.Modules)} (P : Presentation T)

theorem Presentation.locally_split :
    ∃ U : X → X.Opens, iSup U = ⊤ ∧ ∀ x, Nonempty
      (((ShortComplex.mk P.a P.b P.zero).map (restrictFunctor (U x).ι)).Splitting) := by
  choose W hw hs using fun i ↦ unitExtension_splits_locally (T i).exact
  have h (x : X) (i : Fin d) : ∃ y, x ∈ W i y :=
    TopologicalSpace.Opens.mem_iSup.mp (by rw [hw]; trivial)
  choose y hy using h
  let U (x : X) : X.Opens :=
    ⟨⋂ i, (W i (y x i) : Set X), isOpen_iInter_of_finite fun i ↦ (W i _).isOpen⟩
  refine ⟨U, top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    ⟨x, Set.mem_iInter.mpr (hy x)⟩, ?_⟩
  intro x
  let F := restrictFunctor (U x).ι
  have he := P.exact.map_of_exact F
  have : IsSplitEpi (F.map P.b) := by
    apply P.split_of_all F
    intro i
    have hle : U x ≤ W i (y x i) := Set.iInter_subset _ i
    let j := X.homOfLE hle
    let G := restrictFunctor (W i (y x i)).ι ⋙ restrictFunctor j
    let e : F ≅ G := restrictFunctorCongr (X.homOfLE_ι hle).symm ≪≫
      restrictFunctorComp j (W i (y x i)).ι
    obtain ⟨s⟩ := hs i (y x i)
    have : IsSplitEpi (G.map (T i).b) := (s.map (restrictFunctor j)).isSplitEpi_g
    rw [show F.map (T i).b = e.hom.app _ ≫ G.map (T i).b ≫ e.inv.app _ from by
      rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app, Category.comp_id]]
    infer_instance
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ he.exact (section_ (F.map P.b))
    (IsSplitEpi.id _) he.mono_f⟩

theorem Presentation.bundle : isFiniteLocallyFree X P.V := by
  obtain ⟨U, hU, h⟩ := P.locally_split
  apply (isFiniteLocallyFree_iff_forall_pullback (X.openCoverOfIsOpenCover U hU) P.V).mpr
  intro x
  obtain ⟨s⟩ := h x
  let Z := (U x).toScheme
  let e := restrictFunctorIsoPullback (U x).ι
  let F := Scheme.Modules.pullback (U x).ι
  let l : F.obj P.V ≅ F.obj (𝟙_ X.Modules) ⊞ F.obj (copies (𝟙_ X.Modules) d) :=
    (e.app _).symm ≪≫ s.isoBinaryBiproduct ≪≫ biprod.mapIso (e.app _) (e.app _)
  obtain ⟨h₁,h₂⟩ := copies_bundle X d
  obtain ⟨h₃,h₄⟩ := (isMonoidal_isFiniteLocallyFree X).prop_unit
  exact (isFiniteLocallyFree Z).prop_of_iso l.symm
    ⟨isLocallyFree_biprod _ _, isFinitePresentation_biprod _ _⟩

theorem Presentation.pullback_exact (f : Y ⟶ X) :
    ((ShortComplex.mk P.a P.b P.zero).map (Scheme.Modules.pullback f)).ShortExact := by
  obtain ⟨U,hU,h⟩ := P.locally_split
  exact locallySplit_shortExact_pullback P.exact U hU h f

end DKInequality.InfinitesimalTwist
