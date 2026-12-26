module

public import DKInequality.ProjectiveSpaceCohomology
public import DKInequality.LineBundleProducts
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-! Acyclic covers for the pullback of an invertible sheaf under projection
from the product with projective space. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory

public section
noncomputable section
namespace DKInequality

universe u

variable {k : Type u} [Field k] {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (m : ℕ)

private theorem trivial_on_affine_frame (L : InvertibleSheaf S) {U : S.Opens}
    (hU : IsAffineOpen U) (v : Γ(L.obj, U)) (hv : L.obj.nonvanishingLocus v = U) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj L.obj ≅ 𝟙_ U.toScheme.Modules) := by
  have : IsAffine U.toScheme := hU
  let V : U.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let M := (InvertibleSheaf.pullback U.ι).obj L
  have hu : V.val ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.property
  let t : Γ(M.obj, ⊤) := U.ι.pullbackSectionsLE L.obj U V.val hu v
  have ht : ⊤ ≤ M.obj.nonvanishingLocus t :=
    (nonvanishingLocus_pullback_affine_frame U.ι L ⟨U, hU⟩ V hu v hv).ge
  have := TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (M.obj.sectionsEquivTop.symm t)
    fun W ↦ by
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
      exact (Scheme.Modules.le_nonvanishingLocus_iff t (𝟙 ⊤)).mp ht W.unop W.unop.leTop
  exact ⟨(asIso (M.obj.unitHomEquiv.symm (M.obj.sectionsEquivTop.symm t))).symm⟩

/-- The pullback of a line bundle is acyclic over any affine open on which
the line bundle admits a frame. -/
theorem projectiveSpaceProduct_cohomologyOn_succ (L : InvertibleSheaf S)
    {U : S.Opens} (hU : IsAffineOpen U) (v : Γ(L.obj, U)) (hv : L.obj.nonvanishingLocus v = U)
    (q : ℕ) :
    let π := pullback.fst s (projectiveSpaceMap k m)
    Subsingleton (cohomologyOn ((Scheme.Modules.pullback π).obj L.obj) (q + 1) (π ⁻¹ᵁ U)) := by
  intro π
  let X := projectiveSpaceProduct s m
  let V := π ⁻¹ᵁ U
  let M := (Scheme.Modules.pullback π).obj L.obj
  let N : X.Modules := SheafOfModules.unit X.ringCatSheaf
  obtain ⟨e⟩ := trivial_on_affine_frame L hU v hv
  let a : M.restrict V.ι ≅ N.restrict V.ι :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app M ≪≫
    (Scheme.Modules.pullbackComp V.ι π).app L.obj ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι π U).symm).app L.obj ≪≫
    ((Scheme.Modules.pullbackComp (π ∣_ U) U.ι).app L.obj).symm ≪≫
    (Scheme.Modules.pullback (π ∣_ U)).mapIso e ≪≫
    Scheme.Modules.pullbackObjUnitIso (π ∣_ U) ≪≫
    eqToIso (TauCeti.SheafOfModules.tensorUnit_eq V.toScheme.sheaf) ≪≫
    (Scheme.Modules.restrictUnitIso V.ι).symm
  let c := Scheme.Modules.cohomologyOnOpensRangeIso V.ι M (q + 1) ≪≫
    (cohomologyFunctor V.toScheme (q + 1)).mapIso a ≪≫
    (Scheme.Modules.cohomologyOnOpensRangeIso V.ι N (q + 1)).symm
  have : Subsingleton (cohomologyOn N (q + 1) V.ι.opensRange) := by
    rw [Scheme.Opens.opensRange_ι]
    exact projectiveSpaceProduct_unit_cohomologyOn_succ s m hU q
  have hc : Subsingleton (cohomologyOn M (q + 1) V.ι.opensRange) :=
    c.addCommGroupIsoToAddEquiv.injective.subsingleton
  rw [Scheme.Opens.opensRange_ι] at hc
  exact hc

/-- A finite affine cover trivializing the bundle on all its nonempty
finite intersections, with no condition on the rank of the projective factor. -/
theorem exists_affine_frame_cover [CompactSpace S] [S.IsSeparated] (L : InvertibleSheaf S) :
    ∃ (J : Finset S) (U : J → S.Opens), (⨆ i, U i) = ⊤ ∧
      ∀ b : Finset J, b.Nonempty → IsAffineOpen (b.inf U) ∧
        ∃ v : Γ(L.obj, b.inf U), L.obj.nonvanishingLocus v = b.inf U := by
  classical
  have hlocal (x : S) : ∃ (U : S.Opens) (v : Γ(L.obj, U)), x ∈ U ∧ IsAffineOpen U ∧
      L.obj.nonvanishingLocus v = U := by
    obtain ⟨D, t, hxD⟩ := L.obj.exists_mem_trivialization x
    obtain ⟨U, hU, hx, hUD⟩ := exists_isAffineOpen_mem_and_subset hxD
    have hUD : U ≤ D := hUD
    exact ⟨U, L.obj.presheaf.map (homOfLE hUD).op (Scheme.Modules.trivializationGenerator L.obj t),
      hx, hU, by rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr hUD]⟩
  choose V v hx ha hv using hlocal
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (V x : Set S))
    (fun x ↦ (V x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let U (i : J) := V i.val
  refine ⟨J, U, top_unique fun x _ ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  · obtain ⟨y, hy⟩ := hb
    have hle : b.inf U ≤ V y.val := Finset.inf_le hy
    refine ⟨IsAffineOpen.finset_inf b ⟨y, hy⟩ (fun i _ ↦ ha i.val),
      L.obj.presheaf.map (homOfLE hle).op (v y.val), ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_map, hv, inf_eq_left.mpr hle]

end DKInequality
