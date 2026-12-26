module

public import DKInequality.ThreefoldProjEulerCharts
public import DKInequality.ThreefoldProjEulerCech
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import Mathlib.Algebra.Category.Grp.Zero

/-! Acyclic projections preserve Euler characteristics of vector bundles.
On a finite affine cover trivializing the bundle the preimages form a Leray
cover for its pullback. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.AcyclicProjection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {X Y : Scheme.{0}} {p : Y ⟶ X}

private theorem free_acyclic (I : Type) [Finite I] (n : ℕ)
    (h : Subsingleton (Cohomology (𝟙_ Y.Modules) n)) :
    Subsingleton (Cohomology (SheafOfModules.free (R := Y.ringCatSheaf) I) n) := by
  let _ : Fintype I := Fintype.ofFinite I
  let c := FiniteLocallyFreeSheaf.freeBicone Y I
  let H := cohomologyFunctor Y n
  have hz : IsZero (H.obj (𝟙_ Y.Modules)) := @AddCommGrpCat.isZero_of_subsingleton _ h
  have ht : ∑ i : I, c.π i ≫ c.ι i = 𝟙 c.pt :=
    IsBilimit.total (FiniteLocallyFreeSheaf.isBilimitFreeBicone Y I)
  have h' : IsZero (H.obj c.pt) := by
    rw [IsZero.iff_id_eq_zero, ← H.map_id, ← ht, H.map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [H.map_comp, hz.eq_of_tgt (H.map (c.π i)) 0, zero_comp]
  exact AddCommGrpCat.subsingleton_of_isZero h'

/-- Local vanishing for a pulled-back bundle above a frame of that bundle. -/
theorem local_vanishing (h : AcyclicProjection p) (E : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ D : X.Opens, x ∈ D ∧ ∀ U : X.Opens, U ≤ D → IsAffineOpen U → ∀ n : ℕ,
      Subsingleton (cohomologyOn ((Scheme.Modules.pullback p).obj E.obj) (n + 1) (p ⁻¹ᵁ U)) := by
  obtain ⟨V, hx, I, hI, _, he⟩ := frame E x
  obtain ⟨V', hx', hV'⟩ := h x
  refine ⟨V ⊓ V', ⟨hx, hx'⟩, ?_⟩
  intro U hu hU n
  let W := p ⁻¹ᵁ U
  obtain ⟨e⟩ := he U (hu.trans inf_le_left) hU
  have h₀ := (hV' U (hu.trans inf_le_right) hU).2 n
  let O := SheafOfModules.unit Y.ringCatSheaf
  let d := cohomologyOnOpensRangeIso W.ι O (n + 1) ≪≫
    (cohomologyFunctor W.toScheme (n + 1)).mapIso (restrictUnitIso W.ι ≪≫
      eqToIso (TauCeti.SheafOfModules.tensorUnit_eq W.toScheme.sheaf).symm)
  have h₀' : Subsingleton (cohomologyOn O (n + 1) W.ι.opensRange) := by
    rw [Scheme.Opens.opensRange_ι]
    exact h₀
  have hz : Subsingleton (Cohomology (𝟙_ W.toScheme.Modules) (n + 1)) := by
    exact d.symm.addCommGroupIsoToAddEquiv.injective.subsingleton
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hr : Set.range (W.ι ≫ p) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    exact t.property
  let j := IsOpenImmersion.lift hU.fromSpec (W.ι ≫ p) hr
  have hj : j ≫ hU.fromSpec = W.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
  let M := (Scheme.Modules.pullback p).obj E.obj
  let a : M.restrict W.ι ≅ SheafOfModules.free I :=
    (restrictFunctorIsoPullback W.ι).app M ≪≫
      (pullbackComp W.ι p).app E.obj ≪≫ ((pullbackCongr hj).app E.obj).symm ≪≫
      ((pullbackComp j hU.fromSpec).app E.obj).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso j.toRingCatSheafHom I
  let c := cohomologyOnOpensRangeIso W.ι M (n + 1) ≪≫
    (cohomologyFunctor W.toScheme (n + 1)).mapIso a
  have hc : Subsingleton (cohomologyOn M (n + 1) W.ι.opensRange) :=
    @Function.Injective.subsingleton _ _ _ c.addCommGroupIsoToAddEquiv.injective
      (free_acyclic I _ hz)
  rw [Scheme.Opens.opensRange_ι] at hc
  exact hc

theorem higher_bundle (h : AcyclicProjection p) (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    IsZero ((p.higherDirectImage (n + 1)).obj ((Scheme.Modules.pullback p).obj E.obj)) := by
  choose D hx hv using h.local_vanishing E
  let B : Set X.Opens := {U | IsAffineOpen U ∧ ∃ x, U ≤ D x}
  have hb : Opens.IsBasis B := by
    refine Opens.isBasis_iff_nbhd.mpr fun {W x} hW ↦ ?_
    obtain ⟨U, hU, hu, hle⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W ⊓ D x from ⟨hW, hx x⟩)
    exact ⟨U, ⟨hU, x, le_trans hle inf_le_right⟩, hu, le_trans hle inf_le_left⟩
  apply p.isZero_higherDirectImage_succ_of_isBasis _ _ hb
  rintro U ⟨hU, x, hle⟩
  exact hv x U hle hU n

variable [X.IsSeparated] [CompactSpace X]
  (k : Type) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [p.IsOver (Spec (.of k))]

/-- Every cohomology group of the bundle agrees linearly with that of its pullback. -/
theorem cohomology_pullback (h : AcyclicProjection p) (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    Nonempty (Cohomology E.obj n ≃ₗ[k] Cohomology ((Scheme.Modules.pullback p).obj E.obj) n) := by
  classical
  choose D hx hv using h.local_vanishing E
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
  let M := (Scheme.Modules.pullback p).obj E.obj
  have hM (b : Finset J) (hb : b.Nonempty) (q : ℕ) :
      Subsingleton (cohomologyOn M (q + 1) (b.inf fun i ↦ p ⁻¹ᵁ U i)) := by
    rw [← p.preimage_finset_inf b U]
    obtain ⟨i, hi⟩ := hb
    have hle : b.inf U ≤ V i.val := Finset.inf_le hi
    exact hv i.val _ (hle.trans (hs i.val)) (hai b ⟨i, hi⟩) q
  let e := h.pushforwardBundleIso E
  have : ((pushforward p).obj M).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  exact ⟨(cohomologyBaseLinearEquivOfIso k e n).trans
    (AcyclicPreimages.linearEquiv p U hai hc M hM k n)⟩

/-- The equality is valid even for truncations below the dimension. -/
theorem euler_pullback (h : AcyclicProjection p) (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    eulerCharBelow k Y ((Scheme.Modules.pullback p).obj E.obj) n =
      eulerCharBelow k X E.obj n := by
  induction n with
  | zero => rw [eulerCharBelow_zero, eulerCharBelow_zero]
  | succ n ih =>
    obtain ⟨e⟩ := h.cohomology_pullback k E n
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih, e.finrank_eq]

end DKInequality.AcyclicProjection