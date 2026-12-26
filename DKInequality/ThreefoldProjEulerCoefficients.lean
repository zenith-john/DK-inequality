module

public import DKInequality.ThreefoldProjEulerCharts
public import DKInequality.ThreefoldProjEulerCech
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import Mathlib.Algebra.Category.Grp.Zero

/-! Cohomology via the projection formula when a coefficient sheaf is acyclic
on inverse images of sufficiently small affine opens. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {X Y : Scheme.{0}} {p : Y ⟶ X}

@[expose] def AcyclicCoefficients (p : Y ⟶ X) (M : Y.Modules) : Prop :=
  ∀ x : X, ∃ D : X.Opens, x ∈ D ∧ ∀ U : X.Opens, U ≤ D → IsAffineOpen U → ∀ n : ℕ,
    Subsingleton (cohomologyOn M (n + 1) (p ⁻¹ᵁ U))

namespace AcyclicCoefficients

private theorem free_acyclic (I : Type) [Finite I] (T : Y.Modules) (n : ℕ)
    (h : Subsingleton (Cohomology T n)) :
    Subsingleton (Cohomology (SheafOfModules.free (R := Y.ringCatSheaf) I ⊗ T) n) := by
  let _ : Fintype I := Fintype.ofFinite I
  let c := FiniteLocallyFreeSheaf.freeBicone Y I
  have : (tensorRight T).Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorRight T)
    exact Functor.additive_of_preservesBinaryBiproducts _
  let H := tensorRight T ⋙ cohomologyFunctor Y n
  have hz : IsZero (H.obj (𝟙_ Y.Modules)) := by
    let e := (cohomologyFunctor Y n).mapIso (λ_ T)
    exact @AddCommGrpCat.isZero_of_subsingleton _
      (@Function.Injective.subsingleton _ _ _ e.addCommGroupIsoToAddEquiv.injective h)
  have ht : ∑ i : I, c.π i ≫ c.ι i = 𝟙 c.pt :=
    IsBilimit.total (FiniteLocallyFreeSheaf.isBilimitFreeBicone Y I)
  have h' : IsZero (H.obj c.pt) := by
    rw [IsZero.iff_id_eq_zero, ← H.map_id, ← ht, H.map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [H.map_comp, hz.eq_of_tgt (H.map (c.π i)) 0, zero_comp]
  exact AddCommGrpCat.subsingleton_of_isZero h'

variable {M : Y.Modules}

/-- A vector bundle pulled back from the base preserves local acyclicity. -/
theorem tensor (h : AcyclicCoefficients p M) (E : FiniteLocallyFreeSheaf X) :
    AcyclicCoefficients p ((Scheme.Modules.pullback p).obj E.obj ⊗ M) := by
  intro x
  obtain ⟨V, hx, I, hI, _, he⟩ := AcyclicProjection.frame E x
  obtain ⟨V', hx', hV'⟩ := h x
  refine ⟨V ⊓ V', ⟨hx, hx'⟩, ?_⟩
  intro U hu hU n
  let W := p ⁻¹ᵁ U
  obtain ⟨e⟩ := he U (hu.trans inf_le_left) hU
  have h₀ := hV' U (hu.trans inf_le_right) hU n
  let d := cohomologyOnOpensRangeIso W.ι M (n + 1) ≪≫
    (cohomologyFunctor W.toScheme (n + 1)).mapIso ((restrictFunctorIsoPullback W.ι).app M)
  have h₀' : Subsingleton (cohomologyOn M (n + 1) W.ι.opensRange) := by
    rw [Scheme.Opens.opensRange_ι]
    exact h₀
  have hz : Subsingleton (Cohomology ((Scheme.Modules.pullback W.ι).obj M) (n + 1)) :=
    d.symm.addCommGroupIsoToAddEquiv.injective.subsingleton
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hr : Set.range (W.ι ≫ p) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    exact t.property
  let j := IsOpenImmersion.lift hU.fromSpec (W.ι ≫ p) hr
  have hj : j ≫ hU.fromSpec = W.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
  let N := (Scheme.Modules.pullback p).obj E.obj
  have : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
  have : N.IsQuasicoherent := by unfold N; infer_instance
  let a : (Scheme.Modules.pullback W.ι).obj N ≅ SheafOfModules.free I :=
      (pullbackComp W.ι p).app E.obj ≪≫ ((pullbackCongr hj).app E.obj).symm ≪≫
      ((pullbackComp j hU.fromSpec).app E.obj).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso j.toRingCatSheafHom I
  let b : (N ⊗ M).restrict W.ι ≅ SheafOfModules.free I ⊗ (Scheme.Modules.pullback W.ι).obj M :=
    (restrictFunctorIsoPullback W.ι).app _ ≪≫ (pullbackTensorLeftIso W.ι N).app M ≪≫
      (tensorRight _).mapIso a
  let c := cohomologyOnOpensRangeIso W.ι (N ⊗ M) (n + 1) ≪≫
    (cohomologyFunctor W.toScheme (n + 1)).mapIso b
  have hc : Subsingleton (cohomologyOn (N ⊗ M) (n + 1) W.ι.opensRange) :=
    @Function.Injective.subsingleton _ _ _ c.addCommGroupIsoToAddEquiv.injective
      (free_acyclic I _ _ hz)
  rw [Scheme.Opens.opensRange_ι] at hc
  exact hc

theorem higher (h : AcyclicCoefficients p M) (n : ℕ) :
    IsZero ((p.higherDirectImage (n + 1)).obj M) := by
  choose D hx hv using h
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

theorem cohomology (h : AcyclicCoefficients p M) (N : X.Modules) [N.IsQuasicoherent]
    (e : N ≅ (pushforward p).obj M) (n : ℕ) :
    Nonempty (Cohomology N n ≃ₗ[k] Cohomology M n) := by
  classical
  choose D hx hv using h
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
    exact hv i.val _ (hle.trans (hs i.val)) (hai b ⟨i, hi⟩) q
  have : ((pushforward p).obj M).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  exact ⟨(cohomologyBaseLinearEquivOfIso k e n).trans
    (AcyclicPreimages.linearEquiv p U hai hc M hM k n)⟩

/-- The projection formula with coefficients, in each cohomological degree. -/
theorem cohomology_tensor (h : AcyclicCoefficients p M) (E : FiniteLocallyFreeSheaf X)
    (N : X.Modules) [N.IsQuasicoherent] (e : N ≅ E.obj ⊗ (pushforward p).obj M) (n : ℕ) :
    Nonempty (Cohomology N n ≃ₗ[k]
      Cohomology ((Scheme.Modules.pullback p).obj E.obj ⊗ M) n) := by
  let a := (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso p E).app M
  let b := (tensorRight M).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p E))
  exact (h.tensor E).cohomology k N (e ≪≫ a ≪≫ (pushforward p).mapIso b) n

theorem euler_tensor (h : AcyclicCoefficients p M) (E : FiniteLocallyFreeSheaf X)
    (N : X.Modules) [N.IsQuasicoherent] (e : N ≅ E.obj ⊗ (pushforward p).obj M) (n : ℕ) :
    eulerCharBelow k Y ((Scheme.Modules.pullback p).obj E.obj ⊗ M) n =
      eulerCharBelow k X N n := by
  induction n with
  | zero => rw [eulerCharBelow_zero, eulerCharBelow_zero]
  | succ n ih =>
    obtain ⟨d⟩ := h.cohomology_tensor k E N e n
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih, d.finrank_eq]

include k in
theorem tensor_vanish (h : AcyclicCoefficients p M) (E : FiniteLocallyFreeSheaf X)
    [((pushforward p).obj M).IsQuasicoherent] (hz : IsZero ((pushforward p).obj M)) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback p).obj E.obj ⊗ M) n) := by
  have : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
  let N := E.obj ⊗ (pushforward p).obj M
  have : N.IsQuasicoherent := by unfold N; infer_instance
  obtain ⟨e⟩ := h.cohomology_tensor k E N (Iso.refl _) n
  have hn : IsZero N := (tensorLeft E.obj).map_isZero hz
  have : Subsingleton (Cohomology N n) :=
    AddCommGrpCat.subsingleton_of_isZero ((cohomologyFunctor X n).map_isZero hn)
  exact e.symm.injective.subsingleton

end AcyclicCoefficients
end DKInequality