module

public import DKInequality.ThreefoldDerivedSection
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover

/-! Affine covers of projective schemes over infinite fields and vanishing on the section. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TopologicalSpace

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

variable {X : Scheme.{0}} (k : Type) [Field k] [Infinite k]

/-- In a projective scheme over an infinite field, every finite family
of points lies in an affine open, obtained as a hyperplane complement. -/
theorem projective_affine_neighborhood [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {ι : Type} [Finite ι] (x : ι → X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  obtain ⟨M, _, _, _, f, hf, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule k M
  let l := SymmetricAlgebra.ι k M
  let V (i : ι) : Submodule k M :=
    ((f (x i)).asHomogeneousIdeal.toIdeal.restrictScalars k).comap l
  have hv (i : ι) : V i ≠ ⊤ := by
    intro he
    have hu : ⨆ m : M, Proj.basicOpen A (l m) = ⊤ :=
      TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k M id (by simp)
    obtain ⟨m, hm⟩ := Opens.mem_iSup.mp (hu.ge (Set.mem_univ (f (x i))))
    exact (Proj.mem_basicOpen A (l m) _).mp hm (show m ∈ V i from he.ge Submodule.mem_top)
  obtain ⟨m, hm⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hv
  have ha : IsAffineOpen (Proj.basicOpen A (l m)) :=
    Proj.isAffineOpen_basicOpen A _ (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k M m)
      one_pos
  exact ⟨f ⁻¹ᵁ Proj.basicOpen A (l m), ha.preimage f, fun i ↦ hm i⟩

section
variable [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
include k

/-- One affine open can meet all irreducible components of the remaining
space. Its preimage there is dense. -/
theorem projective_affine_dense {Z : Type} [TopologicalSpace Z] [NoetherianSpace Z]
    (a : Z → X) (ha : Continuous a) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Dense (a ⁻¹' (U : Set X)) := by
  classical
  have : Finite (irreducibleComponents Z) :=
    (NoetherianSpace.finite_irreducibleComponents (α := Z)).to_subtype
  choose z hz using fun C : irreducibleComponents Z ↦ C.property.1.nonempty
  obtain ⟨U, hU, hu⟩ := projective_affine_neighborhood k (fun C ↦ a (z C))
  refine ⟨U, hU, dense_iff_inter_open.mpr ?_⟩
  rintro V hV ⟨w,hw⟩
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  obtain ⟨y, _, hy⟩ := C.property.1.isPreirreducible V _ hV (U.isOpen.preimage ha)
    ⟨w, mem_irreducibleComponent, hw⟩ ⟨z C, hz C, hu C⟩
  exact ⟨y, hy⟩

/-- Picking successive affine opens dense in the remainder gives a cover
by at most d opens when the dimension is strictly less than d. -/
theorem projective_affine_cover_aux (d : ℕ) {Z : Type} [TopologicalSpace Z]
    [NoetherianSpace Z] (a : Z → X) (ha : Continuous a) (hd : topologicalKrullDim Z < d) :
    ∃ T : Finset X.Opens, T.card ≤ d ∧ (∀ U ∈ T, IsAffineOpen U) ∧
      ∀ z : Z, a z ∈ T.sup id := by
  classical
  induction d generalizing Z with
  | zero =>
    refine ⟨∅, by simp, by simp, fun z ↦ ?_⟩
    have hn : 0 ≤ topologicalKrullDim Z := Order.krullDim_nonneg_iff.mpr
      ⟨⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact False.elim (not_lt_of_ge hn (by simpa using hd))
  | succ d ih =>
    cases isEmpty_or_nonempty Z with
    | inl he => exact ⟨∅, by simp, by simp, fun z ↦ isEmptyElim z⟩
    | inr hn =>
      obtain ⟨U, hU, hD⟩ := projective_affine_dense k a ha
      let V := a ⁻¹' (U : Set X)
      have hv : IsOpen V := U.isOpen.preimage ha
      have hlt : topologicalKrullDim ↥(Vᶜ) < topologicalKrullDim Z :=
        hv.topologicalKrullDim_compl_lt hD (ne_top_of_lt hd)
      have hd' : topologicalKrullDim ↥(Vᶜ) < d := by
        rw [Nat.cast_succ] at hd
        exact hlt.trans_le (ENat.WithBot.lt_add_one_iff.mp hd)
      obtain ⟨T, hT, hA, hc⟩ := ih (fun z : ↥(Vᶜ) ↦ a z.val)
        (ha.comp continuous_subtypeVal) hd'
      refine ⟨insert U T, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hT _), ?_, ?_⟩
      · intro W hW
        rcases Finset.mem_insert.mp hW with rfl | hW
        · exact hU
        · exact hA W hW
      · intro z
        rw [Finset.sup_insert]
        by_cases h : a z ∈ U
        · exact Or.inl h
        · exact Or.inr (hc ⟨z,h⟩)

/-- Cohomology of a quasicoherent sheaf vanishes above the dimension of
a nonempty projective scheme over an infinite field. -/
theorem projective_cohomology_vanish [NoetherianSpace X] [Nonempty X] [X.IsSeparated]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (hn : topologicalKrullDim X < n) :
    Subsingleton (Cohomology M n) := by
  obtain ⟨T, hT, hA, hc⟩ := projective_affine_cover_aux k n (id : X → X) continuous_id hn
  have ht : T.sup id = ⊤ := top_unique (fun z _ ↦ hc z)
  have hne : T.Nonempty := by
    obtain ⟨z⟩ := ‹Nonempty X›
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty] at hc
    exact hc z
  exact Scheme.Modules.subsingleton_cohomology_of_isAffineOpen_of_card_le M hne id hA ht n hT

end

namespace ThreefoldDerived

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules

variable (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
local notation "s" => threefoldSurfaceToComplex σ
local notation "S" => threefoldSurface σ
local notation "B" => threefoldExampleSource σ
local notation "x" => threefoldExampleSourceToComplex σ

/-- The section is a smooth projective surface, so its structure sheaf
has no cohomology above degree two. -/
theorem surface_cohomology_above (M : (S).Modules) [M.IsQuasicoherent]
    (n : ℕ) (hn : 2 < n) : Subsingleton (Cohomology M n) := by
  let _ : (S).Over (Spec (.of ℂ)) := ⟨s⟩
  have : (S).IsProjectiveOver ℂ := threefoldSurface_projective σ
  have : IsLocallyNoetherian (S) := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace (S) := QuasiCompact.compactSpace_of_compactSpace s
  have : AlgebraicGeometry.IsNoetherian (S) := ⟨⟩
  have : (S).IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  apply projective_cohomology_vanish ℂ M n
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension s (n := 2)]
  exact_mod_cast hn

/-- Vanishing in the source ambient category for the structure sheaf
against the section. -/
theorem section_ext_above (n : ℕ) (hn : 2 < n) :
    Subsingleton (Ext.{1} (show (B).Modules from SheafOfModules.unit (B).ringCatSheaf)
      (sectionModule σ) n) := by
  have : CompactSpace (B) := QuasiCompact.compactSpace_of_compactSpace x
  have : (B).IsSeparated := ⟨by rw [← terminal.comp_from x]; infer_instance⟩
  cases n with
  | zero => omega
  | succ n =>
    apply CoherentDerived.subsingleton_ext_unit_of_cohomology
    let O : (S).Modules := SheafOfModules.unit (S).ringCatSheaf
    have := surface_cohomology_above σ O (n + 1) hn
    let e := (sectionι σ).cohomologyPushforwardIsoOfCompactSpace O (n + 1)
    exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

end ThreefoldDerived
end DKInequality