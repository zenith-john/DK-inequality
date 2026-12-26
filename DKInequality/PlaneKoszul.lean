module

public import DKInequality.ThreefoldDerivedResolution
public import DKInequality.ThreefoldDerivedExcision
public import DKInequality.Plane
public import DKInequality.ManuscriptStatements

/-! The two-step Koszul argument for exceptional structure sheaves. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X Y Z : Scheme.{0}}

section
variable [HasDerivedCategory X.Modules] [HasExt.{1} X.Modules]
  (k : Type) [Field k] [Linear k X.Modules]

theorem exceptional_single (M : X.Modules) [M.IsFinitePresentation]
    (hd : Module.finrank k (M ⟶ M) = 1)
    (hv : ∀ n : ℕ, Subsingleton (Ext.{1} M M (n + 1))) :
    IsExceptional k (single M) := by
  refine ⟨(singleHomLinearEquiv k M M).finrank_eq.trans hd, fun i hi ↦ ?_⟩
  rcases lt_or_gt_of_ne hi with h | h
  · exact single_negative M M i h
  lift i to ℕ using h.le
  cases i with
  | zero => simp at hi
  | succ n =>
    have := hv n
    exact (singleExtLinearEquiv k M M (n+1)).symm.injective.subsingleton

end

variable (i : Z ⟶ X) [IsClosedImmersion i]

/-- A two-step locally free resolution of the ideal with the terms of
the Koszul complex. No cohomological comparison is part of this datum. -/
structure KoszulPair (i : Z ⟶ X) where
  first : FiniteLocallyFreeSheaf X
  second : FiniteLocallyFreeSheaf X
  seq : ShortComplex X.Modules
  exact_seq : seq.ShortExact
  left : seq.X₁ ≅ (FiniteLocallyFreeSheaf.dual second).obj
  middle : seq.X₂ ≅ (FiniteLocallyFreeSheaf.dual first).obj ⊞
    (FiniteLocallyFreeSheaf.dual first).obj
  right : seq.X₃ ≅ i.ker.sheaf

variable [CompactSpace X] [X.IsSeparated] [HasExt.{1} X.Modules]
  (k : Type) [Field k] [Linear k X.Modules]

include k in
theorem ext_dual_closed_vanish (E : FiniteLocallyFreeSheaf X)
    (hv : ∀ n, Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj E.obj) n))
    (n : ℕ) :
    Subsingleton (Ext.{1} (FiniteLocallyFreeSheaf.dual E).obj (closedSequence i).X₃ n) := by
  refine ext_dual_zero k E _ (fun m ↦ ?_) n
  let e := (cohomologyFunctor X m).mapIso (tensorClosedIso i E) ≪≫
    i.cohomologyPushforwardIsoOfCompactSpace ((Scheme.Modules.pullback i).obj E.obj) m
  have := hv m
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

include k in
theorem KoszulPair.self_vanish (P : KoszulPair i)
    (h₀ : ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1)))
    (h₁ : ∀ n, Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj P.first.obj) n))
    (h₂ : ∀ n, Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj P.second.obj) n))
    (n : ℕ) : Subsingleton (Ext.{1} (closedSequence i).X₃ (closedSequence i).X₃ (n+1)) := by
  let M := (closedSequence i).X₃
  have hm (m : ℕ) : Subsingleton (Ext.{1} P.seq.X₂ M m) := by
    have := ext_dual_closed_vanish i k P.first h₁ m
    have : Subsingleton (Ext.{1} ((FiniteLocallyFreeSheaf.dual P.first).obj ⊞
        (FiniteLocallyFreeSheaf.dual P.first).obj) M m) :=
      ⟨fun _ _ ↦ Ext.biprod_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    exact (extFirstIso k P.middle M m).symm.injective.subsingleton
  have hi : Subsingleton (Ext.{1} P.seq.X₃ M n) := by
    cases n with
    | zero =>
      have := P.exact_seq.epi_g
      have := hm 0
      exact (Ext.precomp_mk₀_injective_of_epi M P.seq.g).subsingleton
    | succ n =>
      have := ext_dual_closed_vanish i k P.second h₂ n
      have : Subsingleton (Ext.{1} P.seq.X₁ M n) :=
        (extFirstIso k P.left M n).symm.injective.subsingleton
      exact (extConnectingEquiv k P.exact_seq M hm n).symm.injective.subsingleton
  have : Subsingleton (Ext.{1} (closedSequence i).X₁ M n) :=
    (extFirstIso k P.right M n).injective.subsingleton
  have : Subsingleton (Ext.{1} (closedSequence i).X₂ M (n+1)) := by
    apply subsingleton_ext_unit_of_cohomology
    have := h₀ n
    exact (i.cohomologyPushforwardIsoOfCompactSpace (SheafOfModules.unit Z.ringCatSheaf)
      (n+1)).addCommGroupIsoToAddEquiv.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ (closedSequence_shortExact i) M t
    (Subsingleton.elim _ _) (Nat.add_comm 1 n)
  rw [Subsingleton.elim v 0, Ext.comp_zero]

end DKInequality.CoherentDerived
