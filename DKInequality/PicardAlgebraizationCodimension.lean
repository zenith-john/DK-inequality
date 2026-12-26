module

public import DKInequality.PicardAlgebraizationGeneration
public import DKInequality.PicardAlgebraizationRestriction
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Bounding the codimension of the liftable sections by first cohomology. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D X : Scheme.{0}} [D.Over (Spec (.of ℂ))] [X.Over (Spec (.of ℂ))]
    (j : D ⟶ X) [IsClosedImmersion j] [j.IsOver (Spec (.of ℂ))]

omit [IsClosedImmersion j] in
/-- Global sections of a pushforward have their original base-field action. -/
private def pushedSectionsEquiv (N : D.Modules) :
    Γ((pushforward j).obj N, ⊤) ≃ₗ[ℂ] Γ(N, ⊤) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    have hr : j.appTop (baseRingToGlobalSections ℂ X r) = baseRingToGlobalSections ℂ D r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
    change (r • x : Γ((pushforward j).obj N, ⊤)) = r • (show Γ(N, ⊤) from x)
    rw [base_smul_globalSections, base_smul_globalSections, pushforward_obj_smul]
    exact congrArg (fun a : Γ(D, ⊤) ↦ a • (show Γ(N, ⊤) from x)) hr

omit [D.Over (Spec (.of ℂ))] [IsClosedImmersion j] [j.IsOver (Spec (.of ℂ))] in
private def sectionIso {M N : X.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[ℂ] Γ(N, ⊤) :=
  LinearEquiv.ofBijective
    (show Γ(M, ⊤) →ₗ[ℂ] Γ(N, ⊤) from
      { toFun := e.hom.app ⊤
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          rw [base_smul_globalSections, Scheme.Modules.Hom.app_smul, RingHom.id_apply,
            base_smul_globalSections] })
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))

/-- The quotient of the twisted ideal sequence computes actual restriction
of sections, compatibly with the linear structures on both spaces. -/
private theorem restriction_equiv (E : FiniteLocallyFreeSheaf X) :
    let S := (CoherentDerived.closedSequence j).map (tensorLeft E.obj)
    ∃ e : Γ(S.X₃, ⊤) ≃ₗ[ℂ] Γ((Scheme.Modules.pullback j).obj E.obj, ⊤),
      ∀ y : Γ(E.obj, ⊤),
        e (S.g.app ⊤ ((ρ_ E.obj).inv.app ⊤ y)) = pullbackGlobal j y := by
  let S := (CoherentDerived.closedSequence j).map (tensorLeft E.obj)
  let N := (Scheme.Modules.pullback j).obj E.obj
  obtain ⟨e,he⟩ := unit_factorization j E
  refine ⟨(sectionIso e).trans (pushedSectionsEquiv j N), fun y ↦ ?_⟩
  have hy : pullbackGlobal j y =
      (show Γ(N, ⊤) from ((pullbackPushforwardAdjunction j).unit.app E.obj).app ⊤ y) := by
    rw [pullbackGlobal_eq_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_apply,
      Scheme.Hom.pullbackSections_apply]
    change N.presheaf.map (𝟙 _) (((pullbackPushforwardAdjunction j).unit.app E.obj).app ⊤ y) = _
    rw [N.presheaf.map_id]
    rfl
  rw [hy, ← he]
  rfl

/-- The connecting map on the actual space of sections over D detects
exactly the obstruction to lifting them through j. -/
theorem exists_section_obstruction (E : FiniteLocallyFreeSheaf X) :
    ∃ δ : Γ((Scheme.Modules.pullback j).obj E.obj, ⊤) →ₗ[ℂ]
        Cohomology (E.obj ⊗ j.ker.sheaf) 1,
      ∀ w, δ w = 0 ↔ ∃ y : Γ(E.obj, ⊤), pullbackGlobal j y = w := by
  let S := (CoherentDerived.closedSequence j).map (tensorLeft E.obj)
  have hs : S.ShortExact := shortExact_map_tensorLeft E.obj
    (CoherentDerived.closedSequence_shortExact j)
  obtain ⟨e,he⟩ := restriction_equiv j E
  let u := cohomologyZeroBaseLinearEquiv ℂ X S.X₂
  let v := (cohomologyZeroBaseLinearEquiv ℂ X S.X₃).trans e
  let f := cohomologyMapBaseLinear ℂ X S.g 0
  let d := cohomologyδBaseLinear ℂ X hs 0 1 rfl
  have h (z : Cohomology S.X₂ 0) : v (f z) = e (S.g.app ⊤ (u z)) := by
    exact congrArg e (cohomologyZeroBaseLinearEquiv_naturality ℂ X S.g z)
  refine ⟨d.comp v.symm.toLinearMap, fun w ↦ ?_⟩
  change d (v.symm w) = 0 ↔ _
  rw [exact_cohomologyMapBaseLinear_cohomologyδBaseLinear ℂ X hs 0]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y,hy⟩ := (ConcreteCategory.bijective_of_isIso ((ρ_ E.obj).inv.app ⊤)).surjective (u z)
    refine ⟨y, ?_⟩
    rw [← he, hy, ← h, hz, LinearEquiv.apply_symm_apply]
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := u.surjective ((ρ_ E.obj).inv.app ⊤ y)
    refine ⟨z, v.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply, h, hz, he]

/-- The liftable sections form a subspace whose quotient identifies with
a subspace of the obstruction group, even for infinite-dimensional sections. -/
theorem liftable_quotient (Q : InvertibleSheaf X) :
    ∃ (W : Submodule ℂ Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤))
      (V : Submodule ℂ (Cohomology (Q.obj ⊗ j.ker.sheaf) 1)),
      Nonempty ((Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤) ⧸ W) ≃ₗ[ℂ] V) ∧
      ∀ w, w ∈ W ↔ ∃ y : Γ(Q.obj, ⊤), pullbackGlobal j y = w := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj Q
  obtain ⟨δ,hδ⟩ := exists_section_obstruction j E
  exact ⟨LinearMap.ker δ, LinearMap.range δ, ⟨δ.quotKerEquivRange⟩, hδ⟩

/-- No finiteness assumption on the space of sections is needed. Its quotient
by the liftable sections embeds in the first cohomology of the ideal twist. -/
theorem LiftableCodimension.of_hone (Q : InvertibleSheaf X)
    [Module.Finite ℂ (Cohomology (Q.obj ⊗ j.ker.sheaf) 1)]
    (C : ℕ) (h : Module.finrank ℂ (Cohomology (Q.obj ⊗ j.ker.sheaf) 1) ≤ C) :
    LiftableCodimension j Q C := by
  obtain ⟨W,V,⟨e⟩,hW⟩ := liftable_quotient j Q
  exact ⟨W, e.finrank_eq.trans_le (V.finrank_le.trans h), fun w ↦ (hW w.val).mp w.property⟩

end DKInequality.PicardAlgebraization
