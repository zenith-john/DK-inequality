module

public import DKInequality.TwistTraceCategory
public import DKInequality.ManuscriptStatements
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism

/-! A nonzero vector bundle on a connected complex variety detects
splittings. We compute the categorical trace on local bases. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.TwistTrace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Scheme.{0}} [PreconnectedSpace X]

/-- On a connected scheme a nonzero vector bundle has positive rank at every point. -/
theorem rank_ne_zero (M : FiniteLocallyFreeSheaf X) (hm : ¬ IsZero M.obj) (x : X) :
    M.rank x ≠ 0 := by
  intro h
  apply hm
  suffices IsIso (0 : M.obj ⟶ M.obj) from
    ((isIsoZero_iff_source_target_isZero M.obj M.obj).mp this).1
  choose U hU σ hσ hfin using M.exists_generatingSections
  have hc : (Opens.grothendieckTopology X).CoversTop U :=
    (Opens.coversTop_iff _ U).mpr
      (top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hU y⟩)
  refine SheafOfModules.isIso_of_coversTop hc fun y ↦ ?_
  have hz : Nat.card (σ y).I = 0 := by
    rw [← M.rank_apply_eq_natCard (hU y) (σ y), M.rank.apply_eq_of_preconnectedSpace y x, h]
  have : IsEmpty (σ y).I := (Nat.card_eq_zero.mp hz).resolve_right (not_infinite_iff_finite.mpr (hfin y))
  have hzero : IsZero (M.obj.over (U y)) :=
    (TauCeti.SheafOfModules.isZero_free (σ y).I).of_iso (asIso (σ y).π).symm
  exact IsZero.isIso hzero hzero _

private theorem nsmul_id_isIso {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    (X : C) (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 X) := by
  apply Linear.isIso_of_smul_eq_id (c := (n : ℂ)⁻¹)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- Locally, the trace is multiplication by the rank. In characteristic
zero this is an isomorphism for a nonzero bundle. -/
theorem dimension_isIso [Linear ℂ X.Modules] (M : FiniteLocallyFreeSheaf X)
    (hm : ¬ IsZero M.obj) :
    let := M.exactPairingObjDual
    IsIso (dimension M.obj M.dual.obj) := by
  let := M.exactPairingObjDual
  choose U hU σ hσ hfin using M.exists_generatingSections
  have hc : (Opens.grothendieckTopology X).CoversTop U :=
    (Opens.coversTop_iff _ U).mpr
      (top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hU y⟩)
  refine SheafOfModules.isIso_of_coversTop hc fun y ↦ ?_
  have hn : Nat.card (σ y).I ≠ 0 := by
    rw [← M.rank_apply_eq_natCard (hU y) (σ y)]
    exact rank_ne_zero M hm y
  have : IsIso (Nat.card (σ y).I • 𝟙 (𝟙_ X.Modules)) :=
    nsmul_id_isIso _ _ hn
  have e := dimension_over X.sheaf (U y) M.obj M.dual.obj (asIso (σ y).π).symm
  exact e.symm ▸ (inferInstance : IsIso ((Nat.card (σ y).I • 𝟙 (𝟙_ X.Modules)).over (U y)))

variable {n : ℕ} (E : SmoothProjectiveComplex n) {A V : E.scheme.Modules}

/-- Tensoring by a nonzero vector bundle on an integral complex variety
reflects split monomorphisms. -/
theorem splitMono_of_tensor_bundle (a : A ⟶ V) (M : FiniteLocallyFreeSheaf E.scheme)
    (hm : ¬ IsZero M.obj) (ha : IsSplitMono (a ▷ M.obj)) : IsSplitMono a := by
  let _ := schemeGroundFieldLinear E.toBase
  let := M.exactPairingObjDual
  exact splitMono_of_invertible_dimension a M.obj M.dual.obj (dimension_isIso M hm) ha

/-- The same trace computation reflects split epimorphisms. -/
theorem splitEpi_of_tensor_bundle (b : V ⟶ A) (M : FiniteLocallyFreeSheaf E.scheme)
    (hm : ¬ IsZero M.obj) (hb : IsSplitEpi (b ▷ M.obj)) : IsSplitEpi b := by
  let _ := schemeGroundFieldLinear E.toBase
  let := M.exactPairingObjDual
  exact splitEpi_of_invertible_dimension b M.obj M.dual.obj (dimension_isIso M hm) hb

end DKInequality.TwistTrace
