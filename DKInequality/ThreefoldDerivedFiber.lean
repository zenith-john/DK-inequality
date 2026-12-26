module

public import DKInequality.ThreefoldDerivedFiberExt

/-! Self-Ext of the actual fiber on the source of the threefold construction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Polynomial

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

local instance (T : Scheme.{0}) : HasExt.{1} T.Modules := HasExt.standard T.Modules

local notation "π" => TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 2 → ℂ)
local notation "L" => projectiveLine ℂ

/-- Koszul resolution on any flat plane chart cutting out the fiber. -/
theorem localFiberRanks {Y : Scheme.{0}} [CompactSpace Y] [Y.IsSeparated]
    (y : Y ⟶ Spec (.of ℂ)) (i : L ⟶ Y) [IsClosedImmersion i]
    (hi : i ≫ y = π) (g : Y ⟶ Spec (.of ℂ[X][X])) [Flat g]
    (hI : (planeOrigin ℂ).ker.comap g = i.ker) :
    letI := schemeGroundFieldLinear y
    let F := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit (L).ringCatSheaf)
    CoherentDerived.PositiveExtRanks ℂ F F 2 1 0 := by
  let _ := schemeGroundFieldLinear y
  let T := CoherentDerived.closedSequence i
  let S := ThreefoldKoszul.pulledSequence ℂ g
  have hg : (planeOrigin ℂ).ker ≤ (i ≫ g).ker := by
    rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.le_map_iff_comap_le, hI]
  let p := IsClosedImmersion.lift (planeOrigin ℂ) (i ≫ g) hg
  have hp : i ≫ g = p ≫ planeOrigin ℂ := (IsClosedImmersion.lift_fac _ _ _).symm
  have e : S.X₃ ≅ T.X₁ := ThreefoldKoszul.pulled_last ℂ g ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf hI)
  refine CoherentDerived.positiveExtRanks_of_koszul ℂ (ThreefoldKoszul.pulledSequence_shortExact ℂ g)
    (CoherentDerived.closedSequence_shortExact i) (ThreefoldKoszul.pulled_first ℂ g)
    (ThreefoldKoszul.pulled_middle ℂ g) e
    (ThreefoldKoszul.pulled_comp_zero ℂ g i p hp) ?_ ?_
  · have : GeometricallyIntegral π := projectiveLine_geometricallyIntegral ℂ
    have : IsIso (π).appTop :=
      Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral π ⊤
    exact CoherentDerived.finrank_unit_pushforward y i π hi
  · intro n
    apply CoherentDerived.subsingleton_ext_unit_of_cohomology T.X₃ n
    let N : (L).Modules := SheafOfModules.unit (L).ringCatSheaf
    let e := i.cohomologyPushforwardIsoOfCompactSpace N (n + 1) ≪≫
      (cohomologyFunctor L (n + 1)).mapIso (Proj.unitIsoTwistingSheafZero
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)))
    have : Subsingleton ↑((cohomologyFunctor L (n + 1)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 0)) :=
      (Pi.basisFun ℂ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
        (m := 0) (by simp) (Nat.succ_pos n)
    exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

variable (σ : LineSection threefoldSurfaceLine)
  [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
  (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

local notation "s" => threefoldSurfaceToComplex σ
local notation "x" => threefoldExampleSourceToComplex σ
local notation "B" => threefoldExampleSource σ

/-- A neighborhood of the entire fiber is flat over the plane, with
that fiber cut out scheme-theoretically by the two origin equations. -/
theorem exists_fiber_chart :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ B) (i : L ⟶ Y) (g : Y ⟶ Spec (.of ℂ[X][X])),
      IsOpenImmersion j ∧ IsClosedImmersion i ∧ Flat g ∧
      i ≫ j = fiberι σ b ∧ (planeOrigin ℂ).ker.comap g = i.ker := by
  obtain ⟨V, W, g, hg, hb, _, hI⟩ := threefoldPoint_exists_etale_origin b
  let l := W.ι ≫ V.ι
  let q := pullback.fst s π
  let Y := pullback l q
  let j : Y ⟶ B := pullback.snd l q
  let a : Y ⟶ W.toScheme := pullback.fst l q
  have hq : a ≫ l = j ≫ q := pullback.condition
  have hf : Set.range (fiberι σ b) ⊆ Set.range j := by
    change Set.range (fiberι σ b) ⊆ ((pullback.snd l q).opensRange : Set (B))
    rw [Scheme.Hom.opensRange_pullbackSnd]
    rintro _ ⟨z, rfl⟩
    change q (fiberι σ b z) ∈ l.opensRange
    change (fiberι σ b ≫ pullback.fst s π) z ∈ l.opensRange
    rw [fiberι_fst]
    exact hb ⟨(π) z, rfl⟩
  let i := IsOpenImmersion.lift j (fiberι σ b) hf
  have hi : i ≫ j = fiberι σ b := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (i ≫ j) := by rw [hi]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i j
  have hs := projectiveLine.smoothOfRelativeDimension ℂ
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hs
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 _
  have : Flat q := inferInstanceAs (Flat (pullback.fst s π))
  have : Flat a := inferInstanceAs (Flat (pullback.fst l q))
  refine ⟨Y, j, i, a ≫ g, inferInstance, inferInstance, inferInstance, hi, ?_⟩
  have hk : i.ker = (fiberι σ b).ker.comap j :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
      (IsOpenImmersion.isPullback_lift_id (fiberι σ b) j hf)
  rw [Scheme.IdealSheafData.comap_comp, hI, threefoldPointIdeal_eq_ker, hk, fiber_ideal,
    ← Scheme.IdealSheafData.comap_comp b.left.ker a l, hq, Scheme.IdealSheafData.comap_comp]

/-- The complete positive self-Ext calculation of the structure sheaf
of the projective line over b, in the ambient threefold. -/
theorem fiber_self_ranks :
    letI := schemeGroundFieldLinear x
    CoherentDerived.PositiveExtRanks ℂ (fiberModule σ b) (fiberModule σ b) 2 1 0 := by
  let _ := schemeGroundFieldLinear x
  obtain ⟨Y, j, i, g, hj, hi, hg, he, hI⟩ := exists_fiber_chart σ b
  let y := j ≫ x
  let _ := schemeGroundFieldLinear y
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian x
  have : CompactSpace (B) := QuasiCompact.compactSpace_of_compactSpace x
  have : AlgebraicGeometry.IsNoetherian (B) := ⟨⟩
  have : TopologicalSpace.NoetherianSpace Y := j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from j, ← terminal.comp_from x]; infer_instance⟩
  have hiy : i ≫ y = π := by rw [← Category.assoc, he, fiberι_over]
  have h := localFiberRanks y i hiy g hI
  let e (n : ℕ) := (CoherentDerived.ext_closed_self_excision j x (fiberι σ b) i he n).some
  refine ⟨?_, (e 1).finrank_eq.trans h.one, (e 2).finrank_eq.trans h.two,
    (e 3).finrank_eq.trans h.three, ?_⟩
  · intro n hn
    have := h.finite n hn
    exact Module.Finite.equiv (e n).symm
  · intro n hn
    have := h.above n hn
    exact (e n).injective.subsingleton

local instance (Y : Scheme.{0}) : HasDerivedCategory Y.Modules :=
  HasDerivedCategory.standard Y.Modules

/-- The fiber has Euler self-pairing zero. -/
theorem fiber_self_euler :
    letI := schemeGroundFieldLinear x
    homEuler ℂ (fiber σ b) (fiber σ b) = 0 := by
  let _ := schemeGroundFieldLinear x
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian x
  exact (CoherentDerived.homEuler_of_positiveExtRanks ℂ (fiberModule σ b) (fiberModule σ b)
    (fiber_self_ranks σ b)).trans (by norm_num [fiber_end_finrank σ b])

end DKInequality.ThreefoldDerived