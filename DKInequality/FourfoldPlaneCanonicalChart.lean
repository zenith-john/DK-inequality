module

public import DKInequality.FourfoldPlaneJacobian
public import DKInequality.FourfoldJacobianSheaf
public import DKInequality.FourfoldPlaneStandard
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Identifying the canonical image on the two actual Rees charts of a plane model. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Polynomial Scheme.IdealSheafData
open scoped Pointwise

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : Scheme} (I : S.IdealSheafData)

/-- The two Rees charts on an affine neighborhood of the base cover the
inverse image of that neighborhood in the global blowup. -/
theorem exists_plane_rees_chart {T : Type} [CommRing T] (j : Spec (.of T) ⟶ S)
    [IsOpenImmersion j] (J : Ideal T) (hJ : I.comap j = affineIdealSheaf (R := .of T) J)
    {a b : T} (hgen : J = Ideal.span {a, b}) (x : I.blowup)
    (hx : I.blowupToBase x ∈ Set.range j) :
    ∃ (d : T) (i : Spec (.of (J.affineBlowup d (Localization.Away d))) ⟶ I.blowup),
      (d = a ∨ d = b) ∧ IsOpenImmersion i ∧ x ∈ Set.range i ∧
      i ≫ I.blowupToBase = Spec.algebraMap T (J.affineBlowup d (Localization.Away d)) ≫ j := by
  have he : ∃ e : Proj (reesAlgebra.grade J) ≅ (I.comap j).blowup,
      e.hom ≫ (I.comap j).blowupToBase = Proj.toSpecCoeff (reesAlgebra.grade J) := by
    rw [hJ]
    exact exists_affineReesBlowupIso J
  obtain ⟨e, he⟩ := he
  have hx' : x ∈ (I.blowupMap j).opensRange := by
    rw [I.opensRange_blowupMap j]
    exact hx
  obtain ⟨x', rfl⟩ := hx'
  obtain ⟨x'', rfl⟩ := e.hom.surjective x'
  let gen : Fin 2 → T := ![a, b]
  have hg : Ideal.span (Set.range gen) = J := by
    dsimp only [gen]
    rw [Matrix.range_cons_cons_empty, hgen]
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι hg).ge (Set.mem_univ x''))
  let d := gen k
  have hd : d ∈ J := hg ▸ Ideal.subset_span (Set.mem_range_self k)
  obtain ⟨y, hy⟩ := (show x'' ∈ (affineBlowupι (Localization.Away d) hd).opensRange from hk)
  let i := affineBlowupι (Localization.Away d) hd ≫ e.hom ≫ I.blowupMap j
  refine ⟨d, i, ?_, inferInstance, ⟨y, ?_⟩, ?_⟩
  · fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [i, Scheme.Hom.comp_apply, hy]
  · dsimp only [i]
    rw [Category.assoc, Category.assoc, I.blowupMap_blowupToBase,
      ← Category.assoc e.hom, he, toSpecCoeff_reesAlgebra,
      ← Category.assoc, affineBlowupι_toSpecZero]

variable {T : CommRingCat} (j : Spec T ⟶ S) [IsOpenImmersion j] (J : Ideal T)
  [S.Over (Spec (.of ℂ))]

local instance : I.blowup.Over (Spec (.of ℂ)) := ⟨I.blowupToBase ≫ (S ↘ Spec (.of ℂ))⟩
local instance : I.blowupToBase.IsOver (Spec (.of ℂ)) := ⟨rfl⟩

/-- Transport the affine differential calculation through the chart square. -/
theorem canonical_image_rees_chart [Algebra ℂ T]
    (hj : j ≫ (S ↘ Spec (.of ℂ)) = Spec.algebraMap ℂ T)
    (hJ : I.comap j = affineIdealSheaf J)
    {A : Type} [CommRing A] [Algebra T A]
    (i : Spec (.of A) ⟶ I.blowup) [IsOpenImmersion i]
    (hi : i ≫ I.blowupToBase = Spec.algebraMap T A ≫ j)
    (hr : letI : Algebra ℂ A := ((algebraMap T A).comp (algebraMap ℂ T)).toAlgebra
          letI : IsScalarTower ℂ T A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          LinearMap.range (affineTopDifferentialMap (k := ℂ) (R := T) (A := A) 4) =
            J.map (algebraMap T A) • (⊤ : Submodule A (⋀[A]^4 (KaehlerDifferential ℂ A)))) :
    let F := Scheme.Modules.pullback i
    imageSubobject (F.map (canonicalPullbackMap ℂ I.blowupToBase 4)) =
      imageSubobject (F.map (idealAction (I.comap I.blowupToBase) (forms ℂ I.blowup 4))) := by
  let _ : Algebra ℂ A := ((algebraMap T A).comp (algebraMap ℂ T)).toAlgebra
  have : IsScalarTower ℂ T A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : j.IsOver (Spec (.of ℂ)) := ⟨hj⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨by
    change i ≫ I.blowupToBase ≫ (S ↘ Spec (.of ℂ)) = Spec.algebraMap ℂ A
    rw [← Category.assoc, hi, Category.assoc, hj]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl⟩
  refine canonical_image_on_chart ℂ I.blowupToBase (I.comap I.blowupToBase) 4
    T (.of A) i j hi (J.map (algebraMap T A)) ?_ hr
  rw [← comap_comp, hi, comap_comp, hJ, affineIdealSheaf, Spec.algebraMap,
    comap_ofIdealTop_map_ΓSpecIso_inv]
  rfl

/-- Through each point above the center there is an actual open immersion
on which the canonical pullback has the exceptional ideal as its image. -/
theorem PlaneModelAt.exists_canonical_chart
    [SmoothOfRelativeDimension 4 (S ↘ Spec (.of ℂ))] (x : I.blowup)
    (h : PlaneModelAt (S ↘ Spec (.of ℂ)) I (I.blowupToBase x)) :
    ∃ (U : Scheme) (i : U ⟶ I.blowup), IsOpenImmersion i ∧ x ∈ Set.range i ∧
      imageSubobject ((Scheme.Modules.pullback i).map (canonicalPullbackMap ℂ I.blowupToBase 4)) =
        imageSubobject ((Scheme.Modules.pullback i).map
          (idealAction (I.comap I.blowupToBase) (forms ℂ I.blowup 4))) := by
  obtain ⟨T, alg, j, hj, hx, hstd, hs, hJ⟩ := h.exists_standard_chart
  let _ : Algebra ℂ T := ((algebraMap ℂ[X][X] T).comp (algebraMap ℂ ℂ[X][X])).toAlgebra
  have : IsScalarTower ℂ ℂ[X][X] T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hj' : j ≫ (S ↘ Spec (.of ℂ)) = Spec.algebraMap ℂ T := by
    rw [hs]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  let J := (elementaryCenter (X : ℂ[X])).map (algebraMap ℂ[X][X] T)
  let a := algebraMap ℂ[X][X] T X
  let b := algebraMap ℂ[X][X] T (C (X : ℂ[X]))
  have hgen : J = Ideal.span {a, b} := by
    dsimp only [J, a, b]
    rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have hJ' : I.comap j = affineIdealSheaf J := by
    rw [hJ, planeOrigin_ker, Spec.algebraMap, comap_ofIdealTop_map_ΓSpecIso_inv]
    rfl
  obtain ⟨d, i, hd, hi, hxi, he⟩ := exists_plane_rees_chart I (T := T) j J hJ' hgen x hx
  have hr := PlaneCoordinates.smoothPlaneBlowup_affineTopDifferentialMap_range
    (PlaneCoordinates.exists_smoothPlaneBlowup_differentialFrames (n := 2) (A := T) ℂ)
  refine ⟨_, i, hi, hxi, canonical_image_rees_chart I j J hj' hJ' i he ?_⟩
  rcases hd with rfl | rfl
  · exact hr.1
  · exact hr.2

end DKInequality.ProjectiveFourfold
