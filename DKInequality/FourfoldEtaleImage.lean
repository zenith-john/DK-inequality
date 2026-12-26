module

public import DKInequality.FourfoldEtaleJacobian
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! From an étale chart of the flag diagram to the canonical image. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData CategoryTheory.Limits

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type) [Field k] {X Y : Scheme}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (p : X ⟶ Y) [p.IsOver (Spec (.of k))] (K : X.IdealSheafData)

theorem FlagSide.chart (side : FlagSide) {R S : CommRingCat}
    (i : Spec S ⟶ X) [IsOpenImmersion i] (j : Spec R ⟶ Y) [IsOpenImmersion j]
    (g : Spec S ⟶ Spec R)
    (v : Spec R ⟶ Spec (.of (RowModel k))) (u : Spec S ⟶ Spec (.of (SimultaneousChartRing k)))
    (hv : Etale v) (hu : Etale u)
    (hj : j ≫ Y ↘ Spec (.of k) = v ≫ Spec.map (CommRingCat.ofHom (C : k →+* RowModel k)))
    (hij : i ≫ p = g ≫ j)
    (hw : g ≫ v = u ≫ Spec.map (CommRingCat.ofHom (side.map k)))
    (hK : K.comap i = (flagExceptionalSheaf k).comap u) :
    let F := Scheme.Modules.pullback i
    imageSubobject (F.map (canonicalPullbackMap k p 4)) =
      imageSubobject (F.map (idealAction (K ^ side.order) (forms k X 4))) := by
  let ρ := Spec.preimage v
  let τ := Spec.preimage u
  let φ := Spec.preimage g
  have hρ : Spec.map ρ = v := Spec.map_preimage _
  have hτ : Spec.map τ = u := Spec.map_preimage _
  have hφ : Spec.map φ = g := Spec.map_preimage _
  have hr : ρ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hρ.symm ▸ hv)
  have ht : τ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hτ.symm ▸ hu)
  have hcomp : φ.hom.comp ρ.hom = τ.hom.comp (side.map k) := by
    have h : ρ ≫ φ = CommRingCat.ofHom (side.map k) ≫ τ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, hρ, hτ, hφ, hw]
    exact congrArg CommRingCat.Hom.hom h
  let _ : Algebra k R := (ρ.hom.comp C).toAlgebra
  let _ : Algebra R S := φ.hom.toAlgebra
  let _ : Algebra k S := (φ.hom.comp (ρ.hom.comp C)).toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hk (t : k) : τ.hom (algebraMap k (SimultaneousChartRing k) t) = algebraMap k S t := by
    rw [← side.map_scalar t]
    exact (DFunLike.congr_fun hcomp (C t)).symm
  have hj' : j.IsOver (Spec (.of k)) := ⟨by
    rw [hj, ← hρ, ← Spec.map_comp]
    rfl⟩
  have hi' : i.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over p (Spec (.of k)), ← Category.assoc, hij, Category.assoc,
      hj, ← hρ, ← hφ, ← Spec.map_comp, ← Spec.map_comp]
    rfl⟩
  have hI : K.comap i = affineIdealSheaf (R := S) (Ideal.span {τ.hom (flagScale k)}) := by
    rw [hK, flagExceptionalSheaf_eq, flagSpecIdeal, ← hτ,
      comap_ofIdealTop_map_ΓSpecIso_inv, Ideal.map_span, Set.image_singleton]
  refine canonical_image_on_chart k p _ 4 R S i j (hij.trans (by rw [← hφ]; rfl)) _ ?_
    (side.etale_range ρ.hom τ.hom hr ht (fun _ ↦ rfl) hk hcomp)
  cases side
  · rw [FlagSide.order, pow_one, pow_one, hI]
  · rw [FlagSide.order, pow_two, pow_two, comap_mul, hI, affineIdealSheaf,
      affineIdealSheaf, Ideal.map_mul, ofIdealTop_mul]

end DKInequality.ProjectiveFourfold
