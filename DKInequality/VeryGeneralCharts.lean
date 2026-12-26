module

public import DKInequality.VeryGeneralDiagram
public import DKInequality.FourfoldGeneralMatrix
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! Differentiating the equation of a general member in every chosen
direction. On a finite diagram of affine opens the derivations commute
with all restriction maps and fix all prescribed coefficient functions. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.VeryGeneral

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {A : Scheme.{0}} (a : A ⟶ Spec (.of ℂ)) [Smooth a]
    {J T : Type} [Fintype J] [Fintype T] [DecidableEq T]
    (V : J → A.affineOpens)

abbrev chartRational (V : A.affineOpens) : Algebra ℚ Γ(A,V) :=
  ((incidenceBaseAlgebraMap ℂ a V).comp (algebraMap ℚ ℂ)).toAlgebra

theorem chart_parameters (P : ℕ → (MatrixEntry × T → ℂ) → Prop)
    (hp : ∀ n, Avoidable (P n)) (r : ∀ j, T → Γ(A,V j)) :
    letI : ∀ j, Algebra ℚ Γ(A,V j) := fun j ↦ chartRational a (V j)
    ∃ c : MatrixEntry × T → ℂ, (∀ n, P n c) ∧
    ∃ d : ∀ j, MatrixEntry × T → Derivation ℚ Γ(A,V j) Γ(A,V j),
      (∀ j i t, d j i (r j t) = 0) ∧
      (∀ j (p q : MatrixEntry) t, d j (p,t)
        (∑ l, incidenceBaseAlgebraMap ℂ a (V j) (c (q,l)) * r j l) =
          if q = p then r j t else 0) ∧
      (∀ j k (h : (V k).val ≤ (V j).val) i x,
        d k i (affineMatrixRestrict (V j) (V k) h x) =
          affineMatrixRestrict (V j) (V k) h (d j i x)) := by
  classical
  let _ : ∀ j, Algebra ℚ Γ(A,V j) := fun j ↦ chartRational a (V j)
  let R' (j : J) := Γ(A,V j)
  let : ∀ j, Algebra ℂ (R' j) := fun j ↦ affineMatrixAlgebra ℂ a (V j)
  have : ∀ j, IsScalarTower ℚ ℂ (R' j) := fun j ↦ IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsm (j : J) : Algebra.Smooth ℂ (R' j) := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (R' j)))) := by
      change Smooth (Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap ℂ a (V j))))
      rw [incidenceBaseAlgebraMap_spec]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  let edge (j k : J) (h : (V k).val ≤ (V j).val) : R' j →ₐ[ℂ] R' k :=
    { toRingHom := affineMatrixRestrict (V j) (V k) h
      commutes' := fun z ↦ DFunLike.congr_fun (affineMatrixRestrict_base ℂ a (V j) (V k) h) z }
  let E (j k : J) : Finset (R' j →ₐ[ℂ] R' k) :=
    if h : (V k).val ≤ (V j).val then {edge j k h} else ∅
  obtain ⟨c,hc,δ,hδ,d,hd,he,hf⟩ := compatible_parameters P hp (fun j ↦ ↥(R' j))
    (fun j ↦ Finset.univ.image (r j)) E
  have hr (j i t) : d j i (r j t) = 0 := hd j i _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨c,hc,d,hr,?_,?_⟩
  · intro j p q t
    have hu (i m) : d j i (algebraMap ℂ (R' j) (c m)) = if m = i then 1 else 0 := by
      rw [he,hδ]
      split <;> simp
    change d j (p,t) (∑ l, algebraMap ℂ (R' j) (c (q,l)) * r j l) = _
    rw [map_sum]
    have hh (l : T) :
        d j (p,t) (algebraMap ℂ (R' j) (c (q,l)) * r j l) =
          if (q,l) = (p,t) then r j l else 0 := by
      rw [Derivation.leibniz,hu,hr]
      split <;> simp
    simp only [hh,Prod.mk.injEq]
    by_cases h : q = p <;> simp [h]
  · intro j k h i x
    exact hf j k (edge j k h) (by unfold E; rw [dite_eq_left h]; exact Finset.mem_singleton_self _) i x

end DKInequality.VeryGeneral
