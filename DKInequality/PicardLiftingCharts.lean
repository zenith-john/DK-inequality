module

public import DKInequality.PicardLiftingCech
public import DKInequality.PicardLiftingTransition
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.Tactic.FinCases

/-! Lifting the transition functions of a line bundle on a fixed affine
cover. All regular functions are taken on opens of the ambient scheme. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} {n : ℕ} {I : X.IdealSheafData}

theorem meet_affine [X.IsSeparated] (hu : ∀ j, IsAffineOpen (U j)) (a : Fin (n+1) → J) :
    IsAffineOpen (meet U a) := by
  have h : meet U a = ⨅ i, U (a i) :=
    le_antisymm (le_iInf (meet_le U a)) (le_meet U a fun i ↦ iInf_le _ i)
  rw [h]
  exact IsAffineOpen.iInf fun i ↦ hu _

theorem sections_power (I : X.IdealSheafData) (n : ℕ) {W : X.Opens} (hw : IsAffineOpen W) :
    (I^n).sections W = (I.sections W)^n := by
  rw [I.sections_eq_ideal ⟨W, hw⟩,(I^n).sections_eq_ideal ⟨W, hw⟩,
    Scheme.IdealSheafData.ideal_pow,Pi.pow_apply]

abbrev Functions (U : J → X.Opens) (n : ℕ) :=
  ∀ a : Fin (n+1) → J, Γ(X,meet U a)

def restrict {W V : X.Opens} (h : W ≤ V) : Γ(X,V) →+* Γ(X,W) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem restrict_twice {W V Y : X.Opens} (h : W ≤ V) (k : V ≤ Y) (x : Γ(X,Y)) :
    restrict h (restrict k x) = restrict (h.trans k) x := by
  change X.presheaf.map _ (X.presheaf.map _ x) = X.presheaf.map _ x
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem submeet {k l : ℕ} (a : Fin k → J) (i : Fin l → Fin k) :
    meet U a ≤ meet U (a ∘ i) :=
  le_meet U _ (fun j ↦ meet_le U a (i j))

def atIndices {k : ℕ} (g : Functions U n) (a : Fin k → J) (i : Fin (n+1) → Fin k) :
    Γ(X,meet U a) := restrict (submeet a i) (g (a ∘ i))

def drop (g : Functions U n) (a : Fin (n+2) → J) (i : Fin (n+2)) : Γ(X,meet U a) :=
  atIndices g a i.succAbove

theorem atIndices_twice {k l : ℕ} (g : Functions U n) (a : Fin k → J)
    (i : Fin l → Fin k) (j : Fin (n+1) → Fin l) :
    restrict (submeet (U := U) a i) (atIndices g (a ∘ i) j) = atIndices g a (i ∘ j) := by
  unfold atIndices
  rw [restrict_twice]
  rfl

/-- Lifts of the two directions of an invertible transition, and its
ordered cocycle equation on the current thickening. -/
structure Transitions (U : J → X.Opens) (I : X.IdealSheafData) (n : ℕ) where
  g : Functions U 1
  inv : Functions U 1
  unit : ∀ a, g a * inv a - 1 ∈ (I^n).sections (meet U a)
  law : ∀ a, drop g a 2 * drop g a 0 - drop g a 1 ∈ (I^n).sections (meet U a)

namespace Transitions

variable (t : Transitions U I n)

def error : Functions U 2 := fun a ↦
  defect (drop t.g a 2) (drop t.g a 0) (drop t.g a 1) (drop t.inv a 1)

theorem error_mem (a : Fin 3 → J) : t.error a ∈ (I^n).sections (meet U a) :=
  Ideal.mul_mem_left _ _ (t.law a)

theorem unit_at {k : ℕ} (a : Fin k → J) (i : Fin 2 → Fin k) :
    atIndices t.g a i * atIndices t.inv a i - 1 ∈ (I^n).sections (meet U a) := by
  have h := (I^n).map_mem_sections (homOfLE (submeet (U := U) a i)) (t.unit (a ∘ i))
  change restrict (submeet a i) _ ∈ _ at h
  rwa [map_sub,map_mul,map_one] at h

theorem law_at {k : ℕ} (a : Fin k → J) (i : Fin 3 → Fin k) :
    atIndices t.g a (i ∘ (2 : Fin 3).succAbove) * atIndices t.g a (i ∘ (0 : Fin 3).succAbove) -
      atIndices t.g a (i ∘ (1 : Fin 3).succAbove) ∈ (I^n).sections (meet U a) := by
  have h := (I^n).map_mem_sections (homOfLE (submeet (U := U) a i)) (t.law (a ∘ i))
  change restrict (submeet a i) _ ∈ _ at h
  rwa [map_sub,map_mul,drop,drop,drop,atIndices_twice,atIndices_twice,atIndices_twice] at h

theorem error_at (a : Fin 4 → J) (i : Fin 4) :
    drop t.error a i =
      defect (atIndices t.g a (i.succAbove ∘ (2 : Fin 3).succAbove))
        (atIndices t.g a (i.succAbove ∘ (0 : Fin 3).succAbove))
        (atIndices t.g a (i.succAbove ∘ (1 : Fin 3).succAbove))
        (atIndices t.inv a (i.succAbove ∘ (1 : Fin 3).succAbove)) := by
  change restrict (submeet a i.succAbove) (t.error (a ∘ i.succAbove)) = _
  simp only [error, defect, map_mul, map_sub, drop, atIndices_twice]

private theorem skips (i j : Fin 3) (h : i ≤ j) :
    (j.succ.succAbove ∘ i.succAbove) = (i.castSucc.succAbove ∘ j.succAbove) := by
  funext k
  have e := Fin.succAbove_succAbove_succAbove_predAbove j.succ i k
  rw [Fin.succAbove_succ_of_le _ _ h,Fin.predAbove_succ_of_le _ _ h] at e
  exact e.symm

theorem cocycle [X.IsSeparated] (hu : ∀ j, IsAffineOpen (U j)) (hn : 0 < n)
    (a : Fin 4 → J) :
    drop t.error a 0 - drop t.error a 1 + drop t.error a 2 - drop t.error a 3 ∈
      (I^(n+1)).sections (meet U a) := by
  have h₀ := t.law_at a (0 : Fin 4).succAbove
  have h₁ := t.law_at a (1 : Fin 4).succAbove
  have h₂ := t.law_at a (2 : Fin 4).succAbove
  have h₃ := t.law_at a (3 : Fin 4).succAbove
  have h₀₂ := t.unit_at a ((1 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove)
  have h₁₃ := t.unit_at a ((0 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove)
  have h₀₃ := t.unit_at a ((1 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove)
  simp only [error_at, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    skips 0 0 le_rfl, skips 0 1 (by decide), skips 0 2 (by decide),
    skips 1 1 le_rfl, skips 1 2 (by decide), skips 2 2 le_rfl,
    sections_power I _ (meet_affine hu a)] at h₀ h₁ h₂ h₃ h₀₂ h₁₃ h₀₃ ⊢
  exact defect_cocycle hn h₀₂ h₁₃ h₀₃ h₃ h₀ h₁ h₂

/-- A primitive in the associated graded piece yields a compatible
lift of the transition functions to the next infinitesimal neighborhood. -/
theorem lift_of_primitive [X.IsSeparated] (hu : ∀ j, IsAffineOpen (U j)) (hn : 0 < n)
    (b : Functions U 1) (hb : ∀ a, b a ∈ (I^n).sections (meet U a))
    (he : ∀ a, drop b a 0 - drop b a 1 + drop b a 2 - t.error a ∈
      (I^(n+1)).sections (meet U a)) :
    ∃ v : Transitions U I (n+1), ∀ a, v.g a - t.g a ∈ (I^n).sections (meet U a) := by
  let g : Functions U 1 := fun a ↦ t.g a * (1 - b a)
  have hg (a) : g a - t.g a ∈ (I^n).sections (meet U a) := by
    rw [show g a - t.g a = (-t.g a) * b a by unfold g; ring]
    exact Ideal.mul_mem_left _ _ (hb a)
  have hunit (a) : g a * t.inv a - 1 ∈ (I^n).sections (meet U a) := by
    rw [show g a * t.inv a - 1 = (g a - t.g a)*t.inv a + (t.g a * t.inv a - 1) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hg a)) (t.unit a)
  refine ⟨⟨g,fun a ↦ t.inv a * (2 - g a * t.inv a),?_,?_⟩,hg⟩
  · intro a
    have h := hunit a
    rw [sections_power I _ (meet_affine hu a)] at h ⊢
    exact (improve_inverse hn h).1
  · intro a
    have hw := t.unit_at a (1 : Fin 3).succAbove
    have hl := t.law a
    have ha (i : Fin 3) : drop b a i ∈ (I^n).sections (meet U a) :=
      (I^n).map_mem_sections (homOfLE (submeet a i.succAbove)) (hb _)
    have he' := he a
    simp only [sections_power I _ (meet_affine hu a)] at hw hl ha he' ⊢
    have h := correct_transition hn hw hl (ha 2) (ha 0) he'
    simpa only [g,drop,atIndices,map_mul,map_sub,map_one] using h

end Transitions
end DKInequality.PicardLifting
