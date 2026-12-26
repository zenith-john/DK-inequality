module

public import DKInequality.PicardLiftingSurface
public import TauCeti.RingTheory.Derivation.FormallyEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Extending derivations to arbitrary affine refinements. For nested
affine opens the restriction is étale. Uniqueness on an overlap removes
the dependence on the original chart used to extend a derivation. -/

open AlgebraicGeometry CategoryTheory
open DKInequality.VeryGeneral DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Rings

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra ℚ R] [Algebra ℚ S] [Algebra ℚ B]

theorem extend_derivation (f : R →+* S) (hf : f.Etale) (d : Derivation ℚ R R) :
    ∃ e : Derivation ℚ S S, ∀ x, e (f x) = f (d x) := by
  let _ := f.toAlgebra
  have : Algebra.Etale R S := hf.toAlgebra
  have : IsScalarTower ℚ R S := .of_algebraMap_eq fun q ↦ (f.map_rat_algebraMap q).symm
  exact ⟨((Algebra.linearMap R S).compDer d).extendOfFormallyEtale S,
    fun x ↦ Derivation.extendOfFormallyEtale_algebraMap _ x⟩

omit [Algebra ℚ R] in
theorem commute_derivation (f : R →+* S) (hf : f.Etale) (g : S →+* B)
    (d : Derivation ℚ S S) (e : Derivation ℚ B B)
    (h : ∀ x, e (g (f x)) = g (d (f x))) (x : S) : e (g x) = g (d x) := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : Algebra.Etale R S := hf.toAlgebra
  let φ : S →ₐ[R] B := { toRingHom := g, commutes' := fun _ ↦ rfl }
  exact Derivation.apply_algHom_eq_of_formallyUnramified φ (δ := d) (δ' := e) h x

end Rings

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))

theorem etale_restrict {U W : X.Opens} (hu : IsAffineOpen U) (hw : IsAffineOpen W) (h : W ≤ U) :
    (restrict h).Etale := by
  have he := (𝟙 X : X ⟶ X).etale_appLE hu hw h
  rw [Scheme.Hom.appLE,Scheme.Hom.id_app,Category.id_comp] at he
  exact he

abbrev Operator (V : X.affineOpens) :=
  let _ := chartRational p V
  Derivation ℚ Γ(X,V) Γ(X,V)

variable {p} {V W Y : X.affineOpens}

def Extends (h : W.val ≤ V.val) (d : Operator p V) (e : Operator p W) : Prop :=
  ∀ x, e (restrict h x) = restrict h (d x)

theorem extend_on_open (h : W.val ≤ V.val) (d : Operator p V) :
    ∃ e : Operator p W, Extends h d e := by
  let _ := chartRational p V
  let _ := chartRational p W
  exact extend_derivation (restrict h) (etale_restrict V.property W.property h) d

theorem Extends.trans {h : W.val ≤ V.val} {k : Y.val ≤ W.val}
    {d : Operator p V} {e : Operator p W} {l : Operator p Y}
    (hd : Extends h d e) (he : Extends k e l) : Extends (k.trans h) d l := by
  intro x
  rw [← restrict_twice k h,he,hd,restrict_twice]

theorem Extends.cancel {h : W.val ≤ V.val} {k : Y.val ≤ W.val}
    {d : Operator p V} {e : Operator p W} {l : Operator p Y}
    (hd : Extends h d e) (he : Extends (k.trans h) d l) : Extends k e l := by
  let _ := chartRational p W
  let _ := chartRational p Y
  apply commute_derivation (restrict h) (etale_restrict V.property W.property h)
  intro x
  rw [hd,restrict_twice,restrict_twice,he]

/-- Extension from two different original charts is compatible on
nested subcharts, by comparison on the old pair intersection. -/
theorem compare_charts {V₁ V₂ V₁₂ : X.affineOpens} (hv : V₁₂.val = V₁.val ⊓ V₂.val)
    {h₁ : W.val ≤ V₁.val} {h₂ : Y.val ≤ V₂.val} (k : Y.val ≤ W.val)
    {d₁ : Operator p V₁} {d₂ : Operator p V₂} {d₁₂ : Operator p V₁₂}
    {e : Operator p W} {l : Operator p Y}
    (ha : Extends (hv.le.trans inf_le_left) d₁ d₁₂)
    (hb : Extends (hv.le.trans inf_le_right) d₂ d₁₂)
    (he : Extends h₁ d₁ e) (hl : Extends h₂ d₂ l) :
    Extends k e l := by
  have hk : Y.val ≤ V₁₂.val := (le_inf (k.trans h₁) h₂).trans hv.ge
  exact he.cancel (k := k) (ha.trans (hb.cancel (k := hk) hl))

end DKInequality.PicardLifting
