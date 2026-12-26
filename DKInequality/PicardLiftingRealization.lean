module

public import DKInequality.PicardLiftingFrames
import Mathlib.Tactic.FinCases

/-! From transition functions modulo an ideal power to a line bundle on
the associated closed subscheme. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X D E : Scheme.{0}} {J : Type} {U : J → X.Opens} {I : X.IdealSheafData}
    {n : ℕ} (p : D ⟶ X)

abbrev inverseCover (U : J → X.Opens) := fun i ↦ p ⁻¹ᵁ U i

theorem le_pair {i j : J} {W : D.Opens} (hi : W ≤ p ⁻¹ᵁ U i) (hj : W ≤ p ⁻¹ᵁ U j) :
    W ≤ p ⁻¹ᵁ meet U ![i,j] := by
  have h : U i ⊓ U j ≤ meet U ![i,j] := by
    apply le_meet
    intro l
    fin_cases l
    · exact inf_le_left
    · exact inf_le_right
  exact (le_inf hi hj).trans (p.preimage_mono h)

theorem le_triple {i j l : J} {W : D.Opens}
    (hi : W ≤ p ⁻¹ᵁ U i) (hj : W ≤ p ⁻¹ᵁ U j) (hl : W ≤ p ⁻¹ᵁ U l) :
    W ≤ p ⁻¹ᵁ meet U ![i,j,l] := by
  have h : U i ⊓ U j ⊓ U l ≤ meet U ![i,j,l] := by
    apply le_meet
    intro k
    fin_cases k
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right
  exact (le_inf (le_inf hi hj) hl).trans (p.preimage_mono h)

def entry (g : Functions U 1) (i j : J) (W : D.Opens)
    (hi : W ≤ p ⁻¹ᵁ U i) (hj : W ≤ p ⁻¹ᵁ U j) : Γ(D,W) :=
  p.appLE _ _ (le_pair p hi hj) (g ![i,j])

theorem entry_res (g : Functions U 1) (i j : J) (W V : D.Opens)
    (hi : W ≤ p ⁻¹ᵁ U i) (hj : W ≤ p ⁻¹ᵁ U j) (k : V ≤ W) :
    restrict k (entry p g i j W hi hj) = entry p g i j V (k.trans hi) (k.trans hj) := by
  unfold entry restrict
  exact ConcreteCategory.congr_hom (p.appLE_map (le_pair p hi hj) (homOfLE k).op) _

theorem app_drop (g : Functions U 1) (a : Fin 3 → J) {W : D.Opens}
    (h : W ≤ p ⁻¹ᵁ meet U a) (i : Fin 3) :
    p.appLE _ _ h (drop g a i) =
      p.appLE _ _ (h.trans (p.preimage_mono (submeet a i.succAbove))) (g (a ∘ i.succAbove)) := by
  exact ConcreteCategory.congr_hom (p.map_appLE h (homOfLE (submeet a i.succAbove)).op) _

theorem appLE_eq [IsClosedImmersion p] {W : X.Opens} {V : D.Opens} (h : V ≤ p ⁻¹ᵁ W)
    {x y : Γ(X,W)} (he : x-y ∈ p.ker.sections W) :
    p.appLE W V h x = p.appLE W V h y := by
  rw [Scheme.Hom.mem_ker_sections_iff,map_sub,sub_eq_zero] at he
  rw [Scheme.Hom.appLE,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,he]

namespace Transitions
variable [IsClosedImmersion p] (hp : p.ker = I^n) (t : Transitions U I n)

include hp in
theorem entry_comp (i j l : J) (W : D.Opens)
    (hi : W ≤ p ⁻¹ᵁ U i) (hj : W ≤ p ⁻¹ᵁ U j) (hl : W ≤ p ⁻¹ᵁ U l) :
    entry p t.g i j W hi hj * entry p t.g j l W hj hl = entry p t.g i l W hi hl := by
  have h := t.law ![i,j,l]
  rw [← hp] at h
  have he := appLE_eq p (le_triple p hi hj hl) h
  rw [map_mul,app_drop,app_drop,app_drop] at he
  have h₀ : ![i,j,l] ∘ (0 : Fin 3).succAbove = ![j,l] := by funext k; fin_cases k <;> rfl
  have h₁ : ![i,j,l] ∘ (1 : Fin 3).succAbove = ![i,l] := by funext k; fin_cases k <;> rfl
  have h₂ : ![i,j,l] ∘ (2 : Fin 3).succAbove = ![i,j] := by funext k; fin_cases k <;> rfl
  have aux {a b : Fin 2 → J} (h : a = b)
      (ha : W ≤ p ⁻¹ᵁ meet U a) (hb : W ≤ p ⁻¹ᵁ meet U b) :
      p.appLE _ _ ha (t.g a) = p.appLE _ _ hb (t.g b) := by subst b; rfl
  rw [aux h₀ _ (le_pair p hj hl),aux h₁ _ (le_pair p hi hl),aux h₂ _ (le_pair p hi hj)] at he
  exact he

include hp in
theorem entry_diag (i : J) (W : D.Opens) (hi : W ≤ p ⁻¹ᵁ U i) :
    entry p t.g i i W hi hi = 1 := by
  have h := t.unit ![i,i]
  rw [← hp] at h
  have he := appLE_eq p (le_pair p hi hi) h
  rw [map_mul,map_one] at he
  have eq : entry p t.g i i W hi hi * entry p t.inv i i W hi hi = 1 := he
  calc
    _ = entry p t.g i i W hi hi * (entry p t.g i i W hi hi * entry p t.inv i i W hi hi) :=
      by rw [eq,mul_one]
    _ = 1 := by rw [← mul_assoc,t.entry_comp p hp,eq]

def changes (hp : p.ker = I^n) (t : Transitions U I n) : ChangeOfBasis (inverseCover p U) where
  g := entry p t.g
  res := entry_res p t.g
  diag := t.entry_diag p hp
  comp := t.entry_comp p hp

end Transitions

def Represents (g : Functions U 1) (L : InvertibleSheaf D) : Prop :=
  ∃ b : Frames L (inverseCover p U), ∀ i j W hi hj,
    b.changes.g i j W hi hj = entry p g i j W hi hj

theorem Represents.unique {L M : InvertibleSheaf D} {g : Functions U 1}
    (hc : ⨆ i, U i = ⊤) (hl : Represents p g L) (hm : Represents p g M) :
    LineBundleClass.mk L = LineBundleClass.mk M := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hm
  apply a.class_eq b (p.iSup_preimage_eq_top hc)
  have h : a.changes.g = b.changes.g :=
    funext fun i ↦ funext fun j ↦ funext fun W ↦ funext fun hi ↦ funext fun hj ↦
      (ha i j W hi hj).trans (hb i j W hi hj).symm
  generalize a.changes = c, b.changes = d at *
  cases c
  cases d
  congr

theorem ChangeOfBasis.line_frames (c : ChangeOfBasis U) (hc : ⨆ i, U i = ⊤) :
    ∃ b : Frames (c.line hc) U, b.changes = c := by
  have h (i : J) : (c.line hc).obj.nonvanishingLocus (c.basis i) = U i := by
    refine le_antisymm (nonvanishingLocus_le _) ?_
    apply (le_nonvanishingLocus_iff _ (𝟙 (U i))).mpr
    intro W j
    exact c.frame_bijective i j.le
  let b : Frames (c.line hc) U := ⟨c.basis,h⟩
  have he : b.changes.g = c.g := by
    funext i j W hi hj
    apply (b.frame_bijective i hi).injective
    change b.scalar i hi (b.frame j hj) • _ = _
    rw [Frames.scalar_spec]
    exact c.frame_change i j hi hj
  refine ⟨b,?_⟩
  generalize b.changes = d at he ⊢
  cases d
  cases c
  congr

theorem Transitions.realize [IsClosedImmersion p] (hp : p.ker = I^n)
    (hc : ⨆ i, U i = ⊤) (t : Transitions U I n) :
    ∃ L : InvertibleSheaf D, Represents p t.g L := by
  let c := t.changes p hp
  obtain ⟨b,hb⟩ := c.line_frames (p.iSup_preimage_eq_top hc)
  refine ⟨_,b,fun i j W hi hj ↦ ?_⟩
  rw [hb]
  rfl

end DKInequality.PicardLifting
