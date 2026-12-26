module

public import DKInequality.PicardLiftingEtale
public import DKInequality.VeryGeneralSurface
import all DKInequality.FourfoldClassifyingEtale

/-! On a smooth integral member of the complete system on E³, lift
every system of line transitions on any finite affine refinement of
one fixed cover through all the infinitesimal neighborhoods. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open DKInequality.VeryGeneral DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

variable {X : Scheme.{0}} {J K T : Type} {p : X ⟶ Spec (.of ℂ)}

theorem refine_operators (V : J × J → X.affineOpens)
    (hi : ∀ i j, (V (i,j)).val = (V (i,i)).val ⊓ (V (j,j)).val)
    (D : ∀ j, T → Operator p (V j))
    (hd : ∀ j i (h : (V i).val ≤ (V j).val) t, Extends h (D j t) (D i t))
    (U : K → X.Opens) (b : K → J) (hb : ∀ k, U k ≤ (V (b k,b k)).val)
    (W : (Fin 2 → K) → X.affineOpens) (hw : ∀ a, (W a).val = meet U a)
    (Y : (Fin 3 → K) → X.affineOpens) (hy : ∀ a, (Y a).val = meet U a) :
    ∃ (d : ∀ a, T → Operator p (W a)) (e : ∀ a, T → Operator p (Y a)),
      (∀ a i (h : (Y a).val ≤ (W i).val) t, Extends h (d i t) (e a t)) ∧
      ∀ a t, Extends ((hy a).le.trans ((meet_le U a 0).trans (hb _)))
        (D (b (a 0),b (a 0)) t) (e a t) := by
  have h₁ (a) := (hw a).le.trans ((meet_le U a 0).trans (hb _))
  have h₂ (a) := (hy a).le.trans ((meet_le U a 0).trans (hb _))
  choose d hd' using fun a t ↦ extend_on_open (W := W a) (h₁ a) (D _ t)
  choose e he' using fun a t ↦ extend_on_open (W := Y a) (h₂ a) (D _ t)
  refine ⟨d,e,fun a i h t ↦ ?_,he'⟩
  exact compare_charts (hi (b (i 0)) (b (a 0))) h (hd _ _ _ t) (hd _ _ _ t)
    (hd' i t) (he' a t)

theorem refine_coeff {M : X.Modules} {W V : X.Opens} (h : W ≤ V)
    {s : Γ(M,⊤)} {v : Γ(M,V)} {r : Γ(X,V)} (hr : M.presheaf.map V.leTop.op s = r • v) :
    M.presheaf.map W.leTop.op s = restrict h r • M.presheaf.map (homOfLE h).op v := by
  have he := congrArg (M.presheaf.map (homOfLE h).op) hr
  rw [← M.presheaf.map_comp_apply,M.map_smul] at he
  exact he

/-- A fixed affine cover on which every finite subordinate affine cover
admits simultaneous lifting of all line transitions. -/
def LiftingCover (I : X.IdealSheafData) : Prop :=
  ∃ (J : Type) (_ : Finite J) (V : J → X.affineOpens), (∀ x : X, ∃ j, x ∈ (V j).val) ∧
    ∀ (K : Type) [Finite K] (U : K → X.Opens), (∀ k, IsAffineOpen (U k)) →
      (⨆ k, U k) = ⊤ → (∀ k, ∃ j, U k ≤ (V j).val) → CanLift U I

local notation "A" => threefoldAbelianBase.toScheme
local notation "L" => threefoldSurfaceLine
local instance : (A).Over (Spec (.of ℂ)) := abelianVarietyOver threefoldAbelianBase

theorem liftingCover_of_variations (σ : LineSection L) (hσ : σ ≠ 0)
    (h : HasVariations L σ) : LiftingCover (threefoldSurfaceInclusion σ).ker := by
  have : (A).IsSeparated := ⟨by rw [← Limits.terminal.comp_from threefoldAbelianBase.toOver.hom]; infer_instance⟩
  obtain ⟨J,T,hJ,hT,V,s,k,r,u,hcover,hi,hs,hv,hr,hf,D,_,hder,hd⟩ := h
  refine ⟨J,inferInstance,fun j ↦ V (j,j),hcover,?_⟩
  intro K _ U hu hc hsub
  choose b hb using hsub
  let p := (A) ↘ Spec (.of ℂ)
  let W (a : Fin 2 → K) : (A).affineOpens := ⟨meet U a, meet_affine hu a⟩
  let Y (a : Fin 3 → K) : (A).affineOpens := ⟨meet U a, meet_affine hu a⟩
  obtain ⟨d,e,hde,he⟩ := refine_operators (p := p) V hi D hd U b hb W (fun _ ↦ rfl) Y (fun _ ↦ rfl)
  let j (a : Fin 3 → K) := (b (a 0),b (a 0))
  have hj (a : Fin 3 → K) : meet U a ≤ (V (j a)).val := (meet_le U a 0).trans (hb _)
  let v (i) := (L).obj.presheaf.map (V i).val.leTop.op (s (k i))
  let v' (a) := (L).obj.presheaf.map (homOfLE (hj a)).op (v (j a))
  let f : Functions U 2 := fun a ↦ restrict (hj a) (u (j a))
  let r' : T → Functions U 2 := fun t a ↦ restrict (hj a) (r (j a) t)
  let _ : ∀ a : Fin 2 → K, Algebra ℚ Γ((A),meet U a) := fun a ↦ chartRational p (W a)
  let _ : ∀ a : Fin 3 → K, Algebra ℚ Γ((A),meet U a) := fun a ↦ chartRational p (Y a)
  refine canLift_of_derivations σ hσ hu hc s hs v' f r' ?_ ?_ ?_ d e ?_ ?_
  · intro a
    unfold v' v
    rw [nonvanishingLocus_map,hv,inf_eq_left.mpr (hj a)]
  · intro a
    rw [← LineSection.restrict_app_one]
    apply refine_coeff (hj a)
    rw [LineSection.restrict_app_one]
    exact hf _
  · intro a t
    exact refine_coeff (hj a) (hr _ _)
  · exact fun a i t ↦ hde a (a ∘ i.succAbove) (submeet a i.succAbove) t
  · intro a t
    exact ((he a t) (u (j a))).trans (congrArg (restrict (hj a)) (hder (j a) t))

theorem exists_surface_liftingCover :
    ∃ σ : LineSection L, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      LiftingCover (threefoldSurfaceInclusion σ).ker := by
  obtain ⟨σ,hσ,hi,hs,ho,hv,_⟩ := exists_surface_with_variations (fun _ ↦ ∅)
    (fun _ ↦ ⟨⟨0,by simp⟩,by simp⟩)
  exact ⟨σ,hσ,hi,hs,ho,liftingCover_of_variations σ hσ hv⟩

end DKInequality.PicardLifting
