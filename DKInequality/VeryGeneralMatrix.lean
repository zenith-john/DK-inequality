module

public import DKInequality.VeryGeneralCharts
public import DKInequality.ThreefoldSmoothMember
public import DKInequality.BundleHomEuler
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! Simultaneous avoidance in a complete linear system, with enough
independent coefficient derivatives to certify smoothness on every chart. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.VeryGeneral

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

set_option quotPrecheck false

section Avoid
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A proper exceptional locus meeting each affine line through its
complement in at most countably many points. -/
def Thin (Z : Set W) : Prop :=
  (∃ w, w ∉ Z) ∧ ∀ w, w ∉ Z → ∀ u, {t : ℂ | w + t • u ∈ Z}.Countable

theorem thin_of_polynomial (Z : Set W) (hp : ∃ w, w ∉ Z)
    (h : ∀ w, w ∉ Z → ∀ u, ∃ p : Polynomial ℂ, p ≠ 0 ∧
      ∀ z : ℂ, w + z • u ∈ Z → p.IsRoot z) : Thin Z := by
  refine ⟨hp,fun w hw u ↦ ?_⟩
  obtain ⟨p,hp',hz⟩ := h w hw u
  exact (Polynomial.finite_setOfPred_isRoot hp').countable.mono (fun z ↦ hz z)

variable {T : Type} [Fintype T] [DecidableEq T]
def entry (s : T → W) (v : MatrixEntry × T → ℂ) := ∑ t, v ((0,0),t) • s t

theorem avoidable_entry (s : T → W) (hs : ∀ w, ∃ c : T → ℂ, ∑ t, c t • s t = w)
    (Z : Set W) (hz : Thin Z) : Avoidable (fun v ↦ entry s v ∉ Z) := by
  constructor
  · obtain ⟨w,hw⟩ := hz.1
    obtain ⟨c,rfl⟩ := hs w
    exact ⟨fun i ↦ c i.2,hw⟩
  · rintro v hv ⟨p,i⟩
    by_cases h : p = (0,0)
    · subst p
      let a : MatrixEntry × T := ((0,0),i)
      have e (z : ℂ) : entry s (Function.update v a z) =
          entry s v + (z - v a) • s i := by
        unfold entry
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun t ↦ v ((0,0),t) • s t) (Finset.mem_univ i)]
        have he : ∀ t ∈ Finset.univ.erase i, Function.update v a z ((0,0),t) = v ((0,0),t) :=
          fun t ht ↦ Function.update_of_ne (fun eq ↦ (Finset.mem_erase.mp ht).1 (congrArg Prod.snd eq)) _ _
        rw [Finset.sum_congr rfl (fun t ht ↦ congrArg (fun c : ℂ ↦ c • s t) (he t ht))]
        change Function.update v a z a • s i + _ = v a • s i + _ + _
        rw [Function.update_self, sub_smul]
        abel
      refine ((hz.2 _ hv (s i)).image (fun t ↦ t + v a)).mono ?_
      intro z h
      exact ⟨z - v a, by change entry s v + (z - v a) • s i ∈ Z; rw [← e]; exact not_not.mp h, sub_add_cancel _ _⟩
    · have e (z : ℂ) : entry s (Function.update v (p,i) z) = entry s v := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Function.update_of_ne (fun eq ↦ h (congrArg Prod.fst eq.symm))]
      apply Set.countable_empty.mono
      exact fun z hz' ↦ (hz' (by dsimp only; rw [e]; exact hv)).elim

end Avoid

variable {A : Scheme.{0}} [A.Over (Spec (.of ℂ))]
local notation "a₀" => A ↘ Spec (.of ℂ)
variable (L : InvertibleSheaf A) {T : Type} [Fintype T]
    (s : T → Γ(L.obj, ⊤))

def matrix (c : MatrixEntry × T → ℂ) : SectionMatrix L := fun i j ↦
  L.obj.unitHomEquivTop.symm (∑ t, c ((i,j),t) • s t)

theorem matrix_app (c : MatrixEntry × T → ℂ)
    (V : A.affineOpens) (v : Γ(L.obj, V)) (r : T → Γ(A, V))
    (hr : ∀ t, L.obj.presheaf.map V.val.leTop.op (s t) = r t • v) (i j) :
    (matrix L s c i j).app V (1 : Γ(A, V)) =
      (∑ t, incidenceBaseAlgebraMap ℂ (a₀) V (c ((i,j),t)) * r t) • v := by
  let a := a₀
  let e := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm
  have hc : (a.appLE ⊤ V.val le_top).hom.comp e.toRingHom = incidenceBaseAlgebraMap ℂ a V := by
    have hspec : Spec.map (CommRingCat.ofHom ((a.appLE ⊤ V.val le_top).hom.comp e.toRingHom)) =
        Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap ℂ a V)) := by
      rw [incidenceBaseAlgebraMap_spec]
      exact (V.property.fromSpec_comp_eq_SpecMap a).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have htop : (matrix L s c i j).app ⊤ (1 : Γ(A, ⊤)) = ∑ t, c ((i,j),t) • s t :=
    (unitHomEquivTop_apply L.obj _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [← LineSection.restrict_app_one, htop, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [base_smul_globalSections, baseRingToGlobalSections_apply, L.obj.map_smul,
    hr, ← mul_smul, ← hc]
  rfl

/-- A spanning family of infinitesimal variations of σ, written in frames
on the cover and on each double intersection. The derivations fix the
frame changes and are compatible with restriction. -/
def HasVariations (σ : LineSection L) : Prop :=
  ∃ (J T : Type) (_ : Fintype J) (_ : Fintype T)
    (V : J × J → A.affineOpens) (s : T → Γ(L.obj, ⊤)) (k : J × J → T)
    (r : ∀ j, T → Γ(A,V j)) (u : ∀ j, Γ(A,V j)),
    letI : ∀ j, Algebra ℚ Γ(A,V j) := fun j ↦ chartRational (a₀) (V j)
    let v (j) := L.obj.presheaf.map (V j).val.leTop.op (s (k j))
    (∀ x : A, ∃ j, x ∈ (V (j,j)).val) ∧
    (∀ i j, (V (i,j)).val = (V (i,i)).val ⊓ (V (j,j)).val) ∧
    (∀ w, ∃ c : T → ℂ, ∑ t, c t • s t = w) ∧
    (∀ j, L.obj.nonvanishingLocus (v j) = (V j).val) ∧
    (∀ j t, L.obj.presheaf.map (V j).val.leTop.op (s t) = r j t • v j) ∧
    (∀ j, σ.app (V j) (1 : Γ(A,V j)) = u j • v j) ∧
    ∃ d : ∀ j, T → Derivation ℚ Γ(A,V j) Γ(A,V j),
      (∀ j t l, d j t (r j l) = 0) ∧ (∀ j t, d j t (u j) = r j t) ∧
      (∀ j i (h : (V i).val ≤ (V j).val) t x,
        d i t (affineMatrixRestrict (V j) (V i) h x) =
          affineMatrixRestrict (V j) (V i) h (d j t x))

theorem matrix_of_avoidance [Smooth (a₀)] {J : Type} [Fintype J]
    (k : J × J → T) (V : J × J → A.affineOpens)
    (hV : ∀ j, (V j).val ≤ L.obj.nonvanishingLocus (s (k j)))
    (hcover : ∀ x : A, ∃ j, x ∈ (V (j,j)).val)
    (hinter : ∀ i j, (V (i,j)).val = (V (i,i)).val ⊓ (V (j,j)).val)
    (hs : ∀ w, ∃ c : T → ℂ, ∑ t, c t • s t = w)
    (Z : ℕ → Set Γ(L.obj, ⊤)) (hz : ∀ n, Thin (Z n)) :
    ∃ f : SectionMatrix L, HasDualEntryDerivations f ∧ HasVariations L (f 0 0) ∧
      ∀ n, L.obj.unitHomEquivTop (f 0 0) ∉ Z n := by
  classical
  let a := a₀
  let R (j : J × J) := Γ(A, V j)
  let v (j : J × J) := L.obj.presheaf.map (V j).val.leTop.op (s (k j))
  have hv (j : J × J) : L.obj.nonvanishingLocus (v j) = (V j).val := by
    unfold v
    rw [nonvanishingLocus_map, inf_eq_left.mpr (hV j)]
  have hcoeff (j : J × J) (t : T) : ∃ z : R j,
      L.obj.presheaf.map (V j).val.leTop.op (s t) = z • v j ∧ (t = k j → z = 1) := by
    by_cases he : t = k j
    · subst t
      exact ⟨1, (one_smul _ _).symm, fun _ ↦ rfl⟩
    obtain ⟨z, hz⟩ := surjective_smul_of_le_nonvanishingLocus (hv j).ge
      (L.obj.presheaf.map (V j).val.leTop.op (s t))
    exact ⟨z, hz.symm, fun h ↦ (he h).elim⟩
  choose r hr hr1 using hcoeff
  let _ : ∀ j, Algebra ℚ (R j) := fun j ↦ chartRational a (V j)
  obtain ⟨c,hc,d,hd,hu,he⟩ := chart_parameters a V (fun n v ↦ entry s v ∉ Z n)
    (fun n ↦ avoidable_entry s hs _ (hz n)) r
  let u (j : J × J) (p : MatrixEntry) := ∑ t, incidenceBaseAlgebraMap ℂ a (V j) (c (p,t)) * r j t
  refine ⟨matrix L s c,fun x ↦ ?_,?_,fun n ↦ ?_⟩
  · obtain ⟨i,hj⟩ := hcover x
    let j := (i,i)
    refine ⟨V j,hj,v j,u j,hv j,matrix_app L s c (V j) (v j) (r j) (hr j),
      chartRational a (V j),fun p ↦ d j (p,k j),fun p q ↦ ?_⟩
    simpa only [hr1 j (k j) rfl] using hu j p q (k j)
  · exact ⟨J,T,inferInstance,inferInstance,V,s,k,r,fun j ↦ u j (0,0),
      hcover,hinter,hs,hv,hr,fun j ↦ matrix_app L s c (V j) (v j) (r j) (hr j) 0 0,
      fun j t ↦ d j ((0,0),t),fun j t ↦ hd j ((0,0),t),
      fun j t ↦ (hu j (0,0) (0,0) t).trans (ite_eq_left rfl),
      fun j i h t ↦ he j i h ((0,0),t)⟩
  · rw [matrix, Equiv.apply_symm_apply]
    exact hc n

end DKInequality.VeryGeneral
