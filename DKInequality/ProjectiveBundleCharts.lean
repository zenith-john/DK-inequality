module

public import DKInequality.ProjectiveBundleFrame

/-! Trivializations on the pullbacks to all nonempty closed subschemes
of the base, with the actual pullback of the relative twisting sheaf. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveGeneration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {Y B D : Scheme.{0}} (π : Y ⟶ B) (L : Y.Modules)

def SectionSequence : Prop :=
  ∀ (S : CommRingCat.{0}) [IsNoetherianRing S] (A : (Spec S).Modules), A.IsFinitePresentation →
    let q := projectiveLine S ↘ Spec (.of S)
    CartierRestriction.Extension ((Scheme.Modules.pullback q).obj A)
      ((Scheme.Modules.pullback q).obj A ⊗ lineTwist S 1)
      ((pushforward (projectiveLine.infinitySection S)).obj A)

theorem chart_after_base_change (hseq : SectionSequence)
    {R T : CommRingCat.{0}} [IsNoetherianRing T] [Nonempty (Spec T)]
    (u : projectiveLine R ⟶ Y) (b : Spec R ⟶ B)
    (hu : IsPullback u (projectiveLine R ↘ Spec (.of R)) π b)
    (e : (Scheme.Modules.pullback u).obj L ≅ lineTwist R 1)
    (r : D ⟶ B) (k : Spec T ⟶ D) [IsOpenImmersion k] [QuasiCompact k]
    (f : Spec T ⟶ Spec R) (hf : f ≫ b = k ≫ r) :
    Nonempty (Chart (pullback.fst r π) ((Scheme.Modules.pullback (pullback.snd r π)).obj L)) := by
  let _ : Algebra R T := (Spec.preimage f).hom.toAlgebra
  let t := projectiveLine.baseChangeProjection R T
  let q := projectiveLine T ↘ Spec (.of T)
  have ht : IsPullback t q (projectiveLine R ↘ Spec (.of R)) f := by
    have h := projectiveLine.isPullback_baseChangeProjection R T
    have he : Spec.map (CommRingCat.ofHom (algebraMap R T)) = f := Spec.map_preimage _
    rw [he] at h
    exact h
  have hs : IsPullback (t ≫ u) q π (k ≫ r) := hf ▸ (ht.paste_horiz hu)
  let j := pullback.lift (q ≫ k) (t ≫ u) (by rw [Category.assoc]; exact hs.w.symm)
  have hj : IsPullback j q (pullback.fst r π) k := by
    have h : IsPullback (j ≫ pullback.snd r π) q π (k ≫ r) := by
      simpa only [j, pullback.lift_snd] using hs
    exact h.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback r π).flip
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip ‹IsOpenImmersion k›
  have : QuasiCompact j := MorphismProperty.of_isPullback hj.flip ‹QuasiCompact k›
  let a := projectiveLine.polynomialChartι T 0
  have : IsLocallyNoetherian (projectiveLine T) := LocallyOfFiniteType.isLocallyNoetherian q
  have : QuasiCompact a := by unfold a; infer_instance
  refine ⟨{ R := T, k := k, U := projectiveLine T, j := j, q := q, square := hj,
            a := a, over := projectiveLine.polynomialChartι_over T 0,
            s := projectiveLine.infinitySection T, cover := ?_, sequence := ?_ }⟩
  · intro x
    change x ∈ Set.range a ∨ x ∈ Set.range (projectiveLine.infinitySection T)
    rw [projectiveLine.range_infinitySection T]
    exact em _
  · intro A hA
    obtain ⟨d⟩ := lineTwist_baseChange R T 1
    let l : (Scheme.Modules.pullback j).obj
        ((Scheme.Modules.pullback (pullback.snd r π)).obj L) ≅ lineTwist T 1 :=
      (pullbackComp j (pullback.snd r π)).app L ≪≫
        (pullbackCongr (pullback.lift_snd _ _ _)).app L ≪≫
        ((pullbackComp t u).app L).symm ≪≫ (Scheme.Modules.pullback t).mapIso e ≪≫ d
    exact (hseq T A hA).transport (Iso.refl _) ((tensorLeft _).mapIso l.symm) (Iso.refl _)

variable (E : FiniteLocallyFreeSheaf B)
local notation "F" => (FiniteLocallyFreeSheaf.toQuasicoherent B).obj E
local notation "A" => ((gradedSymmetricAlgebra B).obj (F)).obj

theorem charts [IsLocallyNoetherian B] (hseq : SectionSequence) (hr : ∀ x, E.rank x = 2)
    (r : D ⟶ B) [IsClosedImmersion r] [Nonempty D] :
    Nonempty (Chart (pullback.fst r (A).relativeProjToBase)
      ((Scheme.Modules.pullback (pullback.snd r (A).relativeProjToBase)).obj
        ((A).relativeProjTwistingSheaf 1))) := by
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian r
  obtain ⟨x⟩ := ‹Nonempty D›
  obtain ⟨W,hx,hw⟩ := ProjectiveTwist.frames E hr (r x)
  obtain ⟨U,hU,hxU,huw⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨_,u,hu,⟨e⟩⟩ := frame_chart (F) (hw U huw hU) 1
  let V := r ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage r
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : Nonempty (Spec Γ(D,V)) := by
    obtain ⟨z,_⟩ := hV.range_fromSpec.ge (show x ∈ V from hxU)
    exact ⟨z⟩
  have : IsNoetherianRing Γ(D,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  have hsub : Set.range (hV.fromSpec ≫ r) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    exact (hV.range_fromSpec.le ⟨z,rfl⟩ : hV.fromSpec z ∈ V)
  exact chart_after_base_change _ _ hseq u hU.fromSpec hu e r hV.fromSpec
    (IsOpenImmersion.lift _ _ hsub) (IsOpenImmersion.lift_fac _ _ _)

end DKInequality.ProjectiveGeneration
