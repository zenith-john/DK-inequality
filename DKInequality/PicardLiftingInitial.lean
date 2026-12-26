module

public import DKInequality.PicardLiftingPullback
public import DKInequality.PicardLiftingRefinement

/-! Starting with a line bundle on a closed subscheme, choose lifts of
its transition functions and identify all the resulting lifts on thicker
closed subschemes by restriction. -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.PicardLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X D E : Scheme.{0}} {J : Type} {U : J → X.Opens}
    (p : D ⟶ X) [IsClosedImmersion p] {L : InvertibleSheaf D}

omit [IsClosedImmersion p] in
theorem entries_res (b : Frames L (inverseCover p U)) (g : Functions U 1)
    (hg : ∀ a, p.app _ (g a) =
      b.changes.g (a 0) (a 1) _ (p.preimage_mono (meet_le U a 0)) (p.preimage_mono (meet_le U a 1)))
    (a : Fin 2 → J) {W : D.Opens} (h : W ≤ p ⁻¹ᵁ meet U a) :
    p.appLE _ _ h (g a) = b.changes.g (a 0) (a 1) W
      (h.trans (p.preimage_mono (meet_le U a 0))) (h.trans (p.preimage_mono (meet_le U a 1))) := by
  rw [Scheme.Hom.appLE,ConcreteCategory.comp_apply,hg]
  exact b.changes.res _ _ _ W _ _ h

theorem initial_transitions [X.IsSeparated] (hu : ∀ i, IsAffineOpen (U i))
    (b : Frames L (inverseCover p U)) :
    ∃ t : Transitions U p.ker 1, Represents p t.g L := by
  let hi (a : Fin 2 → J) (i : Fin 2) := p.preimage_mono (meet_le U a i)
  choose g hg using fun a : Fin 2 → J ↦ p.app_surjective _ (meet_affine hu a)
    (b.changes.g (a 0) (a 1) _ (hi a 0) (hi a 1))
  choose inv hinv using fun a : Fin 2 → J ↦ p.app_surjective _ (meet_affine hu a)
    (b.changes.g (a 1) (a 0) _ (hi a 1) (hi a 0))
  refine ⟨⟨g,inv,?_,?_⟩,b,fun i j W hi hj ↦
    (entries_res p b g hg ![i,j] (le_pair p hi hj)).symm⟩
  · intro a
    rw [pow_one, Scheme.Hom.mem_ker_sections_iff,map_sub,map_one,map_mul,hg,hinv,
      ChangeOfBasis.comp,ChangeOfBasis.diag,sub_self]
  · intro a
    rw [pow_one,Scheme.Hom.mem_ker_sections_iff,map_sub,map_mul,sub_eq_zero,
      p.app_eq_appLE,app_drop,app_drop,app_drop,entries_res p b g hg,
      entries_res p b g hg,entries_res p b g hg]
    exact b.changes.comp (a 0) (a 1) (a 2) _ _ _ _

theorem transitions_of_frame [X.IsSeparated] (hu : ∀ i, IsAffineOpen (U i))
    (b : Frames L (inverseCover p U)) (h : CanLift U p.ker) (n : ℕ) (hn : 0 < n) :
    ∃ t : Transitions U p.ker n, Represents p t.g L := by
  induction n, hn using Nat.le_induction with
  | base => exact initial_transitions p hu b
  | succ m hm ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu'⟩ := h m hm t
    refine ⟨u,ht.congr p (fun a ↦ ?_)⟩
    have he := hu' a
    rw [sections_power p.ker _ (meet_affine hu a)] at he
    rw [← neg_sub]
    exact (p.ker.sections _).neg_mem (Ideal.pow_le_self (Nat.ne_of_gt hm) he)

theorem lift_class_of_frames [X.IsSeparated] (hu : ∀ i, IsAffineOpen (U i))
    (hc : ⨆ i, U i = ⊤) (b : Frames L (inverseCover p U)) (h : CanLift U p.ker)
    (n : ℕ) (hn : 0 < n) (i : E ⟶ X) [IsClosedImmersion i] (hi : i.ker = p.ker ^ n)
    (q : D ⟶ E) [IsClosedImmersion q] (hq : q ≫ i = p) :
    ∃ M : InvertibleSheaf E, LineBundleClass.pullback q (LineBundleClass.mk M) =
      LineBundleClass.mk L := by
  obtain ⟨t,ht⟩ := transitions_of_frame p hu b h n hn
  obtain ⟨M,hM⟩ := t.realize i hi hc
  have hm := hM.pullback i q hu
  rw [hq] at hm
  refine ⟨M,?_⟩
  rw [LineBundleClass.pullback_mk]
  exact hm.unique p hc ht

end DKInequality.PicardLifting
