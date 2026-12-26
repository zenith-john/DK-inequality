module

public import DKInequality.ThreefoldProjEulerCharts
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import Mathlib.Algebra.Category.Grp.EpiMono

/-! Transport computations of twists along a graded ring isomorphism.
On sections the isomorphism respects the comparison from homogeneous forms. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.ProjectiveTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {A B σ τ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : Function.RightInverse g f)
  (hgf : Function.LeftInverse g f)

private theorem split_of_comp {C : Type*} [Category* C] {X Y Z : C}
    (u : X ⟶ Y) (v : Y ⟶ Z) (h : IsIso (u ≫ v)) : IsSplitMono u := by
  refine IsSplitMono.mk' ⟨v ≫ inv (u ≫ v), ?_⟩
  rw [← Category.assoc, IsIso.hom_inv_id]

private theorem iso_id (φ : 𝒜 →+*ᵍ 𝒜)
    (hφ : irrelevant 𝒜 ≤ (irrelevant 𝒜).map φ) (he : φ = GradedRingHom.id 𝒜) (m : ℤ) :
    IsIso (Proj.twistingSheafMap φ hφ m) := by
  subst φ
  let w := (pushforwardCongr (Proj.map_id (𝒜 := 𝒜))).hom.app (Proj.twistingSheaf 𝒜 m) ≫
    (pushforwardId (Proj 𝒜)).hom.app (Proj.twistingSheaf 𝒜 m)
  have : IsIso (Proj.twistingSheafMap (GradedRingHom.id 𝒜) hφ m ≫ w) := by
    rw [show Proj.twistingSheafMap (GradedRingHom.id 𝒜) hφ m ≫ w = 𝟙 _ from
      Proj.twistingSheafMap_id m]
    infer_instance
  exact IsIso.of_isIso_comp_right _ w

include hfg hgf

omit hfg in
theorem split_map (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) (m : ℤ) :
    IsSplitMono (Proj.twistingSheafMap f hf m) := by
  have hg := irrelevant_le_map_of_surjective g hgf.surjective
  have := iso_id (g.comp f) (irrelevant_le_map_comp hf hg) (GradedRingHom.ext hgf) m
  apply split_of_comp _ ((pushforward (Proj.map f hf)).map (Proj.twistingSheafMap g hg m) ≫
    (pushforwardComp (Proj.map g hg) (Proj.map f hf)).hom.app (Proj.twistingSheaf 𝒜 m))
  rw [← Proj.twistingSheafMap_comp]
  infer_instance

theorem vanishing_of_graded_iso (m : ℤ) (q : ℕ)
    (h : Subsingleton (Cohomology (Proj.twistingSheaf ℬ m) q)) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q) := by
  have hf := irrelevant_le_map_of_surjective f hfg.surjective
  have : IsIso (Proj.map f hf) := by
    rw [← Proj.mapIso_hom f g hfg hgf]
    infer_instance
  let e := cohomologyPushforwardIso (Proj.map f hf) (Proj.twistingSheaf ℬ m) q
  have := split_map f g hgf hf m
  let u := (cohomologyFunctor (Proj 𝒜) q).map (Proj.twistingSheafMap f hf m)
  have hu : IsSplitMono u := inferInstanceAs
    (IsSplitMono ((cohomologyFunctor (Proj 𝒜) q).map (Proj.twistingSheafMap f hf m)))
  have hi : Function.Injective u := (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  exact @Function.Injective.subsingleton _ _ _ hi
    (@Function.Injective.subsingleton _ _ _ e.addCommGroupIsoToAddEquiv.injective h)

theorem bijective_of_graded_iso (n : ℕ)
    (h : Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (n : ℤ) = n) ⊤)) :
    Function.Bijective (Proj.toTwistingSheaf 𝒜 (rfl : (n : ℤ) = n) ⊤) := by
  have hf := irrelevant_le_map_of_surjective f hfg.surjective
  have := split_map f g hgf hf n
  let u := (Proj.twistingSheafMap f hf n).app ⊤
  have hu : Function.Injective u := by
    let H := sectionsFunctor (⊤ : (Proj 𝒜).Opens)
    have hm : Mono (H.map (Proj.twistingSheafMap f hf n)) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp hm
  let d : 𝒜 n → ℬ n := fun a ↦ ⟨f a, Graded.map_mem f a.property⟩
  have hd : Function.Bijective d := by
    exact ⟨fun _ _ he ↦ Subtype.ext (hgf.injective (congrArg Subtype.val he)),
      fun b ↦ ⟨⟨g b, Graded.map_mem g b.property⟩, Subtype.ext (hfg b)⟩⟩
  have e : (fun a ↦ u (Proj.toTwistingSheaf 𝒜 (rfl : (n : ℤ) = n) ⊤ a)) =
      (fun a ↦ Proj.toTwistingSheaf ℬ (rfl : (n : ℤ) = n) ⊤ (d a)) :=
    funext fun a ↦ Proj.twistingSheafMap_app_toTwistingSheaf f hf ⊤ rfl a
  have hb : Function.Bijective (u ∘ Proj.toTwistingSheaf 𝒜 (rfl : (n : ℤ) = n) ⊤) := by
    rw [show u ∘ Proj.toTwistingSheaf 𝒜 (rfl : (n : ℤ) = n) ⊤ =
      Proj.toTwistingSheaf ℬ (rfl : (n : ℤ) = n) ⊤ ∘ d from e]
    exact h.comp hd
  exact ⟨hb.1.of_comp, fun x ↦ by
    obtain ⟨a,ha⟩ := hb.2 (u x)
    exact ⟨a, hu ha⟩⟩

end DKInequality.ProjectiveTwist