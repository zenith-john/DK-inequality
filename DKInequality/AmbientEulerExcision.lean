module

public import DKInequality.SheafEuler

/-!
# Excision for the ambient Euler pairing

For a pair of sheaves on a closed subscheme, all the shifted Hom spaces of
their direct images are unchanged on restriction to an open neighbourhood.
Computing them on a common open subscheme compares the Euler pairings in
two different ambient varieties.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace CoherentDerived

variable {X U T : Scheme.{0}} {K : Type} [Field K]
    (x : X ⟶ Spec (.of K)) (i : T ⟶ X) [IsClosedImmersion i]
    (u : U ⟶ X) [IsOpenImmersion u] (k : T ⟶ U) (hu : k ≫ u = i)

include hu in
/-- Ext between two direct images can be computed in any open neighbourhood
of the image of the closed immersion. -/
theorem ext_pushforward_excision [HasExt.{1} X.Modules] [HasExt.{1} U.Modules]
    (E F : T.Modules) (d : ℕ) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear (u ≫ x)
    Nonempty (Ext.{1} ((pushforward i).obj E) ((pushforward i).obj F) d ≃ₗ[K]
      Ext.{1} ((pushforward k).obj E) ((pushforward k).obj F) d) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (u ≫ x)
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : u.opensRange ⊔ V = ⊤ := by
    apply top_unique
    intro z _
    by_cases hz : z ∈ Set.range i
    · obtain ⟨t, rfl⟩ := hz
      exact Or.inl ⟨k t, congrArg (fun f : T ⟶ X ↦ f t) hu⟩
    · exact Or.inr hz
  have hE (W : X.Opens) (hw : W ≤ V) : Subsingleton Γ((pushforward i).obj E, W) := by
    have he : i ⁻¹ᵁ W = ⊥ := le_bot_iff.mp fun t ht ↦
      False.elim ((hw ht : i t ∉ Set.range i) ⟨t, rfl⟩)
    change Subsingleton Γ(E, i ⁻¹ᵁ W)
    rw [he]
    exact Module.subsingleton Γ(T, ⊥) _
  obtain ⟨e⟩ := nonempty_ext_restrict_linearEquiv u V _ hE x hV ((pushforward i).obj F) d
  exact ⟨e.trans ((extFirstIso K (restrictClosedIso u i k hu E).symm _ d).trans
    ((linearExtFunctorObj K ((pushforward k).obj E) d).mapIso
      (restrictClosedIso u i k hu F)).toLinearEquiv)⟩

variable [HasDerivedCategory X.Modules] [HasDerivedCategory U.Modules]

local instance (Z : Scheme.{0}) : HasExt.{1} Z.Modules := HasExt.standard Z.Modules

private theorem negative_single_hom (M N : X.Modules) (d : ℤ) (hd : d < 0) :
    Subsingleton ((singleFunctor X.Modules 0).obj M ⟶ ((singleFunctor X.Modules 0).obj N)⟦d⟧) := by
  have : (((singleFunctor X.Modules 0).obj N)⟦d⟧).IsGE (-d) :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 d (-d) (by omega)
  exact subsingleton_of_forall_eq 0 fun f ↦ DerivedCategory.TStructure.t.zero f 0 (-d) (by omega)

local notation "A" => pushforward i ⋙ singleFunctor X.Modules 0
local notation "B" => pushforward k ⋙ singleFunctor U.Modules 0

include hu in
/-- The comparison in every integral degree, including negative shifts. -/
theorem shiftedHom_pushforward_excision (E F : T.Modules) (d : ℤ) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear (u ≫ x)
    Nonempty (((A).obj E ⟶ ((A).obj F)⟦d⟧) ≃ₗ[K] ((B).obj E ⟶ ((B).obj F)⟦d⟧)) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (u ≫ x)
  by_cases hd : d < 0
  · have : Subsingleton ((A).obj E ⟶ ((A).obj F)⟦d⟧) := negative_single_hom _ _ d hd
    have : Subsingleton ((B).obj E ⟶ ((B).obj F)⟦d⟧) := negative_single_hom _ _ d hd
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  lift d to ℕ using le_of_not_gt hd
  obtain ⟨e⟩ := ext_pushforward_excision x i u k hu E F d
  exact ⟨(Ext.homLinearEquiv (R := K) (X := (pushforward i).obj E)
    (Y := (pushforward i).obj F) (n := d)).symm.trans
      (e.trans (Ext.homLinearEquiv (R := K) (X := (pushforward k).obj E)
        (Y := (pushforward k).obj F) (n := d)))⟩

include hu in
/-- The given structure map on the open neighbourhood fixes the scalar action
used to compute the right hand side. -/
theorem homEuler_pushforward_excision (w : U ⟶ Spec (.of K)) (hw : u ≫ x = w)
    (E F : T.Modules) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear w
    homEuler K ((A).obj E) ((A).obj F) = homEuler K ((B).obj E) ((B).obj F) := by
  subst w
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (u ≫ x)
  unfold homEuler
  congr 1
  funext d
  rw [(shiftedHom_pushforward_excision x i u k hu E F d).some.finrank_eq]

end CoherentDerived

local instance excisionDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

/-- The ambient Euler pairing only depends on a neighbourhood of the given
closed subscheme over the ground field. -/
theorem ambientEuler_excision {n n' : ℕ} (X : SmoothProjectiveComplex n)
    (Y : SmoothProjectiveComplex n') {T U : Scheme.{0}}
    (i : T ⟶ X.scheme) (j : T ⟶ Y.scheme) [IsClosedImmersion i] [IsClosedImmersion j]
    (u : U ⟶ X.scheme) (v : U ⟶ Y.scheme) [IsOpenImmersion u] [IsOpenImmersion v]
    (k : T ⟶ U) [IsClosedImmersion k] (hu : k ≫ u = i) (hv : k ≫ v = j)
    (he : u ≫ X.toBase = v ≫ Y.toBase) (E F : T.Modules) :
    ambientEuler X i E F = ambientEuler Y j E F :=
  (CoherentDerived.homEuler_pushforward_excision X.toBase i u k hu _ he E F).trans
    (CoherentDerived.homEuler_pushforward_excision Y.toBase j v k hv _ rfl E F).symm

end DKInequality