module

public import DKInequality.FourfoldBundleProduct
public import DKInequality.ThreefoldSectionVanishing
public import DKInequality.ThreefoldProjectiveFiniteness
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra

/-! The cohomological Euler homomorphism on the Grothendieck group of vector bundles. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Scheme.{0}} (k : Type) [Field k] [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k]

/-- Positive dimension ensures that the ambient projective space of an embedding
has at least two homogeneous coordinates. This also gives finiteness in degree zero. -/
theorem finite_projective_of_positive_dimension (hd : 0 < topologicalKrullDim X)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) :
    Module.Finite k (Cohomology M n) := by
  obtain ⟨V, _, _, _, f, hf, hfk⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  have h := f.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have hd' := TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_add_one_le_finrank V k
  have hr : 1 < Module.finrank k V := by
    have hp : (1 : WithBot ℕ∞) < Module.finrank k V := by
      refine lt_of_lt_of_le ?_ hd'
      have ht : (1 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
        by_contra! hz
        exact hd.not_ge (ENat.WithBot.lt_add_one_iff (m := 0).mp (by simpa using hz))
      exact lt_of_lt_of_le (show (1 : WithBot ℕ∞) < 1 + 1 by norm_num)
        (add_le_add_left (ht.trans h) _)
    exact_mod_cast hp
  have : Nontrivial (Fin (Module.finrank k V)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have : IsLocallyNoetherian (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V)) :=
    LocallyOfFiniteType.isLocallyNoetherian (TauCeti.SymmetricAlgebra.projToSpec k V)
  exact (f.moduleFinite_cohomology_pushforward_iff k M n).mp
    (ProjectiveFiniteness.finite_projectiveSpace k V (Module.finBasis k V) ((pushforward f).obj M) n)

variable [Infinite k] [Nonempty X]

def bundleEulerInvariant (n : ℕ) (hd : 0 < topologicalKrullDim X)
    (hn : topologicalKrullDim X < n) :
    PresentedK0.AdditiveInvariant (bundleRelations X) ℤ := by
  let χ := fun E : FiniteLocallyFreeSheaf X ↦ eulerCharBelow k X E.obj n
  have hi : ∀ ⦃A B : FiniteLocallyFreeSheaf X⦄, (A ≅ B) → χ A = χ B :=
    fun _ _ e ↦ eulerCharBelow_congr k ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e) n
  refine ⟨χ, hi, ?_⟩
  rintro _ ⟨A,B,C,S,h,⟨a⟩,⟨b⟩,⟨c⟩,rfl⟩
  have : IsProper (X ↘ Spec (.of k)) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  have hfp {M : X.Modules} {E : FiniteLocallyFreeSheaf X} (e : M ≅ E.obj) :
      M.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm E.property.2
  have := hfp a
  have := hfp b
  have hs := eulerCharBelow_eq_add k h n
    (fun i _ _ ↦ finite_projective_of_positive_dimension k hd S.X₁ i)
    (fun i _ ↦ finite_projective_of_positive_dimension k hd S.X₂ i)
    (projective_cohomology_vanish k S.X₁ n hn)
  rw [eulerCharBelow_congr k a, eulerCharBelow_congr k b, eulerCharBelow_congr k c] at hs
  simp only [map_sub, freeLift_freeOf.{1} hi, χ, hs, add_sub_cancel_left, sub_self]

def bundleEuler (n : ℕ) (hd : 0 < topologicalKrullDim X) (hn : topologicalKrullDim X < n) :
    BundleK₀ X →+ ℤ :=
  PresentedK0.lift (bundleEulerInvariant k n hd hn)

theorem bundleEuler_class (n : ℕ) (hd : 0 < topologicalKrullDim X) (hn : topologicalKrullDim X < n)
    (E : FiniteLocallyFreeSheaf X) :
    bundleEuler k n hd hn (bundleClass E) = eulerCharBelow k X E.obj n :=
  PresentedK0.lift_of _ _

end DKInequality
