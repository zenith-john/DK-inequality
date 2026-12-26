module

public import DKInequality.ThreefoldNegativePowersVariation

/-! Joint injectivity for a finite spanning system of variations, on top
cohomology of the ideal powers and on the successive infinitesimal layers. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData

@[expose] public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

section
variable {X : Scheme.{0}} {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)

theorem multiply_add (m : ℕ) (φ ψ : I.sheaf ⟶ 𝟙_ X.Modules) :
    multiply hI m (φ+ψ) = multiply hI m φ + multiply hI m ψ := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [← cancel_epi (productIso hI m).hom, Preadditive.comp_add, productIso_multiply,
    productIso_multiply, productIso_multiply, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp]

theorem multiply_post (m : ℕ) (φ : I.sheaf ⟶ 𝟙_ X.Modules)
    (g : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    multiply hI m (φ ≫ g) = multiply hI m φ ≫
      ((λ_ _).inv ≫ (tensorRight (I ^ m).sheaf).map g ≫ (λ_ _).hom) := by
  simp [multiply]

end

local notation "A" => threefoldAbelianBase.toScheme
local notation "L" => threefoldSurfaceLine
variable (σ : LineSection L) (hσ : σ ≠ 0)
local notation "I" => (threefoldSurfaceInclusion σ).ker
local notation "hI" => surfaceCartier σ hσ
local instance : (A).Over (Spec (.of ℂ)) := abelianVarietyOver threefoldAbelianBase

/-- Applying a varying multiplication to a fixed cohomology class is additive. -/
def variationAction (m : ℕ) (z : Cohomology ((I) ^ (m+1)).sheaf 3) :
    Γ((L).obj, ⊤) →+ Cohomology ((I) ^ m).sheaf 3 := by
  let f := fun s ↦ cohomologyMap (multiply (hI) m (variation σ hσ s)) 3 z
  have ha (s t) : f (s+t) = f s + f t := by
    unfold f
    rw [variation_add, multiply_add]
    have h := ConcreteCategory.congr_hom ((cohomologyFunctor (A) 3).map_add
      (f := multiply (hI) m (variation σ hσ s)) (g := multiply (hI) m (variation σ hσ t))) z
    rw [cohomologyFunctor_map, cohomologyFunctor_map, cohomologyFunctor_map] at h
    exact h
  exact ⟨⟨f, by simpa using (ha 0 0).symm⟩, ha⟩

variable {T : Type} [Fintype T] (s : T → Γ((L).obj, ⊤))
  (hs : ∀ w, ∃ c : T → ℂ, ∑ t, c t • s t = w)

include hs in
/-- Joint detection by the prescribed spanning family on H³(I^(m+1)), m > 0. -/
theorem multiply_injective (m : ℕ) (hm : 0 < m)
    (z : Cohomology ((I) ^ (m+1)).sheaf 3)
    (hz : ∀ t, cohomologyMap (multiply (hI) m (variation σ hσ (s t))) 3 z = 0) :
    z = 0 := by
  have hc (n : ℕ) :
      LineBundleClass.mk (TauCeti.isEffectiveCartier_pow (hI) n).toInvertibleSheaf =
        (LineBundleClass.mk threefoldHyperplane ^ (3*n))⁻¹ := by
    rw [LineBundleClass.mk_toInvertibleSheaf_pow (hI), surfaceCartier_class σ hσ, inv_pow, pow_mul]
  have hj := cube_step m hm _ _ (hc (m+1)) (hc m)
  rw [(TauCeti.isEffectiveCartier_pow (hI) (m+1)).toInvertibleSheaf_obj,
    (TauCeti.isEffectiveCartier_pow (hI) m).toInvertibleSheaf_obj] at hj
  refine hj z fun f ↦ ?_
  obtain ⟨φ, rfl⟩ := multiply_surjective (hI) m f
  obtain ⟨w, rfl⟩ := variation_surjective σ hσ φ
  obtain ⟨c, rfl⟩ := hs w
  change variationAction σ hσ m z (∑ t, c t • s t) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t _
  change cohomologyMap (multiply (hI) m (variation σ hσ (c t • s t))) 3 z = 0
  rw [variation_smul, multiply_post, cohomology_comp, hz, map_zero]

include hs in
/-- On H² of the associated graded pieces the same family jointly detects
classes, including the first step from I/I² to the structure sheaf of the surface. -/
theorem onPiece_injective (m : ℕ) (z : Cohomology (piece (I) (m+1)) 2)
    (hz : ∀ t, cohomologyMap (onPiece (hI) m (variation σ hσ (s t))) 2 z = 0) :
    z = 0 := by
  have hd : cohomologyδ (pieceSequence_exact (I) (m+1)) 2 3 rfl z = 0 := by
    apply multiply_injective σ hσ s hs (m+1) (by omega)
    intro t
    have ht := cohomologyδ_naturality (pieceSequence_exact (I) (m+1))
      (pieceSequence_exact (I) m) (pieceMap (hI) m (variation σ hσ (s t))) 2 3 rfl z
    exact ht.trans ((congrArg _ (hz t)).trans (map_zero _))
  obtain ⟨y, rfl⟩ :=
    (exact_cohomologyMap_cohomologyδ (pieceSequence_exact (I) (m+1)) 2 3 rfl z).mp hd
  have : Subsingleton (Cohomology (pieceSequence (I) (m+1)).X₂ 2) :=
    threefoldSurface_ideal_power_vanishing σ hσ (m+1) (by omega) 2 (by decide)
  rw [Subsingleton.elim y 0, map_zero]

/-- The piece maps are characterized by their composites with the quotient. -/
@[reassoc (attr := simp)]
theorem quotient_onPiece {X : Scheme.{0}} {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (m : ℕ) (φ : J.sheaf ⟶ 𝟙_ X.Modules) :
    cokernel.π (inclusion J (m+1)) ≫ onPiece hJ m φ =
      multiply hJ m φ ≫ cokernel.π (inclusion J m) := by
  simp [onPiece, cokernel.map]

/-- A variation by the original equation acts trivially on successive quotients. -/
theorem onPiece_equation (m : ℕ) :
    onPiece (hI) m (variation σ hσ ((L).obj.unitHomEquivTop σ)) = 0 := by
  rw [← cancel_epi (cokernel.π (inclusion (I) (m+1))), quotient_onPiece,
    variation_equation, multiply_inclusion, cokernel.condition, comp_zero]

theorem piece_quasicoherent {X : Scheme.{0}} (J : X.IdealSheafData) (m : ℕ) :
    (piece J m).IsQuasicoherent := isQuasicoherent_cokernel (inclusion J m)

include hσ in
/-- The positive layers have no cohomology below degree two. -/
theorem piece_vanishing (m : ℕ) (hm : 0 < m) (j : ℕ) (hj : j < 2) :
    Subsingleton (Cohomology (piece (I) m) j) := by
  have : Subsingleton (Cohomology (pieceSequence (I) m).X₂ j) :=
    threefoldSurface_ideal_power_vanishing σ hσ m hm j (by omega)
  have : Subsingleton (Cohomology (pieceSequence (I) m).X₁ (j+1)) :=
    threefoldSurface_ideal_power_vanishing σ hσ (m+1) (by omega) (j+1) (by omega)
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨x, rfl⟩ :=
    (exact_cohomologyMap_cohomologyδ (pieceSequence_exact (I) m) j (j+1) rfl z).mp
      (Subsingleton.elim _ _)
  rw [Subsingleton.elim x 0, map_zero]

end DKInequality.ThreefoldNegativePowers
