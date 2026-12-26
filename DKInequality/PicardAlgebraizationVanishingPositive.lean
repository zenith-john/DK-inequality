module

public import DKInequality.PicardAlgebraizationVanishingBase

/-! Descending induction on the cohomological degree gives Serre vanishing
for all coherent sheaves on the surface with the given polarization. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFiniteness

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]

private theorem free_sum_vanish (J : Type) [Fintype J] (M : X.Modules)
    (j : ℕ) (h : Subsingleton (Cohomology M j)) :
    Subsingleton (Cohomology ((SheafOfModules.free J : X.Modules) ⊗ M) j) := by
  refine vanish_iso (freeSumIso J M) j ?_
  exact (cohomologyBiproductLinearEquiv ℂ (fun _ : J ↦ M) j).injective.subsingleton

variable [IsLocallyNoetherian X] [QuasiSeparatedSpace X] (H : InvertibleSheaf X)
    (hH : (LineBundleClass.mk H).IsAmple)
    (hpos : ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 0 < j → ∀ M : InvertibleSheaf X,
      LineBundleClass.mk M = LineBundleClass.mk H ^ n → Subsingleton (Cohomology M.obj j))

include hH hpos in
/-- Dimension shifting allows the threshold to depend on the coherent sheaf and degree. -/
theorem eventually_positive (F : X.Modules) [F.IsFinitePresentation] (j : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : InvertibleSheaf X, LineBundleClass.mk M = LineBundleClass.mk H ^ n →
      Subsingleton (Cohomology (M.obj ⊗ F) j) := by
  have := hH.compactSpace
  obtain ⟨d,hd⟩ := exists_subsingleton_cohomology X
  obtain ⟨N₀,h₀⟩ := hpos
  suffices aux : ∀ r : ℕ, ∀ (G : X.Modules) [G.IsFinitePresentation] (l : ℕ),
      0 < l → d ≤ l + r → ∃ N : ℕ, ∀ n ≥ N, ∀ M : InvertibleSheaf X,
        LineBundleClass.mk M = LineBundleClass.mk H ^ n →
          Subsingleton (Cohomology (M.obj ⊗ G) l) from aux d F j hj (by omega)
  intro r
  induction r with
  | zero =>
    intro G hG l _ hl
    have : G.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation G
    exact ⟨0, fun _ _ M _ ↦ hd (M.obj ⊗ G) l hl⟩
  | succ r ih =>
    intro G hG l hl hd'
    have : G.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation G
    obtain ⟨m,J,hJ,p,hp,hP⟩ := presentation H hH G
    let P := (SheafOfModules.free J : X.Modules) ⊗ (rightPow H m).dual.obj
    have : P.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation P
    have : (kernel p).IsFinitePresentation := isFinitePresentation_kernel (M := P) p
    obtain ⟨N,hN⟩ := ih (kernel p) (l+1) (by omega) (by omega)
    refine ⟨max N (m+N₀), fun n hn M hM ↦ ?_⟩
    let S := ShortComplex.mk _ _ (kernel.condition p)
    have hs : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
    have ht := shortExact_map_tensorLeft M.obj hs
    refine subsingleton_cohomology_X₃ ht l (l+1) rfl ?_ (hN n (by omega) M hM)
    let L := (rightPow H m).dual
    have ha : LineBundleClass.mk (M.tensorProduct L) = LineBundleClass.mk H ^ (n-m) := by
      rw [LineBundleClass.mk_tensorProduct, hM, ← LineBundleClass.inv_mk,
        rightPow_class, pow_sub _ (show m ≤ n by omega)]
    let U := (SheafOfModules.free J : X.Modules)
    let e : M.obj ⊗ (U ⊗ L.obj) ≅ U ⊗ (M.tensorProduct L).obj :=
      (α_ _ _ _).symm ≪≫ (tensorRight _).mapIso (β_ _ _) ≪≫ α_ _ _ _ ≪≫
        (tensorLeft U).mapIso (M.tensorProductObjIso L).symm
    exact vanish_iso e l (free_sum_vanish J _ l (h₀ (n-m) (by omega) l hl _ ha))

end

variable (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
local notation "S" => threefoldSurface σ
local notation "H" => surfaceHyperplane σ

include hσ in
theorem positive_tail (L : InvertibleSheaf (S)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : InvertibleSheaf (S),
      LineBundleClass.mk M = LineBundleClass.mk L * LineBundleClass.mk (H) ^ n →
        Subsingleton (Cohomology M.obj 1) := by
  let _ : (S).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩
  have : IsLocallyNoetherian (S) :=
    LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  have : (S).IsSeparated := Scheme.IsSeparated.of_isSeparated (threefoldSurfaceToComplex σ)
  obtain ⟨N,hN⟩ := eventually_positive (H) (surfaceHyperplane_ample σ)
    (surface_positive σ hσ) L.obj 1 one_pos
  refine ⟨N, fun n hn M hM ↦ ?_⟩
  let K := (H).tensorPow n
  have he : LineBundleClass.mk M = LineBundleClass.mk (K.tensorProduct L) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorPow, hM, mul_comm]
  exact vanish_class he _ (vanish_iso (K.tensorProductObjIso L) _ (hN n hn K
    (LineBundleClass.mk_tensorPow _ _)))

end DKInequality.PicardAlgebraization
