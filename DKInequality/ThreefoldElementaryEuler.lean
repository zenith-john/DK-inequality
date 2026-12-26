module

public import DKInequality.ThreefoldExceptionalDegree
public import DKInequality.ThreefoldFirstResolutionGeometry
public import DKInequality.ThreefoldDerivedResolution
public import DKInequality.BundleEuler
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-! The elementary transform sequence on the blown-up surface and its Euler sum. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open scoped nonZeroDivisors

public section
noncomputable section
namespace DKInequality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Row

variable {X : Scheme.{u}} {M N : X.Modules} {f : M ⟶ N} {U : X.Opens}

/-- The elementary quotient is surjective on each normalized chart. -/
theorem ElementaryKernelChart.surjective (c : ElementaryKernelChart f U) :
    Function.Surjective (f.app U) := by
  intro y
  obtain ⟨z, hz⟩ := elementaryQuotient_surjective c.t c.a (c.quotientEquiv y)
  refine ⟨c.domainEquiv.symm z, c.quotientEquiv.injective ?_⟩
  have h := LinearMap.congr_fun c.row (c.domainEquiv.symm z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  exact h.trans ((congrArg (elementaryQuotient c.t c.a)
    (c.domainEquiv.apply_symm_apply z)).trans hz)

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p) (L : InvertibleSheaf (threefoldExceptional o))
  (a b : Γ(L.obj, ⊤))

/-- The row of two sections in the elementary transformation is an epimorphism
of sheaves as soon as the pair has no common zero on the exceptional curve. -/
theorem threefoldExceptionalSectionRow_epi
    (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :
    Epi (threefoldExceptionalSectionRow o L a b) := by
  let B := threefoldBlownUpBase o
  let E := threefoldExceptional o
  let i := threefoldExceptionalι o
  let I := threefoldExceptionalIdeal o
  let r := threefoldExceptionalSectionRow o L a b
  have : Sheaf.IsLocallySurjective ((toSheaf B).map r) := by
    constructor
    intro W s x hx
    let P := L.obj.nonvanishingLocus a
    let Q := L.obj.nonvanishingLocus b
    have hn : ∃ T : B.Opens, x ∈ T ∧ (i ⁻¹ᵁ T ≤ P ∨ i ⁻¹ᵁ T ≤ Q) := by
      by_cases h : x ∈ Set.range i
      · obtain ⟨z, rfl⟩ := h
        obtain ⟨V, hz, hV⟩ : ∃ V : E.Opens, z ∈ V ∧ (V ≤ P ∨ V ≤ Q) := by
          rcases TopologicalSpace.Opens.mem_sup.mp (show z ∈ P ⊔ Q from
            hab.ge (Set.mem_univ z)) with hz | hz
          · exact ⟨P, hz, Or.inl le_rfl⟩
          · exact ⟨Q, hz, Or.inr le_rfl⟩
        obtain ⟨T, hT, hTV⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
        let T' : B.Opens := ⟨T, hT⟩
        have e : i ⁻¹ᵁ T' = V := TopologicalSpace.Opens.ext hTV
        exact ⟨T', (show z ∈ i ⁻¹ᵁ T' from e.symm ▸ hz), by rw [e]; exact hV⟩
      · have hi : Set.range i = (I.support : Set B) := I.range_subschemeι
        refine ⟨I.support.compl, show x ∉ (I.support : Set B) by rwa [← hi],
          Or.inl fun y hy ↦ ?_⟩
        exact False.elim (hy (hi ▸ Set.mem_range_self y))
    obtain ⟨T, hxT, hT⟩ := hn
    obtain ⟨V, hV, hxV, t, ht, hI⟩ :=
      (threefoldExceptionalIdeal_isEffectiveCartier o).exists_eq_span_singleton_le
        (W ⊓ T) (show x ∈ W ⊓ T from ⟨hx, hxT⟩)
    have ht' : t ∈ Γ(B, V.val)⁰ :=
      isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp ht)
    have hp : i ⁻¹ᵁ V.val ≤ i ⁻¹ᵁ T := Set.preimage_mono (hV.trans inf_le_right)
    let c := threefoldKernelChartOfNonvanishing o L a b V t ht' hI
      (hT.imp (hp.trans ·) (hp.trans ·))
    let j := homOfLE (hV.trans inf_le_left)
    exact ⟨V.val, j, c.surjective ((threefoldExceptionalQuotient o L).presheaf.map j.op s), hxV⟩
  exact (toSheaf B).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Exactness of `0 → V → 𝒪² → i_*L → 0` for the actual kernel defining the target. -/
theorem threefoldElementaryKernel_shortExact
    (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :
    (ShortComplex.mk _ _ (kernel.condition (threefoldExceptionalSectionRow o L a b))).ShortExact := by
  have := threefoldExceptionalSectionRow_epi o L a b hab
  exact { exact := ShortComplex.exact_kernel _ }

end Row

variable {k : Type} [Field k] {S : Scheme.{0}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p)

local notation "B" => threefoldBlownUpBase o
local notation "E" => threefoldExceptional o
local notation "g" => threefoldBaseBlowupMap o
local notation "i" => threefoldExceptionalι o
/-- The structure sheaf of the blown-up surface. -/
abbrev threefoldBaseStructure : (B).Modules := SheafOfModules.unit (threefoldBlownUpBase o).ringCatSheaf
local notation "O" => threefoldBaseStructure o
local notation "π" => threefoldExceptionalProjection o
local notation "SpecK" => Spec (CommRingCat.of k)

/-- Euler sum through degree two on the blown-up surface. -/
@[expose] def threefoldBaseEuler (M : (B).Modules) : ℤ :=
  letI : (B).Over SpecK := ⟨g ≫ p⟩
  eulerCharBelow k (B) M 3

variable [SmoothOfRelativeDimension 2 p] [IsIntegral S]

/-- The third term in the elementary transformation has Euler characteristic
`m + 1`, also when viewed on the surface. -/
theorem threefoldExceptionalQuotient_euler (m : ℕ) :
    threefoldBaseEuler o (threefoldExceptionalQuotient o (threefoldExceptionalTwist o m)) =
      (m : ℤ) + 1 := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  let _ : (E).Over SpecK := ⟨π⟩
  have : (i).IsOver SpecK := by
    constructor
    change (i) ≫ (g) ≫ p = π
    rw [← threefoldExceptionalFiberIso_hom_fst, Category.assoc, pullback.condition_assoc,
      show o.left ≫ p = 𝟙 _ from o.w, Category.comp_id]
  obtain ⟨e, he, _⟩ := threefoldExceptional_projectiveLine_conormal o
  have : IsNoetherian (E) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
    (e.inv ≫ (projectiveLine k ↘ SpecK))
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := hid ▸ inferInstance
  have hs : IsPullback e.hom (projectiveLine k ↘ SpecK) (π)
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    .of_horiz_isIso ⟨by rw [hid, Category.comp_id]; exact he⟩
  let M := (threefoldExceptionalTwist o m).obj
  let _ := (threefoldExceptionalTwist o m).property
  have hz : Module.finrank k (Cohomology M 2) = 0 := by
    rw [← finrank_cohomology_pullback_eq_of_isPullback (k := k) (K := k) hs M 2]
    have := (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le
      ((Scheme.Modules.pullback e.hom).obj M) 2 (by decide)
    exact Module.finrank_zero_of_subsingleton
  change eulerCharBelow k (B) ((pushforward (i)).obj M) (2 + 1) = _
  rw [Scheme.Hom.eulerCharBelow_pushforward, eulerCharBelow_succ, hz, threefoldExceptionalTwist_euler]
  simp

section Surface

variable [Infinite k] (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩)
include hS

private theorem baseEuler_add {T : ShortComplex (B).Modules} (hT : T.ShortExact)
    [T.X₁.IsQuasicoherent] [T.X₁.IsFiniteType]
    [T.X₂.IsQuasicoherent] [T.X₂.IsFiniteType] :
    threefoldBaseEuler o T.X₂ = threefoldBaseEuler o T.X₁ + threefoldBaseEuler o T.X₃ := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  have : (B).IsProjectiveOver k := blowup_projective p hS (threefoldPointIdeal o)
  have := threefoldBaseBlowup_smooth o
  have := threefoldBlownUpBase_integral o
  have : IsProper ((B) ↘ SpecK) := Scheme.IsProjectiveOver.isProper k
  have : IsNoetherian (B) := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType ((B) ↘ SpecK)
  have : (B).IsSeparated := ⟨by rw [← terminal.comp_from ((B) ↘ SpecK)]; infer_instance⟩
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension ((g) ≫ p) (n := 2)
  have hp : 0 < topologicalKrullDim (B) := by rw [hd]; norm_num
  exact eulerCharBelow_eq_add k hT 3
    (fun j _ _ ↦ finite_projective_of_positive_dimension k hp T.X₁ j)
    (fun j _ ↦ finite_projective_of_positive_dimension k hp T.X₂ j)
    (projective_cohomology_vanish k T.X₁ 3 (by rw [hd]; norm_num))

/-- The actual rank-two kernel has Euler characteristic `2χ(𝒪) − (m+1)`. -/
theorem threefoldElementaryKernel_euler (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b) =
      2 * threefoldBaseEuler o (O) - ((m : ℤ) + 1) := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  have : (B).IsProjectiveOver k := blowup_projective p hS (threefoldPointIdeal o)
  have := threefoldBaseBlowup_smooth o
  have := threefoldBlownUpBase_integral o
  have : IsProper ((B) ↘ SpecK) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian ((B) ↘ SpecK)
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension ((g) ≫ p) (n := 2)
  have hp : 0 < topologicalKrullDim (B) := by rw [hd]; norm_num
  have hO : (O).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (B).ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  have hF : (O).IsFiniteType := SheafOfModules.IsFiniteType.of_iso.{0, 0, 0}
    (TauCeti.SheafOfModules.freePUnitIsoUnit (B).ringCatSheaf)
  have : ((O) ⊞ (O)).IsQuasicoherent := Scheme.Modules.isQuasicoherent_biprod _ _
  have : ((O) ⊞ (O)).IsFiniteType := Scheme.Modules.isFiniteType_biprod _ _
  let r := threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b
  have : (kernel r).IsQuasicoherent :=
    threefoldElementaryKernel_isQuasicoherent o (threefoldExceptionalTwist o m) a b
  have : (kernel r).IsFinitePresentation :=
    threefoldElementaryKernel_isFinitePresentation o (threefoldExceptionalTwist o m) a b
  have h := baseEuler_add o hS
    (threefoldElementaryKernel_shortExact o (threefoldExceptionalTwist o m) a b hab)
  change threefoldBaseEuler o ((O) ⊞ (O)) =
    threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b) +
    threefoldBaseEuler o (threefoldExceptionalQuotient o (threefoldExceptionalTwist o m)) at h
  have hfin : ∀ j < 3, FiniteDimensional k (Cohomology (O) j) :=
    fun j _ ↦ finite_projective_of_positive_dimension k hp (O) j
  have h2 : threefoldBaseEuler o ((O) ⊞ (O)) = threefoldBaseEuler o (O) + threefoldBaseEuler o (O) :=
    eulerCharBelow_biprod k (O) (O) 3 hfin hfin
  rw [h2, threefoldExceptionalQuotient_euler] at h
  omega

/-- Restricting functions to the exceptional divisor removes a single Euler unit. -/
theorem threefoldExceptionalIdeal_euler :
    threefoldBaseEuler o (threefoldExceptionalIdeal o).sheaf =
      threefoldBaseEuler o (O) - 1 := by
  let _ : (B).Over SpecK := ⟨g ≫ p⟩
  have : (B).IsProjectiveOver k := blowup_projective p hS (threefoldPointIdeal o)
  have : IsProper ((B) ↘ SpecK) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian (B) := LocallyOfFiniteType.isLocallyNoetherian ((B) ↘ SpecK)
  have hO : (O).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (B).ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  have hF : (O).IsFiniteType := SheafOfModules.IsFiniteType.of_iso.{0, 0, 0}
    (TauCeti.SheafOfModules.freePUnitIsoUnit (B).ringCatSheaf)
  have hI : (i).ker = threefoldExceptionalIdeal o := Scheme.IdealSheafData.ker_subschemeι _
  have : (i).ker.sheaf.IsQuasicoherent := by
    rw [hI, ← (threefoldExceptionalIdeal_isEffectiveCartier o).toInvertibleSheaf_obj]
    infer_instance
  have : (i).ker.sheaf.IsFiniteType := by
    rw [hI, ← (threefoldExceptionalIdeal_isEffectiveCartier o).toInvertibleSheaf_obj]
    infer_instance
  have hT : (ShortComplex.mk _ _ (CoherentDerived.sheafι_restrictClosed (i))).ShortExact :=
    CoherentDerived.closedSequence_shortExact (i)
  have h := baseEuler_add o hS hT
  let N := SheafOfModules.unit (threefoldExceptional o).ringCatSheaf
  change threefoldBaseEuler o (O) = threefoldBaseEuler o (i).ker.sheaf +
      threefoldBaseEuler o ((pushforward (i)).obj N) at h
  have e : (threefoldExceptionalTwist o 0).obj ≅ N := by
    rw [threefoldExceptionalTwist_def, InvertibleSheaf.tensorPow_zero]
    exact InvertibleSheaf.trivialObjIsoUnit _
  have he : threefoldBaseEuler o (threefoldExceptionalQuotient o (threefoldExceptionalTwist o 0)) =
      threefoldBaseEuler o ((pushforward (i)).obj N) :=
    eulerCharBelow_congr k ((pushforward (i)).mapIso e) 3
  rw [hI, ← he, threefoldExceptionalQuotient_euler] at h
  omega

/-- The Euler expression in the surface calculation for the elementary transform. -/
theorem threefoldElementaryKernel_euler_difference (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) :
    threefoldBaseEuler o (O) + threefoldBaseEuler o (threefoldExceptionalIdeal o).sheaf -
      threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b) =
      (m : ℤ) := by
  rw [threefoldExceptionalIdeal_euler o hS, threefoldElementaryKernel_euler o hS m a b hab]
  ring

/-- The contribution of the elementary transform depends only on the difference
of the twist degrees, independently of either generating pair. -/
theorem threefoldElementaryKernel_euler_sub (m n : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (c d : Γ((threefoldExceptionalTwist o n).obj, ⊤))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (hcd : (threefoldExceptionalTwist o n).obj.nonvanishingLocus c ⊔
      (threefoldExceptionalTwist o n).obj.nonvanishingLocus d = ⊤) :
    threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b) -
      threefoldBaseEuler o (threefoldElementaryKernel o (threefoldExceptionalTwist o n) c d) =
      (n : ℤ) - m := by
  rw [threefoldElementaryKernel_euler o hS m a b hab,
    threefoldElementaryKernel_euler o hS n c d hcd]
  ring

end Surface
end DKInequality