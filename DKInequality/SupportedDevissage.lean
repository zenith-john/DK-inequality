module

public import DKInequality.EulerTruncation
public import Mathlib.Algebra.Group.Submonoid.Membership
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-! Dévissage along closed immersions. Iterating the kernel of restriction
strips off the factors of a product of ideals. A finite affine cover gives a
uniform exponent for the product. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X T : Scheme} (i : T ⟶ X) [IsClosedImmersion i]

private theorem restriction_epi (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction i).unit.app M) := by
  apply Hom.epi_of_surjective_on_affineOpens
  intro U hU
  let := (i.app U).hom.toAlgebra
  let e := i.pullbackSectionsEquiv M hU (hU.preimage i)
  have key : e.symm ∘ i.pullbackSections M U =
      TensorProduct.mk Γ(X, U) Γ(T, i ⁻¹ᵁ U) Γ(M, U) 1 :=
    funext fun s ↦ i.pullbackSectionsEquiv_symm_pullbackSections M hU (hU.preimage i) s
  have hs : Function.Surjective (i.pullbackSections M U) := by
    intro y
    have hh : Function.Surjective (e.symm ∘ i.pullbackSections M U) := by
      rw [key]
      exact TensorProduct.mk_surjective _ _ _ (i.app_surjective U hU)
    obtain ⟨x,hx⟩ := hh (e.symm y)
    exact ⟨x, e.symm.injective hx⟩
  rwa [show ⇑(i.pullbackSections M U) = _ from funext (i.pullbackSections_apply M U)] at hs

private theorem annihilator_step (M : X.Modules) [M.IsQuasicoherent]
    (U : X.affineOpens) (J : Ideal Γ(X, U))
    (h : J * i.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    J ≤ Module.annihilator Γ(X, U)
      Γ(kernel ((pullbackPushforwardAdjunction i).unit.app M), U) := by
  let f := (pullbackPushforwardAdjunction i).unit.app M
  let g : Γ(kernel f, U) →ₗ[Γ(X, U)] Γ(M, U) := ((sectionsFunctor U.val).map (kernel.ι f)).hom
  have hg := (SheafOfModules.evaluation X.ringCatSheaf (.op U.val)).map_mono (kernel.ι f)
  intro r hr
  refine Module.mem_annihilator.mpr fun x ↦ ?_
  have hi : Function.Injective g := (ModuleCat.mono_iff_injective _).mp hg
  apply hi
  rw [_root_.map_smul, map_zero]
  have hx : g x ∈ i.ker.ideal U • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
    let := (i.app U).hom.toAlgebra
    have he : LinearMap.ker (TensorProduct.mk Γ(X, U) Γ(T, i ⁻¹ᵁ U) Γ(M, U) 1) =
        RingHom.ker (i.app U).hom • ⊤ :=
      TensorProduct.ker_mk_one_of_surjective (R := Γ(X, U)) (S := Γ(T, i ⁻¹ᵁ U))
        (M := Γ(M, U)) (i.app_surjective U U.property)
    rw [i.ker_apply U, ← he]
    rw [LinearMap.mem_ker]
    refine (i.pullbackSectionsEquiv_symm_pullbackSections M U.property
      (U.property.preimage i) (g x)).symm.trans ?_
    have hz : (f.app U) (g x) = 0 := by
      exact congrArg (fun p ↦ (p.app U) x) (kernel.condition f)
    have hz' : i.pullbackSections M U (g x) = 0 := by
      rw [i.pullbackSections_apply]
      exact hz
    rw [hz', map_zero]
  refine Submodule.smul_induction_on (p := fun y ↦ r • y = 0) hx ?_ ?_
  · intro a ha b _
    rw [← mul_smul]
    exact Module.mem_annihilator.mp (h (Ideal.mul_mem_mul hr ha)) b
  · intro x y hx hy; rw [smul_add, hx, hy, add_zero]

variable [IsLocallyNoetherian X]

section Factors

variable {ι : Type*} {Z : ι → Scheme} (e : ∀ j, Z j ⟶ X) [∀ j, IsClosedImmersion (e j)]

/-- Strip off one factor at a time. The empty product annihilates just the
zero sheaf, including when the family of closed immersions is empty. -/
private theorem of_factors_on_cover
    (P : X.Modules → Prop)
    (hz : ∀ M : X.Modules, IsZero M → P M)
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsFinitePresentation → S.X₂.IsFinitePresentation → S.X₃.IsFinitePresentation →
      P S.X₁ → P S.X₃ → P S.X₂)
    (hP : ∀ j (N : (Z j).Modules), N.IsFinitePresentation →
      P ((pushforward (e j)).obj N))
    {α : Type*} (U : α → X.affineOpens) (hc : ⨆ a, (U a).val = ⊤)
    (J : X.IdealSheafData) (hJ : J ∈ Submonoid.closure (Set.range fun j ↦ (e j).ker))
    (M : X.Modules) [M.IsFinitePresentation]
    (h : ∀ a, J.ideal (U a) ≤ Module.annihilator Γ(X, U a) Γ(M, U a)) :
    P M := by
  induction hJ using Submonoid.closure_induction_right generalizing M with
  | one =>
    have hzero : IsIso (0 : M ⟶ M) := by
      refine Hom.isIso_of_bijective_app (M := M) (N := M) _ (U := fun a ↦ (U a).val)
        (fun a ↦ (U a).property) hc fun a ↦ ?_
      have : Subsingleton Γ(M, U a) :=
        Module.annihilator_eq_top_iff.mp (top_le_iff.mp (h a))
      exact Function.bijective_of_subsingleton _
    exact hz M (((isIsoZero_iff_source_target_isZero M M).mp hzero).1)
  | mul_right J _ I hI ih =>
    obtain ⟨j, rfl⟩ := hI
    let f := (pullbackPushforwardAdjunction (e j)).unit.app M
    have : Epi f := restriction_epi (e j) M
    have hs : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_kernel f }
    have : (kernel f).IsFinitePresentation := isFinitePresentation_kernel
      (M := M) (N := (pushforward (e j)).obj ((Scheme.Modules.pullback (e j)).obj M)) f
    exact hext _ hs inferInstance (inferInstanceAs M.IsFinitePresentation)
      (inferInstanceAs ((pushforward (e j)).obj
        ((Scheme.Modules.pullback (e j)).obj M)).IsFinitePresentation)
      (ih (kernel f) fun a ↦ annihilator_step (e j) M (U a) (J.ideal (U a)) (h a))
      (hP j ((Scheme.Modules.pullback (e j)).obj M) inferInstance)

open AlgebraicGeometry.Scheme.IdealSheafData

/-- Dévissage for a coherent sheaf supported on the zero locus of any
finite product of the defining ideals of a family of closed immersions. -/
theorem of_supported_factors_property [CompactSpace X]
    (P : X.Modules → Prop)
    (hz : ∀ M : X.Modules, IsZero M → P M)
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsFinitePresentation → S.X₂.IsFinitePresentation → S.X₃.IsFinitePresentation →
      P S.X₁ → P S.X₃ → P S.X₂)
    (hP : ∀ j (N : (Z j).Modules), N.IsFinitePresentation →
      P ((pushforward (e j)).obj N))
    (I : X.IdealSheafData) (hI : I ∈ Submonoid.closure (Set.range fun j ↦ (e j).ker))
    (M : X.Modules) [M.IsFinitePresentation]
    (hs : ∀ x, Nontrivial (M.presheaf.stalk x) → x ∈ I.support) :
    P M := by
  classical
  have hM (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M, U) := by
    have := M.finitePresentation_sections_of_isAffineOpen U U.property
    infer_instance
  have hle : (M.annihilator hM).support ≤ I.support := by
    intro x hx
    exact hs x ((M.mem_support_annihilator_iff_nontrivial_stalk hM).mp hx)
  have hr : I ≤ (M.annihilator hM).radical := by
    have h := vanishingIdeal_antimono hle
    rw [vanishingIdeal_support, vanishingIdeal_support] at h
    exact (le_radical _).trans h
  have hp (U : X.affineOpens) : ∃ n : ℕ, I.ideal U ^ n ≤
      Module.annihilator Γ(X, U) Γ(M, U) := by
    have h := le_def.mp hr U
    rw [radical_ideal, annihilator_ideal] at h
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    exact Ideal.exists_pow_le_of_le_radical_of_fg h (I.ideal U).fg_of_isNoetherianRing
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.affineOpens := fun j ↦ ⟨(𝒰.f j).opensRange, isAffineOpen_opensRange _⟩
  choose n hn using fun j ↦ hp (U j)
  let := Fintype.ofFinite 𝒰.I₀
  apply of_factors_on_cover e P hz hext hP U 𝒰.iSup_opensRange _ (pow_mem hI (Finset.univ.sup n)) M
  intro j
  exact (Ideal.pow_le_pow_right (Finset.le_sup (f := n) (Finset.mem_univ j))).trans (hn j)

theorem of_supported_factors [HasDerivedCategory X.Modules] [CompactSpace X]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (hP : ∀ j (N : (Z j).Modules), N.IsFinitePresentation →
      P ((singleFunctor X.Modules 0).obj ((pushforward (e j)).obj N)))
    (I : X.IdealSheafData) (hI : I ∈ Submonoid.closure (Set.range fun j ↦ (e j).ker))
    (M : X.Modules) [M.IsFinitePresentation]
    (hs : ∀ x, Nontrivial (M.presheaf.stalk x) → x ∈ I.support) :
    P ((singleFunctor X.Modules 0).obj M) := by
  apply of_supported_factors_property e (fun N ↦ P ((singleFunctor X.Modules 0).obj N))
    (fun _ hz ↦ P.prop_of_isZero ((singleFunctor X.Modules 0).map_isZero hz)) ?_ hP I hI M hs
  intro S h _ _ _ h₁ h₃
  exact P.ext_of_isTriangulatedClosed₂ _ h.singleTriangle_distinguished h₁ h₃

end Factors

variable [HasDerivedCategory X.Modules]

/-- A triangulated property holding on coherent pushforwards holds on every
coherent sheaf whose nonzero stalks lie in the image. -/
theorem of_supported_sheaf [CompactSpace X]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (hP : ∀ N : T.Modules, N.IsFinitePresentation →
      P ((singleFunctor X.Modules 0).obj ((pushforward i).obj N)))
    (M : X.Modules) [M.IsFinitePresentation]
    (hs : ∀ x, Nontrivial (M.presheaf.stalk x) → x ∈ Set.range i) :
    P ((singleFunctor X.Modules 0).obj M) := by
  apply of_supported_factors (Z := fun _ : Unit ↦ T) (fun _ ↦ i) P (fun _ ↦ hP) i.ker
    (Submonoid.subset_closure (Set.mem_range_self (f := fun _ : Unit ↦ i.ker) ())) M
  intro x hx
  change x ∈ (i.ker.support : Set X)
  rw [i.support_ker]
  exact subset_closure (hs x hx)

variable (k : Type*) [Field k] [Linear k X.Modules] [CompactSpace X]

/-- It suffices to compute the ambient Euler pairing on coherent sheaves pushed
forward from the closed subscheme. Neither complex needs to descend to it. -/
theorem divisiblePair_of_support (d : ℤ)
    (h : ∀ (E F : T.Modules), E.IsFinitePresentation → F.IsFinitePresentation →
      DivisiblePair k d
        ((singleFunctor X.Modules 0).obj ((pushforward i).obj E))
        ((singleFunctor X.Modules 0).obj ((pushforward i).obj F)))
    (Q R : CoherentDerived X)
    (hQ : ∀ n x, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x) →
      x ∈ Set.range i)
    (hR : ∀ n x, Nontrivial (((homologyFunctor _ n).obj R.obj).presheaf.stalk x) →
      x ∈ Set.range i) :
    DivisiblePair k d Q R := by
  apply divisiblePair_of_homology k d
  intro n m
  have := Q.property.2 n
  have := R.property.2 m
  apply of_supported_sheaf i (leftPair k d _) _ _ (hQ n)
  intro E hE
  exact of_supported_sheaf i (rightPair k d _) (fun F hF ↦ h E F hE hF) _ (hR m)

/-- The even-pairing obstruction for a set-theoretically supported object. -/
theorem not_exceptional_of_supported
    (h : ∀ (E F : T.Modules), E.IsFinitePresentation → F.IsFinitePresentation →
      DivisiblePair k 2
        ((singleFunctor X.Modules 0).obj ((pushforward i).obj E))
        ((singleFunctor X.Modules 0).obj ((pushforward i).obj F)))
    (Q : CoherentDerived X)
    (hQ : ∀ n x, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x) →
      x ∈ Set.range i) : ¬ IsExceptional k Q := by
  intro he
  have hd := (divisiblePair_of_support i k 2 h Q Q hQ hQ).2
  rw [he.homEuler_self k] at hd
  exact (by decide : ¬ (2 : ℤ) ∣ 1) hd

end DKInequality
