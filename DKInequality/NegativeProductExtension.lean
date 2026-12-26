module

public import DKInequality.ThreefoldSectionExt
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.Algebra.Homology.ShortComplex.Pushout
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! A relative criterion for vanishing in degree one using extensions by the unit. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

public section
noncomputable section
namespace DKInequality.NegativeProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X Z : Scheme.{0}} {N P Q : Z.Modules}

/-- Local vanishing of the first cohomology of the kernel suffices for right
exactness of pushforward, even for non-quasicoherent middle terms. -/
theorem epi_pushforward (p : Z ⟶ X) {S : ShortComplex Z.Modules} (hs : S.ShortExact)
    (h₁ : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
      Subsingleton (Cohomology (S.X₁.restrict (p ⁻¹ᵁ V).ι) 1)) :
    Epi ((pushforward p).map S.g) := by
  have : Sheaf.IsLocallySurjective ((toSheaf X).map ((pushforward p).map S.g)) := by
    constructor
    intro U s x hx
    obtain ⟨V, hxV, hVU, hv⟩ := h₁ U x hx
    have hsurj := sections_surjective
      (hs.map_of_exact (restrictFunctor (p ⁻¹ᵁ V).ι)) hv
    change Function.Surjective (S.g.app ((p ⁻¹ᵁ V).ι ''ᵁ ⊤)) at hsurj
    rw [Scheme.Opens.ι_image_top] at hsurj
    exact ⟨V, homOfLE hVU,
      hsurj (((pushforward p).obj S.X₃).presheaf.map (homOfLE hVU).op s), hxV⟩
  exact (toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

private theorem lift_unit {A B : Z.Modules} (f : A ⟶ B) (p : Z ⟶ X)
    (s : (pushforward p).obj B ⟶ (pushforward p).obj A)
    (hs : s ≫ (pushforward p).map f = 𝟙 _) (u : 𝟙_ Z.Modules ⟶ B) :
    ∃ v : 𝟙_ Z.Modules ⟶ A, v ≫ f = u := by
  let t : Γ(A, ⊤) := s.app ⊤ (B.unitHomEquivTop u)
  refine ⟨A.unitHomEquivTop.symm t, ?_⟩
  apply B.unitHomEquivTop.injective
  rw [unitHomEquivTop_comp, Equiv.apply_symm_apply]
  exact congrArg (fun g : (pushforward p).obj B ⟶ (pushforward p).obj B ↦ (Scheme.Modules.Hom.app g ⊤) (B.unitHomEquivTop u)) hs

/-- Push out an extension by the unit, split it after direct image and
descend the resulting section through the other pushout sequence. -/
theorem split_extension (p : Z ⟶ X) {u : N ⟶ P} {v : P ⟶ Q} {w : u ≫ v = 0}
    (ht : (ShortComplex.mk u v w).ShortExact)
    (h₀ : Subsingleton Γ(Q, ⊤))
    (h₁ : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
      Subsingleton (Cohomology (P.restrict (p ⁻¹ᵁ V).ι) 1))
    (hv : IsSplitMono ((pushforward p).map v))
    {F : Z.Modules} {a : N ⟶ F} {b : F ⟶ 𝟙_ Z.Modules} {z : a ≫ b = 0}
    (hs : (ShortComplex.mk a b z).ShortExact) : IsSplitEpi b := by
  let S := ShortComplex.mk a b z
  let T := ShortComplex.mk u v w
  let G := pushforward p
  let e := pushoutSymmetry a u
  let R := S.push u
  have hr : R.ShortExact := hs.push u
  have he : Epi ((R.map G).g) := epi_pushforward p hr h₁
  let d : R.X₂ ⟶ Q := e.hom ≫ (T.push a).g
  have hd : R.f ≫ d = v := by simp [d, R, e, S, T]
  let r := G.map d ≫ retraction (G.map v)
  have hf : (R.map G).f ≫ r = 𝟙 _ := by
    change G.map R.f ≫ G.map d ≫ retraction (G.map v) = 𝟙 _
    rw [← Category.assoc, ← G.map_comp, hd, IsSplitMono.id]
  let σ := ShortComplex.Splitting.ofExactOfRetraction _
    (hr.exact.map_of_mono_of_preservesKernel G hr.mono_f inferInstance) r hf he
  obtain ⟨l, hl⟩ := lift_unit R.g p σ.s σ.s_g (𝟙 (𝟙_ Z.Modules))
  have : Mono (T.push a).f := (ht.push a).mono_f
  have hz : (l ≫ e.hom) ≫ (T.push a).g = 0 := by
    apply Q.unitHomEquivTop.injective
    exact Subsingleton.elim _ _
  let L := (ht.push a).exact.lift (l ≫ e.hom) hz
  have hL : L ≫ pushout.inr u a = l ≫ e.hom := (ht.push a).exact.lift_f _ hz
  have hL' : L ≫ pushout.inl a u = l := by
    rw [← cancel_mono e.hom, Category.assoc, inl_comp_pushoutSymmetry_hom]
    exact hL
  refine IsSplitEpi.mk' ⟨L, ?_⟩
  rw [← hL', Category.assoc] at hl
  simpa [R, S] using hl

theorem vanishing_of_relative_sequence (p : Z ⟶ X) (t : Z ⟶ Spec (.of ℂ))
    {u : N ⟶ P} {v : P ⟶ Q} {w : u ≫ v = 0}
    (ht : (ShortComplex.mk u v w).ShortExact)
    (h₀ : Subsingleton Γ(Q, ⊤))
    (h₁ : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
      Subsingleton (Cohomology (P.restrict (p ⁻¹ᵁ V).ι) 1))
    (hv : IsSplitMono ((pushforward p).map v)) :
    Subsingleton (Cohomology N 1) := by
  let _ : Z.Over (Spec (.of ℂ)) := ⟨t⟩
  let _ : HasExt.{1} Z.Modules := HasExt.standard Z.Modules
  by_contra! h
  have : Nontrivial (Ext.{1} (𝟙_ Z.Modules) N 1) :=
    (CoherentDerived.nonempty_extUnitEquiv ℂ N 1).some.symm.injective.nontrivial
  obtain ⟨e, he⟩ := exists_ne (0 : Ext.{1} (𝟙_ Z.Modules) N 1)
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under N))
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ hS e
    (Ext.eq_zero_of_injective _) (show 0 + 1 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ S.X₃).surjective x
  have : IsSplitEpi (S.pull f).g := split_extension p ht h₀ h₁ hv
    (a := (S.pull f).f) (z := (S.pull f).zero) (hS.pull f)
  let l := section_ (S.pull f).g ≫ pullback.snd f S.g
  have hl : l ≫ S.g = f := by
    unfold l
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ f) (IsSplitEpi.id (S.pull f).g)).trans (Category.id_comp f)
  apply he
  rw [← hx, ← hl, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc (a₂₃ := 1) _ _ _ rfl rfl rfl,
    hS.comp_extClass, Ext.comp_zero]

end DKInequality.NegativeProduct