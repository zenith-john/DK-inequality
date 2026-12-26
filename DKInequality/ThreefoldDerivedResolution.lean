module

public import DKInequality.ThreefoldDerivedHom
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section

/-! Dimension shifting for a Cartier section whose ideal is acyclic on a fiber. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open MonoidalCategory MonoidalClosed

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]

theorem sheafι_restrictClosed : i.ker.sheafι ≫ restrictClosed i = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  exact i.mem_ker_sections_iff.mp (i.ker.sheafι_app_mem U t)

/-- The ideal, structure sheaf and direct image for the given immersion. -/
def closedSequence : ShortComplex X.Modules :=
  ShortComplex.mk _ _ (sheafι_restrictClosed i)

theorem closedSequence_shortExact : (closedSequence i).ShortExact := by
  have h : IsLimit (KernelFork.ofι _ (sheafι_restrictClosed i)) :=
    KernelFork.IsLimit.ofι _ _
      (fun φ hφ ↦ i.ker.sheafLift φ fun U t ↦
        i.mem_ker_sections_iff.mpr
          (ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hφ) t))
      (fun φ hφ ↦ i.ker.sheafLift_ι _ _)
      (fun φ hφ m hm ↦ by
        rw [← cancel_mono i.ker.sheafι, Scheme.IdealSheafData.sheafLift_ι]
        exact hm)
  exact { exact := ShortComplex.exact_of_f_is_kernel _ h
          mono_f := inferInstanceAs (Mono i.ker.sheafι)
          epi_g := inferInstanceAs (Epi (restrictClosed i)) }

/-- When restriction on global functions is bijective and both structure
sheaves are acyclic in positive degrees, the ideal is acyclic in every degree. -/
theorem closed_ideal_acyclic (hi : Function.Bijective i.appTop)
    (h₂ : ∀ n : ℕ, Subsingleton (Cohomology (closedSequence i).X₂ (n + 1)))
    (h₃ : ∀ n : ℕ, Subsingleton (Cohomology (closedSequence i).X₃ (n + 1)))
    (n : ℕ) : Subsingleton (Cohomology i.ker.sheaf n) := by
  let S := closedSequence i
  have hS : S.ShortExact := closedSequence_shortExact i
  change Subsingleton (Cohomology S.X₁ n)
  have hg : Function.Bijective (cohomologyMap S.g 0) := by
    have h : Function.Bijective (S.g.app ⊤) := hi
    have he : cohomologyMap S.g 0 = (cohomologyZeroEquiv S.X₃).symm.toAddMonoidHom.comp
        ((S.g.app ⊤).hom.comp (cohomologyZeroEquiv S.X₂)) := by
      ext t
      exact (cohomologyZeroEquiv S.X₃).symm_apply_eq.mpr
        (cohomologyZeroEquiv_cohomologyMap S.g t).symm |>.symm
    rw [he]
    exact (cohomologyZeroEquiv S.X₃).symm.bijective.comp
      (h.comp (cohomologyZeroEquiv S.X₂).bijective)
  cases n with
  | zero =>
    have := hS.mono_f
    refine subsingleton_of_forall_eq 0 fun t ↦ (cohomologyMap_injective S.f) ?_
    rw [map_zero]
    apply hg.injective
    rw [map_zero]
    exact (exact_cohomologyMap_cohomologyMap hS 0 _).mpr ⟨t, rfl⟩
  | succ n =>
    cases n with
    | zero =>
      refine subsingleton_of_forall_eq 0 fun t ↦ ?_
      obtain ⟨u, rfl⟩ := cohomologyδ_surjective hS 0 1 rfl (h₂ 0) t
      exact (exact_cohomologyMap_cohomologyδ hS 0 1 rfl _).mpr (hg.surjective u)
    | succ n => exact subsingleton_cohomology_X₁ hS _ _ rfl (h₃ n) (h₂ (n + 1))

/-- Projection formula in the sheaf category of the ambient scheme. -/
def tensorClosedIso (E : FiniteLocallyFreeSheaf X) :
    E.obj ⊗ (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj E.obj) := by
  rw [← TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf]
  exact FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i E ≪≫
    (Scheme.Modules.pushforward i).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E))

/-- Restriction of an effective Cartier ideal to a closed subscheme
on which the intersection is still an effective Cartier divisor. -/
def tensorClosedIdealIso (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hI' : (I.comap i).IsEffectiveCartier) :
    I.sheaf ⊗ (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      (Scheme.Modules.pushforward i).obj (I.comap i).sheaf := by
  have := I.isIso_pullbackSheafHom i hI hI'
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj hI.toInvertibleSheaf
  have hE : E.obj = I.sheaf := hI.toInvertibleSheaf_obj
  have e := tensorClosedIso i E
  rw [hE] at e
  exact e ≪≫ (Scheme.Modules.pushforward i).mapIso (asIso (I.pullbackSheafHom i))

theorem tensorClosedIdeal_acyclic [CompactSpace X] [X.IsSeparated]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hI' : (I.comap i).IsEffectiveCartier)
    (h : ∀ n : ℕ, Subsingleton (Cohomology (I.comap i).sheaf n)) (n : ℕ) :
    Subsingleton (Cohomology (I.sheaf ⊗ (closedSequence i).X₃) n) := by
  have := h n
  let e := (cohomologyFunctor X n).mapIso (tensorClosedIdealIso i I hI hI') ≪≫
    i.cohomologyPushforwardIsoOfCompactSpace (I.comap i).sheaf n
  exact e.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- Tensor the ideal sequence with the inverse line bundle. A trivial
normal bundle identifies its last term with the original closed sheaf. -/
theorem exists_twisted_sequence (hi : i.ker.IsEffectiveCartier)
    (hn : LineBundleClass.pullback i (LineBundleClass.mk hi.toInvertibleSheaf) = 1) :
    let E := (InvertibleSheaf.toFiniteLocallyFree X).obj hi.toInvertibleSheaf
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ 𝟙_ X.Modules) ∧
      Nonempty (S.X₂ ≅ (FiniteLocallyFreeSheaf.dual E).obj) ∧
      Nonempty (S.X₃ ≅ (closedSequence i).X₃) := by
  let L := hi.toInvertibleSheaf
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let D := FiniteLocallyFreeSheaf.dual E
  let S := (closedSequence i).map (tensorLeft D.obj)
  have hx (V : FiniteLocallyFreeSheaf X) :
      ((closedSequence i).map (tensorLeft V.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft V.obj (closedSequence_shortExact i)
  have hS : S.ShortExact := hx D
  have hD : LineBundleClass.pullback i (LineBundleClass.mk L.dual) = 1 := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hn, inv_one]
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj] at hD
  obtain ⟨e⟩ := hD
  refine ⟨S, hS, ⟨?_⟩, ⟨ρ_ D.obj⟩, ⟨?_⟩⟩
  · change D.obj ⊗ i.ker.sheaf ≅ 𝟙_ X.Modules
    rw [← hi.toInvertibleSheaf_obj]
    exact (β_ D.obj E.obj) ≪≫ InvertibleSheaf.evaluationDualIsoSheaf L
  · rw [InvertibleSheaf.dual_obj] at e
    exact tensorClosedIso i D ≪≫ (Scheme.Modules.pushforward i).mapIso e

variable [HasExt.{1} X.Modules] (k : Type) [Field k] [Linear k X.Modules]

def extFirstIso {A B : X.Modules} (e : A ≅ B) (M : X.Modules) (n : ℕ) :
    Ext.{1} B M n ≃ₗ[k] Ext.{1} A M n :=
  (((linearExtFunctor k X.Modules n).mapIso e.op).app M).toLinearEquiv

/-- One term of an exact sequence is Ext-orthogonal to the coefficient
sheaf. The connecting map is then a linear isomorphism in every degree. -/
def extConnectingEquiv {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (M : X.Modules) (hM : ∀ n : ℕ, Subsingleton (Ext.{1} S.X₂ M n)) (n : ℕ) :
    Ext.{1} S.X₁ M n ≃ₗ[k] Ext.{1} S.X₃ M (n + 1) := by
  let l := hS.extClass.precompOfLinear k M (Nat.add_comm 1 n)
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero l).mpr fun t ht ↦ ?_
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hS M t (Nat.add_comm 1 n) ht
    have := hM n
    rw [Subsingleton.elim v 0, Ext.comp_zero]
  · intro t
    have := hM (n + 1)
    exact Ext.contravariant_sequence_exact₃ hS M t (Subsingleton.elim _ _) (Nat.add_comm 1 n)

include k in
/-- Ext out of the dual bundle vanishes if the tensor product with the
bundle has zero cohomology, by the adjunction of exact tensor functors. -/
theorem ext_dual_zero (E : FiniteLocallyFreeSheaf X) (M : X.Modules)
    (h : ∀ n : ℕ, Subsingleton (Cohomology (E.obj ⊗ M) n)) (n : ℕ) :
    Subsingleton (Ext.{1} (FiniteLocallyFreeSheaf.dual E).obj M n) := by
  let D := (FiniteLocallyFreeSheaf.dual E).obj
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj E
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let adj : tensorLeft D ⊣ tensorLeft E.obj := tensorLeftAdjunction E.obj D
  let adj' : tensorLeft E.obj ⊣ tensorLeft D := tensorLeftAdjunction D E.obj
  have : PreservesLimits (tensorLeft E.obj) := adj.rightAdjoint_preservesLimits
  have : PreservesLimits (tensorLeft D) := adj'.rightAdjoint_preservesLimits
  have : (tensorLeft D).Additive := Functor.additive_of_preserves_binary_products _
  have : (tensorLeft E.obj).Additive := Functor.additive_of_preserves_binary_products _
  let T : X.Modules := 𝟙_ X.Modules
  have hz : Subsingleton (Ext.{1} T (E.obj ⊗ M) n) := by
    cases n with
    | zero =>
      have := h 0
      exact ((Ext.homEquiv₀ (X := T) (Y := E.obj ⊗ M)).trans ((E.obj ⊗ M).unitHomEquivTop.trans
        (cohomologyZeroEquiv (E.obj ⊗ M)).symm.toEquiv)).injective.subsingleton
    | succ n => exact subsingleton_ext_unit_of_cohomology _ n (h _)
  let e : Ext.{1} (D ⊗ T) M n ≃+ Ext.{1} T (E.obj ⊗ M) n := adj.extEquiv
  have : Subsingleton (Ext.{1} (D ⊗ T) M n) := e.injective.subsingleton
  exact (extFirstIso k (ρ_ D) M n).injective.subsingleton

/-- The normal bundle is trivial. If the ideal tensored with the
coefficient sheaf is acyclic, positive Ext reduces to Ext out of the unit. -/
theorem nonempty_ext_section_equiv (hi : i.ker.IsEffectiveCartier)
    (hn : LineBundleClass.pullback i (LineBundleClass.mk hi.toInvertibleSheaf) = 1)
    (M : X.Modules) (h : ∀ n : ℕ, Subsingleton (Cohomology (i.ker.sheaf ⊗ M) n))
    (n : ℕ) :
    Nonempty (Ext.{1} (closedSequence i).X₃ M (n + 1) ≃ₗ[k]
      Ext.{1} (𝟙_ X.Modules) M n) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj hi.toInvertibleSheaf
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_twisted_sequence i hi hn
  have h₂ (m : ℕ) : Subsingleton (Ext.{1} S.X₂ M m) := by
    have hE : E.obj = i.ker.sheaf := hi.toInvertibleSheaf_obj
    have := ext_dual_zero k E M (by rw [hE]; exact h) m
    exact (extFirstIso k e₂.symm M m).injective.subsingleton
  exact ⟨(extFirstIso k e₃ M (n + 1)).trans
    ((extConnectingEquiv k hS M h₂ n).symm.trans (extFirstIso k e₁.symm M n))⟩

end DKInequality.CoherentDerived