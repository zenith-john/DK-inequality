module

public import DKInequality.AbelianTopDefinitions
public import DKInequality.BundleEuler
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Noetherian

/-! Raising the degree of nonvanishing by restriction to disjoint sections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality.AbelianTop

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X Y : Scheme.{0}}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Global sections of the structure sheaf are nonzero on a nonempty scheme. -/
theorem Nonvanishing.zero (X : Scheme.{0}) [Nonempty X] : Nonvanishing X 0 := by
  let O := SheafOfModules.unit X.ringCatSheaf
  have hO : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (TauCeti.SheafOfModules.freePUnitIsoUnit _) inferInstance
  have hF : O.IsFiniteType := SheafOfModules.IsFiniteType.of_iso.{0, 0, 0}
    (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf)
  have : Nontrivial Γ(O, ⊤) := inferInstanceAs (Nontrivial Γ(X, ⊤))
  exact ⟨O, hO, hF, (cohomologyZeroEquiv O).symm.injective.nontrivial⟩

section Restriction

variable {J : Type} [Fintype J]

private theorem ext_biproduct_sections (F : J → Y.Modules) (V : Y.Opens)
    (x y : Γ(⨁ F, V)) (h : ∀ j, (biproduct.π F j).app V x = (biproduct.π F j).app V y) :
    x = y := by
  classical
  let G := sectionsFunctor V
  have he : (G.map (𝟙 (⨁ F))).hom x = (G.map (𝟙 (⨁ F))).hom y := by
    rw [← biproduct.total]
    simp only [Functor.map_sum, Functor.map_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (G.map (biproduct.ι F j)).hom (h j)
  rw [G.map_id] at he
  exact he

private theorem restrict_surjective (i : X ⟶ Y) [IsClosedImmersion i]
    (M : Y.Modules) [M.IsQuasicoherent] (U : Y.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (((pullbackPushforwardAdjunction i).unit.app M).app U) := by
  let := (i.app U).hom.toAlgebra
  let e := i.pullbackSectionsEquiv M hU (hU.preimage i)
  have key : e.symm ∘ i.pullbackSections M U =
      TensorProduct.mk Γ(Y, U) Γ(X, i ⁻¹ᵁ U) Γ(M, U) 1 :=
    funext fun s ↦ i.pullbackSectionsEquiv_symm_pullbackSections M hU (hU.preimage i) s
  have hs : Function.Surjective (i.pullbackSections M U) := by
    have h : Function.Surjective (e.symm ∘ i.pullbackSections M U) := by
      rw [key]
      exact TensorProduct.mk_surjective _ _ _ (i.app_surjective U hU)
    intro y
    obtain ⟨x,hx⟩ := h (e.symm y)
    exact ⟨x, e.symm.injective hx⟩
  rwa [show ⇑(i.pullbackSections M U) = _ from funext (i.pullbackSections_apply M U)] at hs

variable (i : J → (X ⟶ Y)) [∀ j, IsClosedImmersion (i j)]

/-- Restriction to the finite family of closed subschemes. -/
def restrictFamily (M : Y.Modules) :
    M ⟶ ⨁ fun j ↦ (pushforward (i j)).obj ((Scheme.Modules.pullback (i j)).obj M) :=
  biproduct.lift fun j ↦ (pullbackPushforwardAdjunction (i j)).unit.app M

/-- Pairwise disjoint images ensure that the individual epimorphisms
remain jointly surjective. Near each point at most one summand survives. -/
theorem epi_restrictFamily [Nonempty J]
    (hd : Pairwise fun a b ↦ Disjoint (Set.range (i a)) (Set.range (i b)))
    (M : Y.Modules) [M.IsQuasicoherent] : Epi (restrictFamily i M) := by
  classical
  let N j := (Scheme.Modules.pullback (i j)).obj M
  let F j := (pushforward (i j)).obj (N j)
  have : Sheaf.IsLocallySurjective ((toSheaf Y).map (restrictFamily i M)) := by
    constructor
    intro U s x hx
    obtain ⟨a, ha⟩ : ∃ a : J, ∀ j, j ≠ a → x ∉ Set.range (i j) := by
      by_cases h : ∃ a, x ∈ Set.range (i a)
      · obtain ⟨a, h⟩ := h
        exact ⟨a, fun j hj ↦ Set.disjoint_left.mp (hd hj.symm) h⟩
      · exact ⟨Classical.arbitrary J, fun j _ h' ↦ h ⟨j, h'⟩⟩
    let T : Set Y := ⋃ j ∈ ({a}ᶜ : Set J), Set.range (i j)
    have hT : IsClosed T := (Set.toFinite _).isClosed_biUnion fun j _ ↦
      (i j).isClosedEmbedding.isClosed_range
    have hxT : x ∉ T := by
      rintro h
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp h
      exact ha j hj hxj
    let W : Y.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ U ⊓ W from ⟨hx, hxT⟩)
    have hle : V ≤ U ⊓ W := hVU
    let l := homOfLE (hle.trans inf_le_left)
    let y : Γ(⨁ F, V) := (⨁ F).presheaf.map l.op s
    obtain ⟨z, hz⟩ := restrict_surjective (i a) M V hV ((biproduct.π F a).app V y)
    refine ⟨V, l, ⟨z, ext_biproduct_sections F V _ y ?_⟩, hxV⟩
    intro j
    by_cases hj : j = a
    · subst j
      change ((restrictFamily i M) ≫ biproduct.π F a).app V z = _
      rw [restrictFamily, biproduct.lift_π]
      exact hz
    · have hbot : i j ⁻¹ᵁ V = ⊥ := by
        apply le_bot_iff.mp
        intro t ht
        exact False.elim ((hle ht).2 (Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_range_self t⟩))
      have : Subsingleton Γ(N j, i j ⁻¹ᵁ V) := by
        rw [hbot]
        exact Module.subsingleton Γ(X, (⊥ : X.Opens)) _
      exact Subsingleton.elim (α := Γ(N j, i j ⁻¹ᵁ V)) _ _
  exact (toSheaf Y).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

end Restriction

private theorem not_surjective_pi {k : Type} [Field k] {A : Type} [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] {r : ℕ} (hr : Module.finrank k A = r)
    (D : Fin (r + 1) → Type) [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
    [∀ j, Nontrivial (D j)] (f : A →ₗ[k] ∀ j, D j) :
    ¬Function.Surjective f := by
  intro hf
  have : FiniteDimensional k (∀ j, D j) := Module.Finite.of_surjective f hf
  choose v hv using fun j ↦ exists_ne (0 : D j)
  let g : (Fin (r + 1) → k) →ₗ[k] ∀ j, D j :=
    { toFun := fun a j ↦ a j • v j
      map_add' := fun x y ↦ by ext; simp [add_smul]
      map_smul' := fun c x ↦ by ext; simp [mul_smul] }
  have hg : Function.Injective g := by
    intro x y h
    funext j
    exact smul_left_injective k (hv j) (congrFun h j)
  have h := (LinearMap.finrank_le_finrank_of_injective hg).trans
    (LinearMap.finrank_le_finrank_of_surjective hf)
  rw [Module.finrank_pi, Fintype.card_fin, hr] at h
  omega

/-- With finite-dimensional cohomology on a projective total space, enough
disjoint sections force a nonzero boundary in the next degree. -/
theorem Nonvanishing.succ {k : Type} [Field k] [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
    (hy : 0 < topologicalKrullDim Y) (p : Y ⟶ X) (hp : ManySections p) {n : ℕ}
    (hn : Nonvanishing X n) : Nonvanishing Y (n + 1) := by
  classical
  obtain ⟨M, hM, hM', hne⟩ := hn
  let A := (Scheme.Modules.pullback p).obj M
  have : A.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback _ _
  have : A.IsFiniteType := Scheme.Modules.isFiniteType_pullback _ _
  have : IsProper (Y ↘ Spec (.of k)) := Scheme.IsProjectiveOver.isProper k
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have hfin := finite_projective_of_positive_dimension k hy A n
  let r := Module.finrank k (Cohomology A n)
  obtain ⟨i, hi, his, hd⟩ := hp r
  let F j := (pushforward (i j)).obj ((Scheme.Modules.pullback (i j)).obj A)
  let f : A ⟶ ⨁ F := restrictFamily i A
  have hF (j) : (F j).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ _
  have : (⨁ F).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso (biproduct.isoCoproduct F).symm
      (isQuasicoherent_sigma F)
  have : Epi f := epi_restrictFamily i hd A
  have hs : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  have : (kernel f).IsFinitePresentation := isFinitePresentation_kernel f
  refine ⟨kernel f, isQuasicoherent_kernel f, inferInstance, ?_⟩
  have hD (j) : Nontrivial (Cohomology (F j) n) := by
    let e : (Scheme.Modules.pullback (i j)).obj A ≅ M :=
      (pullbackComp (i j) p).app M ≪≫ (pullbackCongr (his j)).app M ≪≫ (pullbackId X).app M
    let g := cohomologyPushforwardIso (i j) ((Scheme.Modules.pullback (i j)).obj A) n ≪≫
      (cohomologyFunctor X n).mapIso e
    let v : Cohomology (F j) n ≃+ Cohomology M n := g.addCommGroupIsoToAddEquiv
    exact v.symm.injective.nontrivial
  by_contra! hz
  let e := cohomologyBiproductLinearEquiv k F n
  let g := cohomologyMapBaseLinear k Y f n
  apply not_surjective_pi (k := k) (A := Cohomology A n) (r := r) rfl
    (fun j ↦ Cohomology (F j) n) (e.toLinearMap.comp g)
  refine e.surjective.comp ?_
  intro z
  exact (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k Y hs n z).mp
    (Subsingleton.elim (α := Cohomology (kernel f) (n + 1)) _ _)

end DKInequality.AbelianTop