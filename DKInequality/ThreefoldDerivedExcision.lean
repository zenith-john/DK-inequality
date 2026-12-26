module

public import DKInequality.ThreefoldDerivedSection
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-! Excision for Ext groups whose first argument is supported on a closed subscheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite

@[expose] public section
noncomputable section
namespace DKInequality.CoherentDerived

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X Y Z : Scheme.{0}}

/-- Two morphisms agreeing after restriction to the members of an open
cover agree on all sections. -/
theorem eq_of_restrict_eq {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ i, (restrictFunctor (U i).ι).map f = (restrictFunctor (U i).ι).map g) : f = g := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun i ↦ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ V)) V (fun i ↦ homOfLE ((U i).ι.image_preimage_le V))
    ?_ (f.app V s) (g.app V s) fun i ↦ ?_
  · simp_rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      ← iSup_inf_eq, hU, top_inf_eq, le_rfl]
  · let W := (U i).ι ⁻¹ᵁ V
    let l := (homOfLE ((U i).ι.image_preimage_le V)).op
    have hh : f.app ((U i).ι ''ᵁ W) = g.app ((U i).ι ''ᵁ W) :=
      congrArg (fun a ↦ Scheme.Modules.Hom.app a W) (h i)
    change (f.mapPresheaf.app _ ≫ N.presheaf.map l) s = (g.mapPresheaf.app _ ≫ N.presheaf.map l) s
    rw [← f.mapPresheaf.naturality, ← g.mapPresheaf.naturality]
    exact ConcreteCategory.congr_hom (congrArg (M.presheaf.map l ≫ ·) hh) s

theorem isIso_of_restrict {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ i, IsIso ((restrictFunctor (U i).ι).map f)) : IsIso f := by
  have : Mono f := ⟨fun a b e ↦ eq_of_restrict_eq U hU a b fun i ↦ by
    rw [← cancel_mono ((restrictFunctor (U i).ι).map f), ← Functor.map_comp, ← Functor.map_comp, e]⟩
  have : Epi f := ⟨fun a b e ↦ eq_of_restrict_eq U hU a b fun i ↦ by
    rw [← cancel_epi ((restrictFunctor (U i).ι).map f), ← Functor.map_comp, ← Functor.map_comp, e]⟩
  exact isIso_of_mono_of_epi f

variable (j : Y ⟶ X) [IsOpenImmersion j] (V : X.Opens)
    (M : X.Modules) (hM : ∀ W ≤ V, Subsingleton Γ(M, W))

include hM in
/-- A map from the restriction of a sheaf supported outside V to the
restriction of a direct image from V vanishes. On any open of Y this
can be checked on its intersection with the inverse image of V. -/
theorem hom_restrict_pushforward_zero (N : V.toScheme.Modules) :
    Subsingleton (M.restrict j ⟶ ((pushforward V.ι).obj N).restrict j) := by
  let T := ((pushforward V.ι).obj N).restrict j
  refine subsingleton_of_forall_eq 0 fun φ ↦ Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  let W' := W ⊓ j ⁻¹ᵁ V
  let a : W' ⟶ W := homOfLE inf_le_left
  have hl : j ''ᵁ W' ≤ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have he : V.ι ⁻¹ᵁ (j ''ᵁ W') = V.ι ⁻¹ᵁ (j ''ᵁ W) := by
    refine le_antisymm (V.ι.preimage_mono (j.image_mono inf_le_left)) ?_
    rintro z ⟨y, hy, h⟩
    exact ⟨y, ⟨hy, show j y ∈ V from h.symm ▸ z.property⟩, h⟩
  have : IsIso (T.presheaf.map a.op) := by
    let r := (Opens.map V.ι.base).map (j.opensFunctor.map a)
    have : IsIso r := by
      have hr : r = eqToHom he := Subsingleton.elim _ _
      rw [hr]
      infer_instance
    exact inferInstanceAs (IsIso (N.presheaf.map r.op))
  have : Subsingleton Γ(M.restrict j, W') := hM _ hl
  rw [Scheme.Modules.Hom.zero_app]
  apply (cancel_mono (T.presheaf.map a.op)).mp
  change φ.mapPresheaf.app (op W) ≫ _ = _
  rw [← φ.mapPresheaf.naturality, zero_comp]
  have hz : φ.mapPresheaf.app (op W') = 0 := by
    ext s
    rw [Subsingleton.elim s 0, map_zero]
    rfl
  rw [hz, comp_zero]

include hM in
/-- Extension by zero of a restriction does not acquire support on
the complement of the original closed support. -/
theorem isZero_extension_restrict {G : Y.Modules ⥤ X.Modules}
    (adj : G ⊣ restrictFunctor j) :
    IsZero ((G.obj (M.restrict j)).restrict V.ι) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((restrictAdjunction V.ι).homEquiv _ _).injective
  apply (adj.homEquiv _ _).injective
  exact (hom_restrict_pushforward_zero j V M hM _).elim _ _

include hM in
theorem isIso_extension_counit (hV : j.opensRange ⊔ V = ⊤)
    {G : Y.Modules ⥤ X.Modules} (adj : G ⊣ restrictFunctor j) :
    IsIso (adj.counit.app M) := by
  let t : Adjunction.Triple G (restrictFunctor j) (pushforward j) :=
    ⟨adj, restrictAdjunction j⟩
  have : IsIso adj.unit := t.isIso_unit_iff_isIso_counit.mpr
    (inferInstanceAs (IsIso (restrictAdjunction j).counit))
  let U : Bool → X.Opens := fun b ↦ if b then j.opensRange else V
  apply isIso_of_restrict U (by simp [U, iSup_bool_eq, hV])
  rintro (_ | _)
  · have h₀ : IsZero (M.restrict V.ι) := by
      rw [IsZero.iff_id_eq_zero]
      refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      exact (hM _ (V.ι_image_le W)).elim _ _
    exact (isZero_extension_restrict j V M hM adj).isIso h₀ _
  · apply (isIso_restrictFunctor_map_iff_opensRange j _).mp
    have he : (restrictFunctor j).map (adj.counit.app M) =
        inv (adj.unit.app ((restrictFunctor j).obj M)) := by
      rw [← cancel_epi (adj.unit.app ((restrictFunctor j).obj M)),
        adj.right_triangle_components, IsIso.hom_inv_id]
      rfl
    rw [he]
    infer_instance

/-- Restriction along an open immersion respects the standard scalar
action defined by the structure morphism. -/
theorem linear_restrictFunctor {k : Type} [Field k] (x : X ⟶ Spec (.of k)) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear (j ≫ x)
    (restrictFunctor j).Linear k := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (j ≫ x)
  refine ⟨fun {A B} f c ↦ ?_⟩
  let a := (Scheme.ΓSpecIso (.of k)).inv c
  change (restrictFunctor j).map ((schemeFunctionCenter x a).app A ≫ f) =
    (schemeFunctionCenter (j ≫ x) a).app _ ≫ _
  rw [Functor.map_comp]
  congr 1
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have he : (j.appIso U).inv ((j ≫ x).appLE ⊤ U (by simp) a) =
      x.appLE ⊤ (j ''ᵁ U) (by simp) a := by
    have he' : x.appLE ⊤ (j ''ᵁ U) (by simp) ≫ (j.appIso U).hom =
        (j ≫ x).appLE ⊤ U (by simp) := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    rw [← he', CommRingCat.comp_apply, Iso.hom_inv_id_apply]
  change x.appLE ⊤ (j ''ᵁ U) (by simp) a • (show Γ(A, j ''ᵁ U) from s) =
    (j.appIso U).inv ((j ≫ x).appLE ⊤ U (by simp) a) • (show Γ(A, j ''ᵁ U) from s)
  rw [he]

include hM in
/-- Excision for Ext. Restriction preserves injectives, so its left
adjoint preserves monomorphisms and is exact. -/
theorem nonempty_ext_restrict_linearEquiv [HasExt.{1} X.Modules] [HasExt.{1} Y.Modules]
    {k : Type} [Field k] (x : X ⟶ Spec (.of k)) (hV : j.opensRange ⊔ V = ⊤)
    (N : X.Modules) (n : ℕ) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear (j ≫ x)
    Nonempty (Ext.{1} M N n ≃ₗ[k] Ext.{1} (M.restrict j) (N.restrict j) n) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (j ≫ x)
  have := linear_restrictFunctor j x
  let G := (restrictFunctor j).leftAdjoint
  let adj : G ⊣ restrictFunctor j := Adjunction.ofIsRightAdjoint _
  have : G.PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects adj
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
  have : G.Additive := G.additive_of_preservesBinaryBiproducts
  have : G.PreservesHomology := G.preservesHomology_of_preservesMonos_and_cokernels
  have : PreservesFiniteLimits G := G.preservesFiniteLimits_of_preservesHomology
  have := isIso_extension_counit j V M hM hV adj
  exact ⟨(extFirstIso k (asIso (adj.counit.app M)) N n).trans (adj.extLinearEquiv k)⟩

/-- Restricting a direct image to an open containing its support recovers
the direct image to that open. -/
def restrictClosedIso (i : Z ⟶ X) (i' : Z ⟶ Y) (hi : i' ≫ j = i) (N : Z.Modules) :
    ((pushforward i).obj N).restrict j ≅ (pushforward i').obj N := by
  subst i
  exact (restrictFunctor j).mapIso ((pushforwardComp i' j).app N).symm ≪≫
    (restrictFunctorAdjCounitIso j).app ((pushforward i').obj N)

/-- The Ext groups from a closed subscheme structure sheaf can be
computed in any open neighborhood of that subscheme. -/
theorem ext_closed_excision [HasExt.{1} X.Modules] [HasExt.{1} Y.Modules]
    {k : Type} [Field k] (x : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    (i' : Z ⟶ Y) (hi : i' ≫ j = i) (N : X.Modules) (n : ℕ) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear (j ≫ x)
    Nonempty (Ext.{1} ((pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) N n ≃ₗ[k]
      Ext.{1} ((pushforward i').obj (SheafOfModules.unit Z.ringCatSheaf)) (N.restrict j) n) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (j ≫ x)
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let T : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  have hV : j.opensRange ⊔ V = ⊤ := by
    apply top_unique
    intro y _
    by_cases h : y ∈ Set.range i
    · obtain ⟨z, rfl⟩ := h
      exact Or.inl ⟨i' z, congrArg (fun a : Z ⟶ X ↦ a z) hi⟩
    · exact Or.inr h
  have hM (W : X.Opens) (hW : W ≤ V) : Subsingleton Γ((pushforward i).obj T, W) := by
    have he : i ⁻¹ᵁ W = ⊥ := by
      apply le_bot_iff.mp
      exact fun z hz ↦ False.elim ((hW hz : i z ∉ Set.range i) ⟨z, rfl⟩)
    have h : Subsingleton Γ(Z, i ⁻¹ᵁ W) := by rw [he]; infer_instance
    exact h
  obtain ⟨e⟩ := nonempty_ext_restrict_linearEquiv j V _ hM x hV N n
  exact ⟨e.trans (extFirstIso k (restrictClosedIso j i i' hi T).symm _ n)⟩

/-- In particular, the self-Ext groups are local on a neighborhood of
the entire closed subscheme, with compatibility over the ground field. -/
theorem ext_closed_self_excision [HasExt.{1} X.Modules] [HasExt.{1} Y.Modules]
    {k : Type} [Field k] (x : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    (i' : Z ⟶ Y) (hi : i' ≫ j = i) (n : ℕ) :
    letI := schemeGroundFieldLinear x
    letI := schemeGroundFieldLinear (j ≫ x)
    let A := (pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
    let B := (pushforward i').obj (SheafOfModules.unit Z.ringCatSheaf)
    Nonempty (Ext.{1} A A n ≃ₗ[k] Ext.{1} B B n) := by
  let _ := schemeGroundFieldLinear x
  let _ := schemeGroundFieldLinear (j ≫ x)
  let T : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  obtain ⟨e⟩ := ext_closed_excision j x i i' hi ((pushforward i).obj T) n
  exact ⟨e.trans ((linearExtFunctorObj k ((pushforward i').obj T) n).mapIso
    (restrictClosedIso j i i' hi T)).toLinearEquiv⟩

end DKInequality.CoherentDerived