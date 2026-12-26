module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! Exact sequences of successive quotients by an ideal sheaf and their
transport to the closed subscheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.CartierRestriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Quotient

variable {C : Type*} [Category* C] [Abelian C] {A B T A' B' T' : C}

/-- An exact sequence with given terms. -/
abbrev Extension (A B T : C) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ T) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

theorem Extension.transport (h : Extension A B T) (a : A ≅ A') (b : B ≅ B') (t : T ≅ T') :
    Extension A' B' T' := by
  obtain ⟨f, g, w, hs⟩ := h
  let f' := a.inv ≫ f ≫ b.hom
  let g' := b.inv ≫ g ≫ t.hom
  have w' : f' ≫ g' = 0 := by simp [f', g', reassoc_of% w]
  refine ⟨f', g', w', ShortComplex.shortExact_of_iso ?_ hs⟩
  exact ShortComplex.isoMk a b t (by simp [f']) (by simp [g'])

/-- The last three terms of the snake sequence for a composite, when the
second arrow is monic. -/
theorem extension_cokernel_comp (f : A ⟶ B) (g : B ⟶ T) [Mono g] :
    Extension (cokernel f) (cokernel (f ≫ g)) (cokernel g) := by
  let S := kernelCokernelCompSequence f g
  have hs := kernelCokernelCompSequence_exact f g
  have hm : Mono (S.map' 3 4) := (hs.exact' 2 3 4).mono_g
    ((isZero_kernel_of_mono g).eq_of_src _ _)
  have he : Epi (S.map' 4 5) := inferInstanceAs (Epi ((kernelCokernelCompSequence f g).map' 4 5))
  exact ⟨S.map' 3 4, S.map' 4 5, (kernelCokernelCompSequence.snakeInput f g).L₃.zero,
    ShortComplex.ShortExact.mk' (hs.exact' 3 4 5) hm he⟩

def cokernelIsoLast {f : A ⟶ B} {g : B ⟶ T} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) : cokernel f ≅ T :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) h.gIsCokernel

end Quotient

open AlgebraicGeometry.Scheme.Modules

variable {D Y : Scheme.{0}} (i : D ⟶ Y) [IsClosedImmersion i]

/-- The direct image along a closed immersion sees all open sets in the
source, so it detects both monomorphisms and isomorphisms. -/
theorem pushforward_faithful : (pushforward i).Faithful where
  map_injective {M N} f g h := by
    apply Scheme.Modules.hom_ext
    intro U
    obtain ⟨V,hV,he⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    rw [show U = i ⁻¹ᵁ (⟨V,hV⟩ : Y.Opens) from SetLike.ext' he.symm]
    exact ConcreteCategory.hom_ext _ _ fun x ↦
      ConcreteCategory.congr_hom (congrArg (fun a ↦ Scheme.Modules.Hom.app a ⟨V,hV⟩) h) x

theorem iso_of_pushforward {M N : D.Modules} (f : M ⟶ N) [IsIso ((pushforward i).map f)] :
    IsIso f := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  obtain ⟨V,hV,he⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  rw [show U = i ⁻¹ᵁ (⟨V,hV⟩ : Y.Opens) from SetLike.ext' he.symm]
  have := Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstance :
    IsIso ((pushforward i).map f)) ⟨V,hV⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (((pushforward i).map f).app ⟨V,hV⟩)

/-- Restricting the direct image of a quasi-coherent module recovers the module. -/
def counitIso (E : D.Modules) [E.IsQuasicoherent] :
    (Scheme.Modules.pullback i).obj ((pushforward i).obj E) ≅ E := by
  let adj := pullbackPushforwardAdjunction i
  have : ((pushforward i).obj E).IsQuasicoherent := isQuasicoherent_pushforward _ _
  have : IsIso (adj.unit.app ((pushforward i).obj E)) :=
    isIso_unit_app_of_ker_ideal_le_annihilator i _ (i.ker_ideal_le_annihilator_pushforward E)
  have : IsIso ((pushforward i).map (adj.counit.app E)) := by
    rw [IsIso.eq_inv_of_hom_inv_id (adj.right_triangle_components E)]
    infer_instance
  have := iso_of_pushforward i (adj.counit.app E)
  exact asIso (adj.counit.app E)

/-- Multiplication by the defining ideal of the closed immersion. -/
def act (M : Y.Modules) : M ⊗ i.ker.sheaf ⟶ M :=
  (M ◁ i.ker.sheafι) ≫ (ρ_ M).hom

omit [IsClosedImmersion i] in
@[reassoc]
theorem act_natural {M N : Y.Modules} (f : M ⟶ N) :
    act i M ≫ f = (f ▷ i.ker.sheaf) ≫ act i N := by
  let a : i.ker.sheaf ⟶ 𝟙_ Y.Modules := i.ker.sheafι
  change (M ◁ a ≫ (ρ_ M).hom) ≫ f = (f ▷ i.ker.sheaf) ≫ N ◁ a ≫ (ρ_ N).hom
  rw [Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]

omit [IsClosedImmersion i] in
/-- Pulling the defining ideal inclusion back to the closed subscheme
kills the multiplication map. -/
theorem pullback_act_zero (M : Y.Modules) : (Scheme.Modules.pullback i).map (act i M) = 0 := by
  let F := Scheme.Modules.pullback i
  have hb : i.ker.comap i = ⊥ := by
    rw [← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
  have h : (i.ker.comap i).sheafι = 0 := by
    rw [hb]
    exact (Scheme.IdealSheafData.isZero_sheaf_bot (X := D)).eq_of_src _ _
  let _ : MonoidalPreadditive D.Modules := TauCeti.SheafOfModules.monoidalPreadditive D.sheaf
  unfold act
  erw [Functor.map_comp, ← Functor.OplaxMonoidal.right_unitality_hom F M,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Scheme.Modules.pullback_η, ← Scheme.IdealSheafData.pullbackSheafHom_sheafι, h]
  simp

omit [IsClosedImmersion i] in
theorem act_pushforward_zero (E : D.Modules) : act i ((pushforward i).obj E) = 0 := by
  let adj := pullbackPushforwardAdjunction i
  apply (adj.homEquiv _ E).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit, pullback_act_zero, Functor.map_zero]

/-- Annihilation can be read off from multiplication on simple tensors. -/
theorem unit_iso_of_act_zero {M : Y.Modules} [M.IsQuasicoherent] (h : act i M = 0) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) := by
  apply isIso_unit_app_of_ker_ideal_le_annihilator
  intro U r hr
  apply Module.mem_annihilator.mpr
  intro m
  have hr' : r ∈ i.ker.sections U := by rwa [i.ker.sections_eq_ideal]
  let t := i.ker.sectionMk r hr'
  have hz : (act i M).app U (tmulRight M t m) = 0 := by rw [h]; rfl
  change (ρ_ M).hom.app U ((M ◁ i.ker.sheafι).app U (tmulRight M t m)) = 0 at hz
  rw [whiskerLeft_app_tmulRight, i.ker.sheafι_app_sectionMk] at hz
  exact (rightUnitor_hom_app_tmulRight M r m).symm.trans hz

omit [IsClosedImmersion i] in
theorem act_cokernel_zero (M : Y.Modules) : act i (cokernel (act i M)) = 0 := by
  have he : Epi (cokernel.π (act i M) ▷ i.ker.sheaf) :=
    inferInstanceAs (Epi ((tensorRight i.ker.sheaf).map (cokernel.π (act i M))))
  rw [← cancel_epi (cokernel.π (act i M) ▷ i.ker.sheaf), ← act_natural, cokernel.condition, comp_zero]

def pullbackCokernelActIso (M : Y.Modules) :
    (Scheme.Modules.pullback i).obj (cokernel (act i M)) ≅ (Scheme.Modules.pullback i).obj M :=
  PreservesCokernel.iso (Scheme.Modules.pullback i) (act i M) ≪≫
    cokernelIsoOfEq (pullback_act_zero i M) ≪≫ cokernelZeroIsoTarget

/-- Restriction is exact on a short exact sequence whose middle term is
annihilated by the defining ideal. -/
theorem pullback_extension {A B T : Y.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent]
    (h : Extension A B T) (hb : act i B = 0) :
    Extension ((Scheme.Modules.pullback i).obj A) ((Scheme.Modules.pullback i).obj B)
      ((Scheme.Modules.pullback i).obj T) := by
  obtain ⟨f,g,w,hs⟩ := h
  let F := Scheme.Modules.pullback i
  let adj := pullbackPushforwardAdjunction i
  have hf : Mono f := hs.mono_f
  have hg : Epi g := hs.epi_g
  have ha : act i A = 0 := by rw [← cancel_mono f, act_natural, hb, comp_zero, zero_comp]
  have : IsIso (adj.unit.app A) := unit_iso_of_act_zero i ha
  have : IsIso (adj.unit.app B) := unit_iso_of_act_zero i hb
  have : Mono ((pushforward i).map (F.map f)) := by
    have he : adj.unit.app A ≫ (pushforward i).map (F.map f) = f ≫ adj.unit.app B :=
      (adj.unit.naturality f).symm
    rw [← (IsIso.inv_comp_eq (adj.unit.app A)).mpr he.symm]
    infer_instance
  have : (pushforward i).Faithful := pushforward_faithful i
  have hm : Mono (F.map f) := (pushforward i).mono_of_mono_map (inferInstance : Mono ((pushforward i).map (F.map f)))
  exact ⟨F.map f, F.map g, by rw [← F.map_comp, w, F.map_zero],
    ShortComplex.ShortExact.mk' (hs.exact.map_of_epi_of_preservesCokernel F hs.epi_g
      inferInstance) hm (inferInstance : Epi (F.map g))⟩

end DKInequality.CartierRestriction
