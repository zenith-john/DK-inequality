module

public import DKInequality.CartierRestrictionAux
import all DKInequality.SupportedDevissage
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-! A criterion for a map to be the kernel of restriction to a closed subscheme.
On an affine cover it suffices that the map be multiplication by a generator
of the ideal in local frames, with that generator regular on coefficients. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

public section
noncomputable section
namespace DKInequality.ThreefoldProjChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private theorem kernelSection {X : Scheme.{0}} {M N : X.Modules}
    (f : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) (hx : Scheme.Modules.Hom.app f U x = 0) :
    ∃ z : Γ(kernel f, U), Scheme.Modules.Hom.app (kernel.ι f) U z = x := by
  let F := Scheme.Modules.sectionsFunctor U
  have : PreservesFiniteLimits F := by
    change PreservesFiniteLimits ((_root_.SheafOfModules.forget X.ringCatSheaf) ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.obj (Opposite.op U))
    infer_instance
  let d := PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)
  let y : LinearMap.ker (F.map f).hom := ⟨x, hx⟩
  refine ⟨d.inv y, ?_⟩
  have h : d.hom ≫ ModuleCat.ofHom (LinearMap.ker (F.map f).hom).subtype = F.map (kernel.ι f) := by
    dsimp only [d, Iso.trans_hom]
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have h' : d.inv ≫ F.map (kernel.ι f) = ModuleCat.ofHom (LinearMap.ker (F.map f).hom).subtype := by
    rw [← h, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h' y


variable {X T : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  (hc : IsOpenCover U) (ha : ∀ j, IsAffineOpen (U j))
  {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

include hc ha in
private theorem iso_of_cover (f : M ⟶ N) (h : ∀ j, Function.Bijective (f.app (U j))) :
    IsIso f := by
  refine (isIso_iff_of_isOpenCover hc f).mpr fun j ↦ ?_
  have : IsAffine (U j).toScheme := ha j
  apply isIso_of_bijective_sectionsFunctor_map_top
  let a := (U j).ι.pullbackSectionsLE M (U j) ⊤ (by simp)
  let b := (U j).ι.pullbackSectionsLE N (U j) ⊤ (by simp)
  have h₁ : Function.Bijective a := bijective_pullbackSectionsLE_ι M (U j) _ rfl
  have h₂ : Function.Bijective b := bijective_pullbackSectionsLE_ι N (U j) _ rfl
  let g := ((Scheme.Modules.pullback (U j).ι).map f).app ⊤
  have ht : g ∘ a = b ∘ f.app (U j) := funext fun x ↦
    (U j).ι.pullbackSectionsLE_naturality M (U j) ⊤ _ f x
  have hb : Function.Bijective (g ∘ a) := ht.symm ▸ h₂.comp (h j)
  exact ⟨hb.injective.of_comp_right h₁.surjective, hb.surjective.of_comp⟩

omit [M.IsQuasicoherent] [N.IsQuasicoherent] in
private theorem kernel_inj (f : M ⟶ N) (V : X.Opens) :
    Function.Injective ((kernel.ι f).app V) := by
  have hg := (SheafOfModules.evaluation X.ringCatSheaf (.op V)).map_mono (kernel.ι f)
  exact (ModuleCat.mono_iff_injective _).mp hg

include hc ha in
private theorem zero_of_cover (f : M ⟶ N) (h : ∀ j, ∀ x, f.app (U j) x = 0) : f = 0 := by
  have : IsIso (kernel.ι f) := iso_of_cover hc ha _ fun j ↦
    ⟨kernel_inj f _, fun x ↦ kernelSection f _ x (h j x)⟩
  rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]

private theorem restriction_zero (i : T ⟶ X) [IsClosedImmersion i] (N : X.Modules)
    [N.IsQuasicoherent] (V : X.affineOpens) (r : Γ(X, V))
    (hr : i.ker.ideal V = Ideal.span {r}) (x : Γ(N, V)) :
    ((pullbackPushforwardAdjunction i).unit.app N).app V.val x = 0 ↔
      ∃ y : Γ(N, V), r • y = x := by
  let := (i.app V).hom.toAlgebra
  have he : LinearMap.ker (TensorProduct.mk Γ(X, V) Γ(T, i ⁻¹ᵁ V) Γ(N, V) 1) =
      RingHom.ker (i.app V).hom • ⊤ :=
    TensorProduct.ker_mk_one_of_surjective (R := Γ(X, V)) (S := Γ(T, i ⁻¹ᵁ V))
      (M := Γ(N, V)) (i.app_surjective V V.property)
  rw [← i.ker_apply V, hr, Submodule.ideal_span_singleton_smul] at he
  have hm := (show x ∈ LinearMap.ker (TensorProduct.mk Γ(X, V) Γ(T, i ⁻¹ᵁ V) Γ(N, V) 1) ↔
      ∃ y : Γ(N, V), r • y = x by
    rw [he, Submodule.mem_smul_pointwise_iff_exists]
    simp)
  rw [LinearMap.mem_ker] at hm
  let e := (i.pullbackSectionsEquiv N V.property (V.property.preimage i)).symm
  have hx : e (i.pullbackSections N V x) =
      TensorProduct.mk Γ(X, V) Γ(T, i ⁻¹ᵁ V) Γ(N, V) 1 x :=
    i.pullbackSectionsEquiv_symm_pullbackSections N V.property (V.property.preimage i) x
  rw [← hx, ← e.map_zero, e.injective.eq_iff, i.pullbackSections_apply] at hm
  exact hm

include hc ha in
theorem extension_of_local_multiplication (i : T ⟶ X) [IsClosedImmersion i] (f : M ⟶ N)
    (h : ∀ j, ∃ (r : Γ(X, U j)) (e : Γ(M, U j) ≃ₗ[Γ(X, U j)] Γ(N, U j)),
      i.ker.ideal ⟨U j, ha j⟩ = Ideal.span {r} ∧
      Function.Injective (fun x : Γ(M, U j) ↦ r • x) ∧
      ∀ x, f.app (U j) x = r • e x) :
    CartierRestriction.Extension M N ((pushforward i).obj ((Scheme.Modules.pullback i).obj N)) := by
  let g : N ⟶ (pushforward i).obj ((Scheme.Modules.pullback i).obj N) :=
    (pullbackPushforwardAdjunction i).unit.app N
  have : Epi g := DKInequality.restriction_epi i N
  have he (j) (y : Γ(N, U j)) : g.app (U j) y = 0 ↔ ∃ x, f.app (U j) x = y := by
    obtain ⟨r, e, hr, _, hf⟩ := h j
    refine (restriction_zero i N ⟨_, ha j⟩ r hr y).trans ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨e.symm z, by rw [hf, e.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (hf x).symm⟩
  have hw : f ≫ g = 0 := zero_of_cover hc ha _ fun j x ↦
    (he j (f.app (U j) x)).mpr ⟨x, rfl⟩
  let l := kernel.lift g f hw
  have hl (j) (x : Γ(M, U j)) : (kernel.ι g).app (U j) (l.app (U j) x) = f.app (U j) x :=
    congrArg (fun a ↦ a.app (U j) x) (kernel.lift_ι g f hw)
  have : IsIso l := by
    apply iso_of_cover hc ha
    intro j
    obtain ⟨r,e,hr,hi,hf⟩ := h j
    constructor
    · intro x y hxy
      apply hi
      apply e.injective
      rw [_root_.map_smul, _root_.map_smul, ← hf, ← hf, ← hl, ← hl, hxy]
    · intro z
      have hz : g.app (U j) ((kernel.ι g).app (U j) z) = 0 :=
        congrArg (fun a ↦ a.app (U j) z) (kernel.condition g)
      obtain ⟨x,hx⟩ := (he j _).mp hz
      exact ⟨x, kernel_inj g _ ((hl j x).trans hx)⟩
  have hs : (ShortComplex.mk _ _ (kernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  exact CartierRestriction.Extension.transport ⟨_, _, _, hs⟩ (asIso l).symm
    (Iso.refl _) (Iso.refl _)

end DKInequality.ThreefoldProjChart