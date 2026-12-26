module

public import DKInequality.ThreefoldNegativePowers
public import DKInequality.ThreefoldDerivedExcision
public import DKInequality.FourfoldPunctureSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! The Koszul sequence of two sections generating a line bundle. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules DKInequality.ProjectiveFourfold

public section
noncomputable section
namespace DKInequality.ThreefoldNegativePowers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Matrix

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {R A B : C} (F : C ⥤ D) [F.Additive] [PreservesLimits F]

/-- A local matrix with invertible complementary components is exact. -/
private theorem matrix_local (f : R ⟶ A ⊞ A) (g : A ⊞ A ⟶ B) (w : f ≫ g = 0)
    (p q : A ⊞ A ⟶ A) (u v : A ⟶ A ⊞ A) (hp : p ≫ u + q ≫ v = 𝟙 _)
    (hf : IsIso (F.map (f ≫ p))) (hg : Mono (F.map (v ≫ g))) :
    IsIso (F.map (kernel.lift g f w)) := by
  let i := kernel.ι g
  let k := kernel.lift g f w
  have hk : k ≫ i = f := kernel.lift_ι _ _ _
  have hi : i ≫ g = 0 := kernel.condition _
  have h : Mono (F.map (i ≫ p)) := by
    refine Preadditive.mono_of_cancel_zero _ fun a ha ↦ ?_
    have he : a ≫ F.map i = a ≫ F.map (i ≫ q) ≫ F.map v := by
      calc
        _ = a ≫ F.map (i ≫ (p ≫ u + q ≫ v)) := by rw [hp, Category.comp_id]
        _ = _ := by
          rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc i q v,
            F.map_add, F.map_comp (i ≫ p) u, F.map_comp (i ≫ q) v,
            Preadditive.comp_add, ← Category.assoc, ha, zero_comp, zero_add]
    have hz : a ≫ F.map (i ≫ q) = 0 := by
      rw [← cancel_mono (F.map (v ≫ g)), F.map_comp v g, Category.assoc,
        ← Category.assoc _ (F.map v), ← Category.assoc a, ← he, Category.assoc, ← F.map_comp, hi,
        F.map_zero, comp_zero, zero_comp]
    rw [← cancel_mono (F.map i), he, ← Category.assoc, hz, zero_comp, zero_comp]
  have his : IsIso (F.map k ≫ F.map (i ≫ p)) := by
    rw [← F.map_comp, ← Category.assoc, hk]
    exact hf
  let r := F.map (i ≫ p) ≫ inv (F.map k ≫ F.map (i ≫ p))
  have hr : F.map k ≫ r = 𝟙 _ := by unfold r; rw [← Category.assoc, IsIso.hom_inv_id]
  have hr' : r ≫ F.map k = 𝟙 _ := by
    rw [← cancel_mono (F.map (i ≫ p)), Category.assoc]
    unfold r
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨r, hr, hr'⟩

end Matrix

variable {X : Scheme.{0}} {L : InvertibleSheaf X}

/-- The hyperplane on the chosen elliptic curve has a basepoint-free pencil. -/
theorem elliptic_pencil :
    ∃ s t : LineSection baseEllipticHyperplane, lineSectionOpen s ⊔ lineSectionOpen t = ⊤ := by
  obtain ⟨_,s,d,_,hs⟩ := elliptic_punctureSections
  refine ⟨s 0, s 1, top_unique fun x _ ↦ ?_⟩
  obtain ⟨hd,_,hx,_⟩ := hs x
  rcases show d x = 0 ∨ d x = 1 by omega with h | h
  · exact Or.inl (h ▸ hx)
  · exact Or.inr (h ▸ hx)

private theorem section_iso (s : LineSection L) :
    IsIso ((restrictFunctor (lineSectionOpen s).ι).map s) := by
  have : SheafOfModules.isInvertible X L.obj := L.property
  refine isIso_restrictFunctor_map_of_isIso_app s _ fun V hV ↦ ?_
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hv : V ≤ L.obj.nonvanishingLocus (s.app V (1 : Γ(X,V))) := by
    rw [lineSectionOpen_restrict]; exact le_inf le_rfl hV
  have he : (fun a : Γ(X,V) ↦ s.app V a) =
      fun a : Γ(X,V) ↦ a • s.app V (1 : Γ(X,V)) := by
    funext a
    rw [← Hom.app_smul, unit_smul_eq_mul, mul_one]
  change Function.Bijective (fun a : Γ(X,V) ↦ s.app V a)
  rw [he]
  exact ⟨injective_smul_of_le_nonvanishingLocus hv, surjective_smul_of_le_nonvanishingLocus hv⟩

private theorem left_iso (s : LineSection L) :
    IsIso ((restrictFunctor (lineSectionOpen s).ι).map ((tensorLeft L.obj).map s)) := by
  have : SheafOfModules.isInvertible X L.obj := L.property
  let j := (lineSectionOpen s).ι
  have : IsIso ((Scheme.Modules.pullback j).map s) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) s).mp (section_iso s)
  apply (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) _).mpr
  exact (NatIso.isIso_map_iff (pullbackTensorLeftIso j L.obj) s).mpr
    (inferInstanceAs (IsIso ((tensorLeft _).map ((Scheme.Modules.pullback j).map s))))

private theorem right_iso (s : LineSection L) :
    IsIso ((restrictFunctor (lineSectionOpen s).ι).map ((tensorRight L.obj).map s)) := by
  have : SheafOfModules.isInvertible X L.obj := L.property
  let j := (lineSectionOpen s).ι
  have : IsIso ((Scheme.Modules.pullback j).map s) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) s).mp (section_iso s)
  apply (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) _).mpr
  exact (NatIso.isIso_map_iff (pullbackTensorRightIso j L.obj) s).mpr
    (inferInstanceAs (IsIso ((tensorRight _).map ((Scheme.Modules.pullback j).map s))))

/-- The short exact pencil sequence with its specified first map. -/
theorem pencil_exact (s t : LineSection L) (hst : lineSectionOpen s ⊔ lineSectionOpen t = ⊤) :
    ∃ (g : L.obj ⊞ L.obj ⟶ L.obj ⊗ L.obj) (w : biprod.lift s t ≫ g = 0),
      (ShortComplex.mk _ _ w).ShortExact := by
  let f := biprod.lift s t
  let a : L.obj ⟶ L.obj ⊗ L.obj := (ρ_ L.obj).inv ≫ (tensorLeft L.obj).map t
  let b : L.obj ⟶ L.obj ⊗ L.obj := (λ_ L.obj).inv ≫ (tensorRight L.obj).map s
  let g := biprod.desc a (-b)
  have w : f ≫ g = 0 := by
    rw [show f ≫ g = s ≫ a + t ≫ (-b) from biprod.lift_desc, Preadditive.comp_neg]
    rw [← sub_eq_add_neg, sub_eq_zero]
    change s ≫ (ρ_ L.obj).inv ≫ L.obj ◁ t = t ≫ (λ_ L.obj).inv ≫ s ▷ L.obj
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, unitors_inv_equal,
      ← tensorHom_def, ← tensorHom_def']
  let U (x : Bool) := if x then lineSectionOpen s else lineSectionOpen t
  have hc : iSup U = ⊤ := by simp [U, iSup_bool_eq, hst]
  let F (x : Bool) := restrictFunctor (U x).ι
  have h₁ : IsIso ((F true).map (f ≫ biprod.fst)) := by
    unfold f; rw [biprod.lift_fst]; exact section_iso s
  have h₂ : IsIso ((F false).map (f ≫ biprod.snd)) := by
    unfold f; rw [biprod.lift_snd]; exact section_iso t
  have h₃ : IsIso ((F false).map (biprod.inl ≫ g)) := by
    have : IsIso ((F false).map ((tensorLeft L.obj).map t)) := left_iso t
    unfold g a
    rw [biprod.inl_desc, Functor.map_comp]; infer_instance
  have h₄ : Mono ((F true).map (biprod.inr ≫ g)) ∧ Epi ((F true).map (biprod.inr ≫ g)) := by
    have : IsIso ((F true).map ((tensorRight L.obj).map s)) := right_iso s
    unfold g b
    rw [biprod.inr_desc, Functor.map_neg, Functor.map_comp]
    constructor <;> infer_instance
  have : Epi g := by
    refine ⟨fun r r' e ↦ CoherentDerived.eq_of_restrict_eq U hc r r' fun x ↦ ?_⟩
    have hg : Epi ((F x).map g) := by
      cases x with
      | false =>
        rw [Functor.map_comp] at h₃
        exact epi_of_epi ((F false).map biprod.inl) _
      | true =>
        obtain ⟨_, ht⟩ := h₄
        rw [Functor.map_comp] at ht
        exact epi_of_epi ((F true).map biprod.inr) _
    change (F x).map r = (F x).map r'
    rw [← cancel_epi ((F x).map g), ← Functor.map_comp, ← Functor.map_comp, e]
  let k := kernel.lift g f w
  have : IsIso k := by
    refine CoherentDerived.isIso_of_restrict U hc k fun x ↦ ?_
    cases x with
    | true =>
      exact matrix_local (F true) f g w biprod.fst biprod.snd biprod.inl biprod.inr
        biprod.total h₁ h₄.1
    | false =>
      exact matrix_local (F false) f g w biprod.snd biprod.fst biprod.inr biprod.inl
        ((add_comm _ _).trans biprod.total) h₂ inferInstance
  have he : k ≫ kernel.ι g = f := kernel.lift_ι _ _ _
  have : Mono f := by rw [← he]; infer_instance
  have hh : IsLimit (KernelFork.ofι f w) := KernelFork.IsLimit.ofι f w
    (fun v hv ↦ kernel.lift g v hv ≫ inv k)
    (fun v hv ↦ by rw [← he, Category.assoc, IsIso.inv_hom_id_assoc, kernel.lift_ι])
    (fun _ _ _ h ↦ by rw [← cancel_mono f, h, ← he, Category.assoc, IsIso.inv_hom_id_assoc,
      kernel.lift_ι])
  exact ⟨g,w,{ exact := ShortComplex.exact_of_f_is_kernel _ hh
               mono_f := inferInstanceAs (Mono f)
               epi_g := inferInstanceAs (Epi g) }⟩

end DKInequality.ThreefoldNegativePowers
