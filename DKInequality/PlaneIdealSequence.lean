module

public import DKInequality.FourfoldPlaneObject
public import Mathlib.CategoryTheory.Abelian.CommSq
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! The ideal sequence of an intersection of two divisors. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open scoped MonoidalCategory

@[expose] public section
noncomputable section
namespace DKInequality.IdealPair

variable {X : Scheme.{0}} {I J K : X.IdealSheafData}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem local_member {U : X.Opens} (s : Γ(X, U))
    (h : ∀ (V : X.affineOpens) (i : V.val ⟶ U), X.presheaf.map i.op s ∈ K.ideal V) :
    s ∈ K.sections U := by
  refine K.mem_sections_of_forall_exists fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  refine ⟨V, homOfLE hle, hxV, ?_⟩
  rw [K.sections_eq_ideal ⟨V, hV⟩]
  exact h _ _

def inclusion (h : I ≤ J) : I.sheaf ⟶ J.sheaf :=
  J.sheafLift I.sheafι fun U t ↦ local_member _ fun V i ↦ by
    apply h V
    rw [← I.sections_eq_ideal]
    exact I.map_mem_sections i (I.sheafι_app_mem U t)

@[simp, reassoc]
theorem inclusion_ι (h : I ≤ J) : inclusion h ≫ J.sheafι = I.sheafι :=
  sheafLift_ι _ _ _

theorem intersection_square (I J : X.IdealSheafData) :
    IsPullback (inclusion (inf_le_left : I ⊓ J ≤ I)) (inclusion inf_le_right)
      (inclusion (le_sup_left : I ≤ I ⊔ J)) (inclusion (le_sup_right : J ≤ I ⊔ J)) := by
  apply IsPullback.mk'
  · rw [← cancel_mono (I ⊔ J).sheafι]
    simp only [Category.assoc, inclusion_ι]
  · intro T a b h _
    rw [← cancel_mono (I ⊓ J).sheafι, ← inclusion_ι (inf_le_left : I ⊓ J ≤ I),
      ← Category.assoc, ← Category.assoc, h]
  intro T a b h
  have hw : a ≫ I.sheafι = b ≫ J.sheafι := by
    simpa only [Category.assoc, inclusion_ι] using congrArg (· ≫ (I ⊔ J).sheafι) h
  have hm : ∀ U t, Scheme.Modules.Hom.app (a ≫ I.sheafι) U t ∈ (I ⊓ J).sections U := by
    intro U t
    apply local_member
    intro V i
    constructor
    · rw [← I.sections_eq_ideal]
      exact I.map_mem_sections i (I.sheafι_app_mem U (Scheme.Modules.Hom.app a U t))
    · rw [← J.sections_eq_ideal, hw]
      exact J.map_mem_sections i (J.sheafι_app_mem U (Scheme.Modules.Hom.app b U t))
  refine ⟨(I ⊓ J).sheafLift _ hm, ?_, ?_⟩
  · rw [← cancel_mono I.sheafι, Category.assoc, inclusion_ι, sheafLift_ι]
  · rw [← cancel_mono J.sheafι, Category.assoc, inclusion_ι, sheafLift_ι, hw]

theorem short_exact (I J : X.IdealSheafData) :
    (intersection_square I J).shortComplex'.ShortExact := by
  have h := intersection_square I J
  refine { exact := h.exact_shortComplex', mono_f := h.mono_shortComplex'_f, epi_g := ?_ }
  let f := inclusion (le_sup_left : I ≤ I ⊔ J)
  let g := inclusion (le_sup_right : J ≤ I ⊔ J)
  change Epi (biprod.desc f (-g))
  apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
  intro U hU t
  let V : X.affineOpens := ⟨U, hU⟩
  have ht := (I ⊔ J).sheafι_app_mem U t
  rw [(I ⊔ J).sections_eq_ideal V, ideal_sup, Pi.sup_apply] at ht
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ht
  let A := I.sectionMk (U := U) a (by rw [I.sections_eq_ideal V]; exact ha)
  let B := J.sectionMk (U := U) b (by rw [J.sections_eq_ideal V]; exact hb)
  let l : I.sheaf ⟶ I.sheaf ⊞ J.sheaf := biprod.inl
  let r : J.sheaf ⟶ I.sheaf ⊞ J.sheaf := biprod.inr
  refine ⟨Scheme.Modules.Hom.app l U A + Scheme.Modules.Hom.app (-r) U B, ?_⟩
  apply (I ⊔ J).sheafι_app_injective U
  have h₁ : l ≫ biprod.desc f (-g) ≫ (I ⊔ J).sheafι = I.sheafι := by simp [l, f]
  have h₂ : (-r) ≫ biprod.desc f (-g) ≫ (I ⊔ J).sheafι = J.sheafι := by simp [r, g]
  rw [map_add, map_add, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, h₁,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, h₂]
  dsimp only [A, B]
  rw [sheafι_app_sectionMk, sheafι_app_sectionMk]
  exact hab

end DKInequality.IdealPair

namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel
open DKInequality.IdealPair
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The two row ideals give the required Koszul resolution if the rows
meet regularly and each ideal has the row direction line bundle. -/
theorem localPlaneKoszul_of_ideals (B : AbelianFourfoldModel)
    {T : Scheme.{0}} (j : T ⟶ B.X.scheme) [IsOpenImmersion j] [CompactSpace T] [T.IsSeparated]
    (u : Proj (projectiveGrading ℂ 2) ⟶ T) [IsClosedImmersion u] (hu : u ≫ j = B.vertexPlane)
    (I J : T.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (h : I ⊔ J = u.ker) (hm : I ⊓ J = I * J)
    (a : I.sheaf ≅ (B.directionLine j).obj) (b : J.sheaf ≅ (B.directionLine j).obj) :
    B.HasLocalPlaneKoszul := by
  apply B.localPlaneKoszul_of_resolution j u hu
    (intersection_square I J).shortComplex' (short_exact I J)
  · have e := hI.toInvertibleSheaf.tensorProductObjIso hJ.toInvertibleSheaf
    rw [InvertibleSheaf.tensorProduct_obj, IsEffectiveCartier.toInvertibleSheaf_obj,
      IsEffectiveCartier.toInvertibleSheaf_obj] at e
    exact eqToIso (congrArg Scheme.IdealSheafData.sheaf hm) ≪≫
      (tensorProductSheafIso I hJ).symm ≪≫ e ≪≫ (a ⊗ᵢ b)
  · exact biprod.mapIso a b
  · exact eqToIso (congrArg Scheme.IdealSheafData.sheaf h)

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
