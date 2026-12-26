module

public import DKInequality.FourfoldFiniteSupport
import all DKInequality.FourfoldProductVertexFinite
import Mathlib.Topology.JacobsonSpace

/-! Reduction of the support argument to the six maps to the elliptic curve. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData

public section
noncomputable section
namespace DKInequality.ProjectiveFourfold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

local notation "E" => baseEllipticCurve.toScheme
local notation "e" => baseEllipticCurve.toOver.hom
local notation "A" => fourfoldAbelianBase.toScheme
local notation "a" => fourfoldAbelianBase.toOver.hom

private theorem prodSectionSnd_over (G H : AbelianVariety ℂ) :
    prodSectionSnd G H ≫ H.toOver.hom = (G.prod H).toOver.hom := by
  rw [← prodSectionFst_over, prodSectionSnd, prodSectionFst, Category.assoc, Category.assoc,
    pullback.condition]

theorem abelianProductFactor_over (j : Fin 2 × Fin 3) :
    abelianProductFactor j ≫ e = a := by
  unfold abelianProductFactor
  dsimp only
  split_ifs <;> simp only [Category.assoc, prodSectionFst_over, prodSectionSnd_over, threefoldAbelianBase, fourfoldAbelianBase]

theorem finite_abelian_support {s : Set (A)} (hs : IsClosed s)
    (hf : ∀ j, (abelianProductFactor j '' s).Finite) : s.Finite := by
  have hp (j : Fin 2 × Fin 3) : IsProper (abelianProductFactor j) := by
    have : IsProper (abelianProductFactor j ≫ e) := by rw [abelianProductFactor_over]; infer_instance
    exact IsProper.of_comp _ (e)
  let D (j : Fin 2 × Fin 3) := vanishingIdeal (X := E)
    ⟨abelianProductFactor j '' s, (abelianProductFactor j).isClosedMap _ hs⟩
  have hD (j) : ((D j).support : Set (E)) = abelianProductFactor j '' s := rfl
  have hFinite (j) : IsFinite ((D j).subschemeι ≫ e) := by
    have h : (Set.range (D j).subschemeι).Finite := by
      rw [range_subschemeι, hD]
      exact hf j
    have : Finite (Set.range (D j).subschemeι) := h
    have : Finite (D j).subscheme := Finite.of_injective
      (fun z ↦ (⟨(D j).subschemeι z, Set.mem_range_self z⟩ : Set.range (D j).subschemeι))
      (fun _ _ hz ↦ (D j).subschemeι.isClosedEmbedding.injective (congrArg (fun z : Set.range (D j).subschemeι ↦ z.val) hz))
    have : LocallyQuasiFinite ((D j).subschemeι ≫ e) :=
      LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
    exact IsFinite.of_locallyQuasiFinite _
  refine (finite_abelianProductFactor_locus D).subset fun y hy j ↦ ?_
  exact Set.mem_image_of_mem (abelianProductFactor j) hy

private theorem stalk_nonzero {X : Scheme.{0}} (M : X.Modules) [M.IsQuasicoherent]
    (x : X) (hx : Nontrivial (M.presheaf.stalk x)) : ¬ IsZero M := by
  intro h
  obtain ⟨U,hU,hxU,-⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := M.isLocalizedModule_germₗ ⟨x,hxU⟩ hU
  let := M.moduleSectionStalk (U := U) ⟨x,hxU⟩
  have hp : hU.primeIdealOf ⟨x,hxU⟩ ∈ Module.support Γ(X,U) Γ(M,U) :=
    Module.mem_support_iff.mpr
      ((IsLocalizedModule.iso (hU.primeIdealOf ⟨x,hxU⟩).asIdeal.primeCompl
        (M.germₗ ⟨x,hxU⟩)).toEquiv.nontrivial_congr.mpr hx)
  have : Nontrivial Γ(M,U) := Module.nonempty_support_iff.mp ⟨_,hp⟩
  obtain ⟨s,hs⟩ := exists_ne (0 : Γ(M,U))
  exact hs (congrArg (fun f : M ⟶ M ↦ f.app U s) (h.eq_of_src (𝟙 M) 0))

local instance assemblyDerived (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

local instance assemblyLinear (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

namespace AbelianFourfoldModel

variable (B : AbelianFourfoldModel) (m : ℕ)
local notation "Ym" => projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
local notation "g" => B.productTargetToBase m

theorem productTarget_over : g ≫ a = (Ym).toBase := by
  rw [productTargetToBase, targetToBase, imageToBase, Category.assoc, Category.assoc,
    Category.assoc]
  rfl

theorem finiteFiberSupport_of_elliptic (Q : CoherentDerived (Ym).scheme)
    (h : ∀ j n, ((g ≫ abelianProductFactor j) ''
      {y | Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk y)}).Finite) :
    FiniteFiberSupport (Ym) g Q := by
  have : (Ym).scheme.IsProjectiveOver ℂ := (Ym).projective
  have : IsProper (Ym).toBase := Scheme.IsProjectiveOver.isProper ℂ
  have : IsProper (g ≫ a) := by rw [productTarget_over]; infer_instance
  have : IsProper (g) := IsProper.of_comp _ (a)
  have : JacobsonSpace (A) := LocallyOfFiniteType.jacobsonSpace (a)
  let M (n : ℤ) := (homologyFunctor _ n).obj Q.obj
  have hM (n) : (M n).IsFinitePresentation := Q.property.2 n
  let S (n : ℤ) := {y | Nontrivial ((M n).presheaf.stalk y)}
  have hc (n) : IsClosed (g '' S n) := by
    apply (g).isClosedMap
    apply (M n).isClosed_setOf_nontrivial_stalk
    intro U
    have := (M n).finitePresentation_sections_of_isAffineOpen U U.property
    infer_instance
  have hf (n) : (g '' S n).Finite := by
    apply finite_abelian_support (hc n)
    intro j
    rw [Set.image_image]
    exact h j n
  obtain ⟨l,r,hb⟩ := Q.property.1
  let s := ⋃ n ∈ Set.Icc l r, g '' S n
  have hs : s.Finite := (Set.finite_Icc l r).biUnion (fun n _ ↦ hf n)
  have hsc : IsClosed s := (Set.finite_Icc l r).isClosed_biUnion (fun n _ ↦ hc n)
  refine ⟨s, hs, ?_, ?_⟩
  · intro x hx
    have : Finite s := hs
    have : JacobsonSpace s := JacobsonSpace.of_isClosedEmbedding hsc.isClosedEmbedding_subtypeVal
    simpa only [Set.image_singleton] using
      hsc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := (⟨x,hx⟩ : s)))
  · intro n y hy
    have hn : n ∈ Set.Icc l r := by
      by_contra hnr
      exact stalk_nonzero (M n) y hy (hb n (by simp only [Set.mem_Icc] at hnr; omega))
    exact Set.mem_biUnion hn (Set.mem_image_of_mem _ hy)

end AbelianFourfoldModel
end DKInequality.ProjectiveFourfold
