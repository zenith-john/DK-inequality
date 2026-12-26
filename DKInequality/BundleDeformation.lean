module

public import DKInequality.InfinitesimalTwist
public import DKInequality.ManuscriptStatements
import all DKInequality.ExceptionalTwist

/-! A deformation bound using an extension of a bundle by the structure sheaf. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MonoidalCategory

public section
noncomputable section
namespace DKInequality.InfinitesimalTwist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance tensorPreadditive (X : Scheme.{0}) : MonoidalPreadditive X.Modules :=
  TauCeti.SheafOfModules.monoidalPreadditive X.sheaf

variable {X : Scheme.{0}}

theorem split_affine_bundle [IsAffine X] (V W : FiniteLocallyFreeSheaf X)
    (b : V.obj ⟶ W.obj) [Epi b] : IsSplitEpi b := by
  let _ := FiniteLocallyFreeSheaf.exactPairingDualObj W
  let D := W.dual.obj
  let adj := tensorLeftAdjunction D W.obj
  let f := (tensorLeft D).map b
  have : Epi f := by unfold f; infer_instance
  have : ((tensorLeft D).obj V.obj).IsFinitePresentation := (W.dual ⊗ V).property.2
  have : ((tensorLeft D).obj W.obj).IsFinitePresentation := (W.dual ⊗ W).property.2
  let u := adj.homEquiv _ _ (ρ_ W.obj).hom
  obtain ⟨s,hs⟩ := f.app_surjective_of_epi_of_isAffineOpen ⊤ (isAffineOpen_top X)
    ((D ⊗ W.obj).unitHomEquivTop u)
  let l := (D ⊗ V.obj).unitHomEquivTop.symm s
  have hl : l ≫ f = u := by
    apply (D ⊗ W.obj).unitHomEquivTop.injective
    rw [unitHomEquivTop_comp, show (D ⊗ V.obj).unitHomEquivTop l = s from
      Equiv.apply_symm_apply _ _]
    exact hs
  let g := (adj.homEquiv _ _).symm l
  have hg : g ≫ b = (ρ_ W.obj).hom := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, show adj.homEquiv _ _ g = l from
      Equiv.apply_symm_apply _ _]
    exact hl
  exact IsSplitEpi.mk' ⟨(ρ_ W.obj).inv ≫ g, by rw [Category.assoc, hg, Iso.inv_hom_id]⟩

theorem extension_tensor (V W : FiniteLocallyFreeSheaf X)
    (a : 𝟙_ X.Modules ⟶ V.obj) (b : V.obj ⟶ W.obj) (w : a ≫ b = 0)
    (hs : (ShortComplex.mk a b w).ShortExact) (M : X.Modules) :
    ((ShortComplex.mk a b w).map (tensorRight M)).ShortExact := by
  let S := ShortComplex.mk a b w
  let G (U : X.affineOpens) := Scheme.Modules.pullback U.val.ι
  have hG : JointlyReflectIsomorphisms G :=
    ⟨fun f _ ↦ (isIso_iff_of_isOpenCover (iSup_affineOpens_eq_top X) f).mpr
      fun U ↦ inferInstance⟩
  apply (hG.shortExact_iff _).mpr
  intro U
  have : IsAffine U.val := U.property
  let F := G U
  have hu : (S.map F).ShortExact := hs.map_of_exact F
  have : Epi (F.map b) := hu.epi_g
  have : IsSplitEpi (F.map b) := split_affine_bundle
    ⟨F.obj V.obj, isLocallyFree_pullback U.val.ι V.obj, isFinitePresentation_pullback U.val.ι V.obj⟩
    ⟨F.obj W.obj, isLocallyFree_pullback U.val.ι W.obj, isFinitePresentation_pullback U.val.ι W.obj⟩
    (F.map b)
  let s : (S.map F).Splitting := ShortComplex.Splitting.ofExactOfSection (S.map F)
    hu.exact (section_ (F.map b)) (IsSplitEpi.id _) hu.mono_f
  let e : (S.map (tensorRight M)).map F ≅ (S.map F).map (tensorRight (F.obj M)) :=
    ShortComplex.isoMk (asIso (Functor.OplaxMonoidal.δ F _ M))
      (asIso (Functor.OplaxMonoidal.δ F _ M)) (asIso (Functor.OplaxMonoidal.δ F _ M))
      (Functor.OplaxMonoidal.δ_natural_left F a M)
      (Functor.OplaxMonoidal.δ_natural_left F b M)
  exact ShortComplex.shortExact_of_iso e.symm (s.map _).shortExact

local instance twistDerived (Y : Scheme.{0}) : HasDerivedCategory Y.Modules :=
  HasDerivedCategory.standard Y.Modules

local instance twistLinear (Y : Scheme.{0}) [Y.Over (Spec (.of ℂ))] : Linear ℂ Y.Modules :=
  schemeGroundFieldLinear (Y ↘ Spec (.of ℂ))

private def tensorMap [X.Over (Spec (.of ℂ))] (W : X.Modules) :
    (𝟙_ X.Modules ⟶ W) →ₗ[ℂ] (tensorLeft (𝟙_ X.Modules) ⟶ tensorLeft W) where
  toFun f := (tensoringLeft X.Modules).map f
  map_add' f g := by
    apply NatTrans.ext
    funext M
    exact (tensorRight M).map_add
  map_smul' r f := by
    apply NatTrans.ext
    funext M
    have := tensorLeft_ground_linear ℂ M
    have : (tensorRight M).Linear ℂ :=
      Functor.linear_of_iso _ (BraidedCategory.tensorLeftIsoTensorRight M)
    exact (tensorRight M).map_smul r f

/-- Detect d independent deformation classes on a single cohomology
sheaf via the lifting problem for a vector bundle extension. -/
theorem bundle_le_self_ext (Y : SmoothProjectiveComplex 3)
    (V W : FiniteLocallyFreeSheaf Y.scheme)
    (a : 𝟙_ Y.scheme.Modules ⟶ V.obj) (b : V.obj ⟶ W.obj) (w : a ≫ b = 0)
    (hs : (ShortComplex.mk a b w).ShortExact)
    {d : ℕ} (u : (Fin d → ℂ) →ₗ[ℂ] (𝟙_ Y.scheme.Modules ⟶ W.obj))
    (P : CoherentDerived Y.scheme) (n : ℤ)
    (hu : let M := (homologyFunctor _ n).obj P.obj
          ∀ x, Lifts (u x ▷ M) (b ▷ M) → x = 0) :
    d ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧) := by
  have : Y.scheme.IsProjectiveOver ℂ := Y.projective
  have : SmoothOfRelativeDimension 3 (Y.scheme ↘ Spec (.of ℂ)) := Y.smoothDimension
  have hf := (coherent_homFinite ℂ 3 (by decide) P P).1 1
  let r := shiftedHomEquiv ℂ (coherentDerivedInclusion Y.scheme)
    (boundedCoherentProperty Y.scheme).fullyFaithfulι P P 1
  rw [r.finrank_eq]
  have := ExceptionalTwist.tensor_preservesHomology V
  have := ExceptionalTwist.tensor_preservesHomology W
  have : (tensorLeft (𝟙_ Y.scheme.Modules)).PreservesHomology :=
    ExceptionalTwist.tensor_preservesHomology (𝟙_ (FiniteLocallyFreeSheaf Y.scheme))
  exact le_self_ext ((tensoringLeft Y.scheme.Modules).map a)
    ((tensoringLeft Y.scheme.Modules).map b) (leftUnitorNatIso Y.scheme.Modules)
    (fun N ↦ ((ShortComplex.mk a b w).map (tensorRight N)).zero)
    (extension_tensor V W a b w hs) ((tensorMap W.obj).comp u) P.obj
    (Module.Finite.equiv r) n hu

end DKInequality.InfinitesimalTwist
