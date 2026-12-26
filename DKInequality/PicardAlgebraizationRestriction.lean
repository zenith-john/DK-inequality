module

public import DKInequality.ThreefoldNegativePowersRestriction
public import DKInequality.CartierRestrictionAux
public import DKInequality.SectionTensorCoefficients
import all DKInequality.SupportedDevissage

/-! Extension of sections of a fixed twist across the infinitesimal neighborhoods of Σ. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace PicardAlgebraization

variable {X D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]

private theorem sections_bijective {S : ShortComplex X.Modules}
    (hs : S.ShortExact) (h₀ : Subsingleton (Cohomology S.X₁ 0))
    (h₁ : Subsingleton (Cohomology S.X₁ 1)) :
    Function.Bijective (S.g.app ⊤) := by
  have : Subsingleton Γ(S.X₁, ⊤) := (cohomologyZeroEquiv S.X₁).symm.injective.subsingleton
  refine ⟨fun a b h ↦ ?_, sections_surjective hs h₁⟩
  have hz : S.g.app ⊤ (a - b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨x,hx⟩ := (exact_sections hs _).mp hz
  exact sub_eq_zero.mp (hx.symm.trans ((congrArg (S.f.app ⊤)
    (Subsingleton.elim x 0)).trans (map_zero _)))

/-- The quotient obtained by tensoring the ideal sequence and the adjunction
unit express the same restriction. Their targets are identified so that the
maps from the bundle agree. -/
theorem unit_factorization (E : FiniteLocallyFreeSheaf X) :
    let S := (CoherentDerived.closedSequence i).map (tensorLeft E.obj)
    ∃ e : S.X₃ ≅ (pushforward i).obj ((Scheme.Modules.pullback i).obj E.obj),
      (ρ_ E.obj).inv ≫ S.g ≫ e.hom = (pullbackPushforwardAdjunction i).unit.app E.obj := by
  let S := (CoherentDerived.closedSequence i).map (tensorLeft E.obj)
  let adj := pullbackPushforwardAdjunction i
  let η := adj.unit.app E.obj
  have he : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).property
  have hη : Epi η := restriction_epi i E.obj
  have hs : S.ShortExact := shortExact_map_tensorLeft E.obj
    (CoherentDerived.closedSequence_shortExact i)
  have hg : Epi S.g := hs.epi_g
  have hz : S.f ≫ (ρ_ E.obj).hom ≫ η = 0 := by
    rw [← Category.assoc]
    change CartierRestriction.act i E.obj ≫ adj.unit.app E.obj = 0
    rw [← adj.unit_naturality, CartierRestriction.pullback_act_zero, Functor.map_zero, comp_zero]
  obtain ⟨β,hβ⟩ := hs.exact.desc' ((ρ_ E.obj).hom ≫ η) hz
  let e := CoherentDerived.tensorClosedIso i E
  let q := (ρ_ E.obj).inv ≫ S.g
  have hq : q ≫ β = η := by
    unfold q
    rw [Category.assoc, hβ, Iso.inv_hom_id_assoc]
  have hα : ∃ α, η ≫ α = q := by
    obtain ⟨u,hu⟩ := (adj.homEquiv _ _).surjective (q ≫ e.hom)
    rw [adj.homEquiv_unit] at hu
    refine ⟨(pushforward i).map u ≫ e.inv, ?_⟩
    rw [← Category.assoc, hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨α,hα⟩ := hα
  have hep : Epi q := by unfold q; infer_instance
  refine ⟨⟨β, α, ?_, ?_⟩, ?_⟩
  · rw [← cancel_epi q, ← Category.assoc, hq, hα, Category.comp_id]
  · rw [← cancel_epi η, ← Category.assoc, hα, hq]
    exact (Category.comp_id η).symm
  · exact (Category.assoc _ _ _).symm.trans hq

/-- Restriction along a closed immersion is bijective if the ideal twist
has no global sections or first cohomology. -/
theorem pullbackGlobal_bijective (E : FiniteLocallyFreeSheaf X)
    (h₀ : Subsingleton (Cohomology (E.obj ⊗ i.ker.sheaf) 0))
    (h₁ : Subsingleton (Cohomology (E.obj ⊗ i.ker.sheaf) 1)) :
    Function.Bijective (pullbackGlobal i (M := E.obj)) := by
  let S := (CoherentDerived.closedSequence i).map (tensorLeft E.obj)
  have hs : S.ShortExact := shortExact_map_tensorLeft E.obj
    (CoherentDerived.closedSequence_shortExact i)
  obtain ⟨e, he⟩ := unit_factorization i E
  have hη : Function.Bijective (((pullbackPushforwardAdjunction i).unit.app E.obj).app ⊤) := by
    rw [← he]
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).comp
      ((sections_bijective hs h₀ h₁).comp
        (ConcreteCategory.bijective_of_isIso ((ρ_ E.obj).inv.app ⊤)))
  let j := eqToHom (i.preimage_top).symm
  let N := (Scheme.Modules.pullback i).obj E.obj
  have h : pullbackGlobal i (M := E.obj) =
      (N.presheaf.map j.op) ∘ ((pullbackPushforwardAdjunction i).unit.app E.obj).app ⊤ := by
    funext s
    rw [pullbackGlobal_eq_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_apply,
      Scheme.Hom.pullbackSections_apply]
    rfl
  rw [h]
  exact (ConcreteCategory.bijective_of_isIso (N.presheaf.map j.op)).comp hη

end PicardAlgebraization

local notation "A" => threefoldAbelianBase.toScheme
local notation "H" => LineBundleClass.mk threefoldHyperplane

/-- The ideal of nΣ twisted by mH has class −(3n−m)H, so all cohomology
below degree three vanishes when the thickness dominates the fixed twist. -/
theorem threefoldSurface_thickening_class_vanishing
    (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) (n m : ℕ) (hm : m < 3*n)
    (L : InvertibleSheaf (A)) (hL : LineBundleClass.mk L = (H) ^ m)
    (j : ℕ) (hj : j < 3) :
    Subsingleton (Cohomology (L.obj ⊗
      ((threefoldSurfaceInclusion σ).ker ^ n).sheaf) j) := by
  obtain ⟨hi, hd⟩ := threefoldSurface_cartier σ hσ
  rw [threefoldSurfaceInclusion, Scheme.IdealSheafData.ker_subschemeι]
  let hJ := TauCeti.isEffectiveCartier_pow hi n
  let K := L.tensorProduct hJ.toInvertibleSheaf
  have hK : LineBundleClass.mk K = ((H) ^ (3*n-m))⁻¹ := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_toInvertibleSheaf_pow hi, hd,
      hL, inv_pow, ← pow_mul,
      show (H) ^ (3*n) = (H) ^ m * (H) ^ (3*n-m) by rw [← pow_add, Nat.add_sub_of_le hm.le]]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  let e := L.tensorProductObjIso hJ.toInvertibleSheaf ≪≫
    (tensorLeft L.obj).mapIso (eqToIso hJ.toInvertibleSheaf_obj)
  exact @Function.Injective.subsingleton _ _ _
    ((cohomologyFunctor _ j).mapIso e).symm.addCommGroupIsoToAddEquiv.injective
    (threefoldNegativeClass_vanishing K _ (by omega) hK j hj)


/-- The restriction theorem for a line bundle specified by its class. -/
theorem threefoldSurface_thickening_class_bijective
    (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) (n m : ℕ) (hm : m < 3*n)
    (L : InvertibleSheaf (A)) (hL : LineBundleClass.mk L = (H) ^ m) :
    Function.Bijective (pullbackGlobal ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι
      (M := L.obj)) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree (A)).obj L
  refine PicardAlgebraization.pullbackGlobal_bijective _ E ?_ ?_
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact threefoldSurface_thickening_class_vanishing σ hσ n m hm L hL 0 (by decide)
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact threefoldSurface_thickening_class_vanishing σ hσ n m hm L hL 1 (by decide)

/-- For 3n > m, every section of 𝒪(mH) over nΣ has a unique extension to E³. -/
theorem threefoldSurface_thickening_twist_bijective
    (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) (n m : ℕ) (hm : m < 3*n) :
    Function.Bijective (pullbackGlobal ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι
      (M := (threefoldHyperplane.tensorPow m).obj)) :=
  threefoldSurface_thickening_class_bijective σ hσ n m hm _
    (LineBundleClass.mk_tensorPow _ _)

/-- The same extension in terms of morphisms from the unit, convenient for
forming products of sections and comparing minors. -/
theorem threefoldSurface_thickening_lineSection_bijective
    (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) (n m : ℕ) (hm : m < 3*n)
    (L : InvertibleSheaf (A)) (hL : LineBundleClass.mk L = (H) ^ m) :
    Function.Bijective (pullbackLineSection ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι
      (L := L)) := by
  let i := ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι
  let N := (InvertibleSheaf.pullback i).obj L
  have h : N.obj.unitHomEquivTop ∘ (pullbackLineSection i (L := L)) =
      pullbackGlobal i (M := L.obj) ∘ L.obj.unitHomEquivTop := by
    funext s
    rw [Function.comp_apply, Function.comp_apply, pullbackGlobal_eq_pullbackSectionsLE,
      Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
    exact pullbackLineSection_app_one_of_le i s ⊤ ⊤ (by simp)
  have hb : Function.Bijective (N.obj.unitHomEquivTop ∘ (pullbackLineSection i (L := L))) := by
    rw [h]
    exact (threefoldSurface_thickening_class_bijective σ hσ n m hm L hL).comp
      L.obj.unitHomEquivTop.bijective
  exact ⟨fun _ _ e ↦ hb.injective (congrArg N.obj.unitHomEquivTop e), fun y ↦ by
    obtain ⟨s,hs⟩ := hb.surjective (N.obj.unitHomEquivTop y)
    exact ⟨s,N.obj.unitHomEquivTop.injective hs⟩⟩


namespace PicardAlgebraization

/-- Transport of the target line preserves the equations of a rank-one family. -/
theorem minors_of_comp {X : Scheme.{0}} {L M : InvertibleSheaf X}
    {s t u v : LineSection L} (e : L.obj ⟶ M.obj)
    (h : tensorLineSection s t = tensorLineSection u v) :
    tensorLineSection (L := M) (K := M) (s ≫ e) (t ≫ e) =
      tensorLineSection (L := M) (K := M) (u ≫ e) (v ≫ e) := by
  have ht : s ⊗ₘ t = u ⊗ₘ v := by
    unfold tensorLineSection at h
    exact (cancel_mono _).mp ((cancel_epi _).mp h)
  unfold tensorLineSection
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ht]

end PicardAlgebraization

/-- An equality between tensor products after restriction is an equality
between the restrictions of the tensor products. -/
theorem pullbackLineSection_tensor_eq_of_eq {X Y : Scheme.{0}} (f : X ⟶ Y)
    {L K : InvertibleSheaf Y} {s s' : LineSection L} {t t' : LineSection K}
    (h : tensorLineSection (pullbackLineSection f s) (pullbackLineSection f t) =
      tensorLineSection (pullbackLineSection f s') (pullbackLineSection f t')) :
    pullbackLineSection f (tensorLineSection s t) =
      pullbackLineSection f (tensorLineSection s' t') := by
  let P := Scheme.Modules.pullback f
  have : IsIso (Functor.OplaxMonoidal.δ P L.obj K.obj) :=
    Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent f L.obj K.obj
  let u := (Scheme.Modules.pullbackObjUnitIso f).inv
  have hh : (u ≫ P.map s) ⊗ₘ (u ≫ P.map t) = (u ≫ P.map s') ⊗ₘ (u ≫ P.map t') := by
    unfold tensorLineSection at h
    exact (cancel_mono _).mp ((cancel_epi _).mp h)
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom] at hh
  have he : P.map (s ⊗ₘ t) = P.map (s' ⊗ₘ t') := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ P L.obj K.obj)).mp
    rw [← Functor.OplaxMonoidal.δ_natural, ← Functor.OplaxMonoidal.δ_natural,
      (cancel_epi (u ⊗ₘ u)).mp hh]
  simp only [pullbackLineSection, tensorLineSection, Functor.map_comp]
  exact congrArg (fun a ↦ u ≫ P.map (λ_ (𝟙_ Y.Modules)).inv ≫ a ≫
    P.map (InvertibleSheaf.tensorProductObjIso L K).inv) he

/-- A rank-one matrix on a sufficiently thick neighborhood lifts to a
rank-one matrix on E³. The bound comes from the degree of each minor. -/
theorem threefoldSurface_thickening_lift_minors
    (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0) (n m : ℕ) (hm : m + m < 3*n)
    (L : InvertibleSheaf (A)) (hL : LineBundleClass.mk L = (H) ^ m)
    {ι κ : Type*} (s : ι → κ → LineSection ((InvertibleSheaf.pullback
      ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι).obj L))
    (hs : ∀ i i' j j', tensorLineSection (s i j) (s i' j') =
      tensorLineSection (s i j') (s i' j)) :
    ∃ t : ι → κ → LineSection L,
      (∀ i j, pullbackLineSection ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι
        (t i j) = s i j) ∧
      ∀ i i' j j', tensorLineSection (t i j) (t i' j') =
        tensorLineSection (t i j') (t i' j) := by
  have h := threefoldSurface_thickening_lineSection_bijective σ hσ n m (by omega) L hL
  choose t ht using fun i j ↦ h.surjective (s i j)
  refine ⟨t, ht, fun i i' j j' ↦ ?_⟩
  have h₂ : LineBundleClass.mk (L.tensorProduct L) = (H) ^ (m+m) := by
    rw [LineBundleClass.mk_tensorProduct, hL, pow_add]
  apply (threefoldSurface_thickening_lineSection_bijective σ hσ n _ hm _ h₂).injective
  apply pullbackLineSection_tensor_eq_of_eq
  rw [ht, ht, ht, ht, hs]

end DKInequality
