module

public import DKInequality.PicardAlgebraizationColon
public import DKInequality.PicardAlgebraizationRestriction
public import DKInequality.FourfoldRowLineClass
import DKInequality.FourfoldProductVertexReduced
import DKInequality.SectionZeroLocusBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-! Algebraization from a rank-one matrix of lifted products. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable {X Y : Scheme.{0}} {ι κ : Type*}

/-- A change of the target line by isomorphism leaves the zero ideal unchanged. -/
theorem zeroIdeal_comp_iso {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj)
    (s : LineSection L) :
    sectionZeroIdeal K (s ≫ e.hom) = sectionZeroIdeal L s := by
  apply Scheme.IdealSheafData.eq_of_forall_le_ker_iff
  intro T f
  rw [← map_bot, le_map_iff_comap_le, le_map_iff_comap_le, le_bot_iff, le_bot_iff,
    sectionZeroIdeal_comap_eq_bot_iff, sectionZeroIdeal_comap_eq_bot_iff, Functor.map_comp]
  exact Limits.comp_eq_zero_iff_of_mono _

/-- A family with no common vanishing at points of codimension at most one. -/
def GeneratesInCodimOne {L : InvertibleSheaf X} (s : ι → LineSection L) : Prop :=
  ∀ x : X, Order.coheight x ≤ 1 → ∃ i, x ∉ (sectionZeroIdeal L (s i)).support

private theorem stalk_top {I : X.IdealSheafData} {x : X} (hx : x ∉ I.support) :
    I.stalkIdeal x = ⊤ :=
  not_not.mp (fun hn ↦ hx ((I.mem_support_iff_stalkIdeal_ne_top x).mpr hn))

/-- The row ideal of the matrix is recovered on the surface by dividing a
single entry by the common factor in its column. -/
theorem quotient_eq [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y)
    {L K : InvertibleSheaf X} {s : ι → LineSection L} {t : κ → LineSection K}
    (hs : GeneratesInCodimOne s) (ht : GeneratesInCodimOne t)
    (D : ι → κ → Y.IdealSheafData)
    (hd : ∀ i j, (D i j).comap f = sectionZeroIdeal L (s i) * sectionZeroIdeal K (t j))
    (hm : ∀ i i' j j', D i j * D i' j' = D i j' * D i' j)
    (u : ι) (v : κ) (hu : (sectionZeroIdeal L (s u)).IsEffectiveCartier)
    (hv : (sectionZeroIdeal K (t v)).IsEffectiveCartier)
    (hc : ((colon (D u v) (⨆ i, D i v)).comap f).IsEffectiveCartier) :
    (colon (D u v) (⨆ i, D i v)).comap f = sectionZeroIdeal L (s u) := by
  let C := colon (D u v) (⨆ i, D i v)
  have hrow (j : κ) : D u j ≤ C := by
    refine (le_colon_iSup_iff _ _ _).mpr fun i ↦ ?_
    rw [hm]
    exact mul_le_of_le_one_right bot_le le_top
  have hcol (i : ι) : C * D i v ≤ D u v := (le_colon_iSup_iff _ _ _).mp le_rfl i
  refine le_antisymm (le_cartier_of_codim_one hu fun x hx ↦ ?_)
    (le_cartier_of_codim_one hc fun x hx ↦ ?_)
  · obtain ⟨i,hi⟩ := hs x hx.le
    have h : (C * D i v).comap f ≤ (D u v).comap f := comap_mono f (hcol i)
    rw [comap_mul, hd, hd] at h
    have h' := stalkIdeal_mono h x
    obtain ⟨a,ha,he⟩ := principal_stalk hv x
    rw [stalkIdeal_mul, stalkIdeal_mul, stalkIdeal_mul, stalk_top hi, Ideal.top_mul, he,
      mul_comm, mul_comm _ (Ideal.span {a})] at h'
    exact (Ideal.span_singleton_mul_right_mono ha).mp h'
  · obtain ⟨j,hj⟩ := ht x hx.le
    have h : (D u j).comap f ≤ C.comap f := comap_mono f (hrow j)
    rw [hd] at h
    have h' := stalkIdeal_mono h x
    rw [stalkIdeal_mul, stalk_top hj, Ideal.mul_top] at h'
    exact h'

/-- If the products of two generating families lift to a rank-one matrix
on a locally factorial ambient scheme, the first line extends. The proof
uses the quotient of an entry by the ideal of its column. -/
theorem extend_of_product_ideals [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    (f : X ⟶ Y) {L K : InvertibleSheaf X} (s : ι → LineSection L) (t : κ → LineSection K)
    (hs : GeneratesInCodimOne s) (ht : GeneratesInCodimOne t)
    (P : InvertibleSheaf Y) (a : ι → κ → LineSection P)
    (ha : ∀ i j, (sectionZeroIdeal P (a i j)).comap f =
      sectionZeroIdeal L (s i) * sectionZeroIdeal K (t j))
    (hm : ∀ i i' j j', tensorLineSection (a i j) (a i' j') =
      tensorLineSection (a i j') (a i' j)) :
    ∃ W : InvertibleSheaf Y, LineBundleClass.pullback f (LineBundleClass.mk W) =
      LineBundleClass.mk L := by
  let D := fun i j ↦ sectionZeroIdeal P (a i j)
  have hd (i : ι) (j : κ) : (D i j).comap f =
      sectionZeroIdeal L (s i) * sectionZeroIdeal K (t j) := ha i j
  have hdm (i i' : ι) (j j' : κ) : D i j * D i' j' = D i j' * D i' j := by
    unfold D
    rw [← sectionZeroIdeal_tensor, ← sectionZeroIdeal_tensor, hm]
  let x := genericPoint X
  have hx : Order.coheight x ≤ 1 :=
    (Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint).trans_le
      zero_le_one
  obtain ⟨u,hu⟩ := hs x hx
  obtain ⟨v,hv⟩ := ht x hx
  have hnon : f x ∉ (D u v).support := by
    have h : x ∉ ((D u v).comap f).support := by
      rw [hd, support_mul]
      rintro (h | h)
      · exact hu h
      · exact hv h
    rw [support_comap] at h
    exact h
  obtain ⟨hI,hclass⟩ := row_section_class L (s u) x hu
  obtain ⟨hJ,-⟩ := row_section_class K (t v) x hv
  obtain ⟨hD,-⟩ := row_section_class P (a u v) (f x) hnon
  let C := colon (D u v) (⨆ i, D i v)
  have hC : C.IsEffectiveCartier := cartier_colon hD _
  have hle : D u v ≤ C := fun U ↦ Ideal.le_colon
  have hcf : (C.comap f).IsEffectiveCartier :=
    hC.comap_of_isIntegral f (fun h ↦ hnon (support_antitone hle h))
  have he : C.comap f = sectionZeroIdeal L (s u) :=
    quotient_eq f hs ht D hd hdm u v hI hJ hcf
  refine ⟨hC.toInvertibleSheaf.dual, ?_⟩
  rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    hC.pullback_mk_toInvertibleSheaf hcf, LineBundleClass.mk_toInvertibleSheaf_congr hcf hI he,
    hclass, inv_inv]


/-- A rank-one lift of the products suffices without choosing coordinate
equations or local generators. -/
theorem extend_of_minors [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    (f : X ⟶ Y) {L K : InvertibleSheaf X} (s : ι → LineSection L) (t : κ → LineSection K)
    (hs : GeneratesInCodimOne s) (ht : GeneratesInCodimOne t)
    (P : InvertibleSheaf Y) (e : ((InvertibleSheaf.pullback f).obj P).obj ≅ (L.tensorProduct K).obj)
    (a : ι → κ → LineSection P)
    (ha : ∀ i j, pullbackLineSection f (a i j) ≫ e.hom = tensorLineSection (s i) (t j))
    (hm : ∀ i i' j j', tensorLineSection (a i j) (a i' j') =
      tensorLineSection (a i j') (a i' j)) :
    ∃ W : InvertibleSheaf Y, LineBundleClass.pullback f (LineBundleClass.mk W) =
      LineBundleClass.mk L := by
  refine extend_of_product_ideals f s t hs ht P a (fun i j ↦ ?_) hm
  rw [sectionZeroIdeal_comap, ← zeroIdeal_comp_iso (K := L.tensorProduct K) e,
    ha, sectionZeroIdeal_tensor]

end DKInequality.PicardAlgebraization

namespace DKInequality
open PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    {ι κ : Type*}

local notation "A" => threefoldAbelianBase.toScheme
local notation "Σ₀" => threefoldSurface σ
local notation "iΣ" => threefoldSurfaceInclusion σ

/-- Twist by the restriction of mH to the surface. -/
abbrev threefoldSurfaceTwist (m : ℕ) (L : InvertibleSheaf (Σ₀)) :=
  L.tensorProduct ((InvertibleSheaf.pullback (iΣ)).obj (threefoldHyperplane.tensorPow m))

omit [IsIntegral (Σ₀)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] in
private theorem untwist (m : ℕ) (L : InvertibleSheaf (Σ₀))
    (h : ∃ W : InvertibleSheaf (A), LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) =
      LineBundleClass.mk (threefoldSurfaceTwist σ m L)) :
    ∃ W : InvertibleSheaf (A), LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) =
      LineBundleClass.mk L := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W.tensorProduct (threefoldHyperplane.tensorPow m).dual, ?_⟩
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, hW,
    LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk, mul_inv_cancel_right]

/-- On the actual smooth integral surface in E³, a rank-one matrix of
lifts of the products of sections of L(mH) and L⁻¹(mH) algebraizes L. -/
theorem threefoldSurface_extend_of_minors
    (m : ℕ) (L : InvertibleSheaf (Σ₀))
    (s : ι → LineSection (threefoldSurfaceTwist σ m L))
    (t : κ → LineSection (threefoldSurfaceTwist σ m L.dual))
    (hs : GeneratesInCodimOne s) (ht : GeneratesInCodimOne t)
    (e : ((InvertibleSheaf.pullback (iΣ)).obj (threefoldHyperplane.tensorPow (2*m))).obj ≅
      ((threefoldSurfaceTwist σ m L).tensorProduct (threefoldSurfaceTwist σ m L.dual)).obj)
    (a : ι → κ → LineSection (threefoldHyperplane.tensorPow (2*m)))
    (ha : ∀ i j, pullbackLineSection (iΣ) (a i j) ≫ e.hom = tensorLineSection (s i) (t j))
    (hm : ∀ i i' j j', tensorLineSection (a i j) (a i' j') =
      tensorLineSection (a i j') (a i' j)) :
    ∃ W : InvertibleSheaf (A), LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) =
      LineBundleClass.mk L := by
  have : ∀ y : (A), UniqueFactorizationMonoid ((A).presheaf.stalk y) :=
    threefoldAbelianBase_factorial
  have : Smooth (threefoldSurfaceToComplex σ) :=
    SmoothOfRelativeDimension.smooth 2 (threefoldSurfaceToComplex σ)
  have : IsLocallyNoetherian (Σ₀) := LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  have : TauCeti.AlgebraicGeometry.IsRegular (Σ₀) :=
    ⟨isRegularLocalRing_stalk_of_smooth (threefoldSurfaceToComplex σ)⟩
  exact untwist σ m L (extend_of_minors (iΣ) s t hs ht _ e a ha hm)

end DKInequality
