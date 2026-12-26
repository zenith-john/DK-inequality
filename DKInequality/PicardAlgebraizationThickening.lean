module

public import DKInequality.PicardAlgebraizationMatrix
import DKInequality.FourfoldProductVertexReduced
import DKInequality.SectionZeroLocusBaseChange
import DKInequality.SectionTensorCoefficients
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-! Algebraization from sections on a single infinitesimal neighborhood. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace PicardAlgebraization
open AlgebraicGeometry.Scheme.Modules

/-- The rank-one minors of a matrix of products vanish, also on nonreduced bases. -/
theorem tensor_products_minor {X : Scheme.{0}} {L K : InvertibleSheaf X}
    (s s' : LineSection L) (t t' : LineSection K) :
    tensorLineSection (tensorLineSection s t) (tensorLineSection s' t') =
      tensorLineSection (tensorLineSection s t') (tensorLineSection s' t) := by
  have hcover (x : X) : ∃ (U : X.Opens) (z : Γ(K.obj, U)),
      x ∈ U ∧ K.obj.nonvanishingLocus z = U := by
    obtain ⟨U, e, hx⟩ := K.obj.exists_mem_trivialization x
    exact ⟨U, trivializationGenerator K.obj e, hx, nonvanishingLocus_trivializationGenerator e⟩
  choose U z hx hz using hcover
  let N := L.tensorProduct K
  let P := N.tensorProduct N
  let u := tensorLineSection (tensorLineSection s t) (tensorLineSection s' t')
  let v := tensorLineSection (tensorLineSection s t') (tensorLineSection s' t)
  apply P.obj.unitHomEquivTop.injective
  rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
  change u.app ⊤ (1 : Γ(X, ⊤)) = v.app ⊤ (1 : Γ(X, ⊤))
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨P.obj.presheaf, P.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U ⊤ (fun x ↦ (U x).leTop) (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
    (u.app ⊤ (1 : Γ(X, ⊤))) (v.app ⊤ (1 : Γ(X, ⊤))) fun x ↦ ?_
  change P.obj.presheaf.map (U x).leTop.op (u.app ⊤ (1 : Γ(X, ⊤))) =
    P.obj.presheaf.map (U x).leTop.op (v.app ⊤ (1 : Γ(X, ⊤)))
  rw [LineSection.restrict_app_one u, LineSection.restrict_app_one v]
  let e := InvertibleSheaf.tensorProductObjIso L K
  let T (w : LineSection L) := e.inv.app (U x) (tmulRight L.obj (z x) (w.app (U x) (1 : Γ(X, U x))))
  have h (w : LineSection L) (w' : LineSection K) (a : Γ(X, U x))
      (ha : a • z x = w'.app (U x) (1 : Γ(X, U x))) :
      (tensorLineSection w w').app (U x) (1 : Γ(X, U x)) = a • T w := by
    apply (ConcreteCategory.isIso_iff_bijective (e.hom.app (U x))).mp inferInstance |>.1
    rw [tensorLineSection_app_one, ← ha, tmulRight_smul, ← Scheme.Modules.Hom.app_smul]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus (hz x).ge
    (t.app (U x) (1 : Γ(X, U x)))
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus (hz x).ge
    (t'.app (U x) (1 : Γ(X, U x)))
  apply (ConcreteCategory.isIso_iff_bijective
    ((InvertibleSheaf.tensorProductObjIso N N).hom.app (U x))).mp inferInstance |>.1
  unfold u v
  rw [tensorLineSection_app_one, tensorLineSection_app_one, h s t a ha, h s' t' b hb,
    h s t' b hb, h s' t a ha, tmulRight_smul, tmulRight_smul, LinearMap.map_smul,
    LinearMap.map_smul, smul_smul, smul_smul, mul_comm b a]

end PicardAlgebraization
open PicardAlgebraization

variable (σ : LineSection threefoldSurfaceLine)
    {ι κ : Type*}

local notation "A" => threefoldAbelianBase.toScheme
local notation "Σ₀" => threefoldSurface σ
local notation "iΣ" => threefoldSurfaceInclusion σ

/-- The canonical map to a positive-order thickening over E³. -/
def threefoldIntoThickening (n : ℕ) (hn : 0 < n) : (Σ₀) ⟶ ((iΣ).ker ^ n).subscheme :=
  IsClosedImmersion.lift (((iΣ).ker ^ n).subschemeι) (iΣ) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    intro U
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_self hn.ne')

@[reassoc (attr := simp)]
theorem threefoldIntoThickening_comp (n : ℕ) (hn : 0 < n) :
    threefoldIntoThickening σ n hn ≫ ((iΣ).ker ^ n).subschemeι = (iΣ) :=
  IsClosedImmersion.lift_fac _ _ _

instance (n : ℕ) (hn : 0 < n) : IsClosedImmersion (threefoldIntoThickening σ n hn) := by
  have : IsClosedImmersion (threefoldIntoThickening σ n hn ≫ ((iΣ).ker ^ n).subschemeι) := by
    rw [threefoldIntoThickening_comp]
    infer_instance
  exact IsClosedImmersion.of_comp (threefoldIntoThickening σ n hn) (((iΣ).ker ^ n).subschemeι)

variable [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]

/-- The two line bundles need only have tensor product coming from a known
twist on the ambient variety. Generation is tested on the reduced surface. -/
theorem threefoldSurface_extend_of_factorization
    (hσ : σ ≠ 0) (n d : ℕ) (hd : d + d < 3*n)
    (j : (Σ₀) ⟶ ((iΣ).ker ^ n).subscheme) (hj : j ≫ ((iΣ).ker ^ n).subschemeι = (iΣ))
    (K N : InvertibleSheaf (((iΣ).ker ^ n).subscheme))
    (he : LineBundleClass.mk (K.tensorProduct N) =
      LineBundleClass.pullback (((iΣ).ker ^ n).subschemeι) (LineBundleClass.mk (threefoldHyperplane.tensorPow d)))
    (s : ι → LineSection K) (t : κ → LineSection N)
    (hs : GeneratesInCodimOne fun i ↦ pullbackLineSection j (s i))
    (ht : GeneratesInCodimOne fun k ↦ pullbackLineSection j (t k)) :
    ∃ W : InvertibleSheaf (A), LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) =
      LineBundleClass.pullback j (LineBundleClass.mk K) := by
  let P := threefoldHyperplane.tensorPow d
  let M := (InvertibleSheaf.pullback (((iΣ).ker ^ n).subschemeι)).obj P
  rw [LineBundleClass.pullback_mk] at he
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  let a (i : ι) (k : κ) : LineSection M := tensorLineSection (s i) (t k) ≫ e.hom
  have hm (i i' : ι) (k k' : κ) :
      tensorLineSection (a i k) (a i' k') = tensorLineSection (a i k') (a i' k) :=
    minors_of_comp (M := M) e.hom (tensor_products_minor (s i) (s i') (t k) (t k'))
  obtain ⟨b,hb,hm'⟩ := threefoldSurface_thickening_lift_minors σ hσ n d hd P
    (LineBundleClass.mk_tensorPow _ _) a hm
  have : ∀ y : (A), UniqueFactorizationMonoid ((A).presheaf.stalk y) :=
    threefoldAbelianBase_factorial
  have : Smooth (threefoldSurfaceToComplex σ) :=
    SmoothOfRelativeDimension.smooth 2 (threefoldSurfaceToComplex σ)
  have : IsLocallyNoetherian (Σ₀) := LocallyOfFiniteType.isLocallyNoetherian (threefoldSurfaceToComplex σ)
  have : TauCeti.AlgebraicGeometry.IsRegular (Σ₀) :=
    ⟨isRegularLocalRing_stalk_of_smooth (threefoldSurfaceToComplex σ)⟩
  rw [LineBundleClass.pullback_mk]
  refine extend_of_product_ideals (iΣ) _ _ hs ht P b (fun i k ↦ ?_) hm'
  refine (congrArg (sectionZeroIdeal P (b i k)).comap hj.symm).trans ?_
  rw [comap_comp, sectionZeroIdeal_comap, hb]
  unfold a
  rw [zeroIdeal_comp_iso (L := K.tensorProduct N) (K := M) e, sectionZeroIdeal_tensor,
    comap_mul, sectionZeroIdeal_comap, sectionZeroIdeal_comap]

/-- Twisting on an infinitesimal neighborhood by the ambient mH. -/
abbrev threefoldThickeningTwist (n m : ℕ) (L : InvertibleSheaf (((iΣ).ker ^ n).subscheme)) :=
  L.tensorProduct ((InvertibleSheaf.pullback (((iΣ).ker ^ n).subschemeι)).obj (threefoldHyperplane.tensorPow m))

/-- If sections of both twisted lines on nΣ generate away from codimension
two on Σ, then the original line class on Σ is the restriction of one on E³. -/
theorem threefoldSurface_extend_of_thickening
    (hσ : σ ≠ 0) (n m : ℕ) (hm : 4*m < 3*n)
    (j : (Σ₀) ⟶ ((iΣ).ker ^ n).subscheme) (hj : j ≫ ((iΣ).ker ^ n).subschemeι = (iΣ))
    (L : InvertibleSheaf (((iΣ).ker ^ n).subscheme))
    (s : ι → LineSection (threefoldThickeningTwist σ n m L))
    (t : κ → LineSection (threefoldThickeningTwist σ n m L.dual))
    (hs : GeneratesInCodimOne fun i ↦ pullbackLineSection j (s i))
    (ht : GeneratesInCodimOne fun k ↦ pullbackLineSection j (t k)) :
    ∃ W : InvertibleSheaf (A), LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) =
      LineBundleClass.pullback j (LineBundleClass.mk L) := by
  have he : LineBundleClass.mk ((threefoldThickeningTwist σ n m L).tensorProduct
      (threefoldThickeningTwist σ n m L.dual)) =
      LineBundleClass.pullback (((iΣ).ker ^ n).subschemeι) (LineBundleClass.mk (threefoldHyperplane.tensorPow (2*m))) := by
    unfold threefoldThickeningTwist
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_mul_mul_comm,
      mul_inv_cancel, one_mul, ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow,
      LineBundleClass.mk_tensorPow, two_mul, pow_add, LineBundleClass.pullback_mul]
  obtain ⟨W,hW⟩ := threefoldSurface_extend_of_factorization σ hσ n (2*m) (by omega)
    j hj _ _ he s t hs ht
  refine ⟨W.tensorProduct (threefoldHyperplane.tensorPow m).dual, ?_⟩
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, hW,
    LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, hj, mul_inv_cancel_right]

/-- Criterion stated for a line bundle on Σ equipped with a lift to nΣ.
The sections can be infinite families, and are not required to generate at
closed points. -/
theorem threefoldSurface_algebraize_lift
    (hσ : σ ≠ 0) (n m : ℕ) (hm : 4*m < 3*n)
    (B : InvertibleSheaf (Σ₀))
    (L : InvertibleSheaf ((iΣ).ker ^ n).subscheme)
    (hL : LineBundleClass.pullback (threefoldIntoThickening σ n (by omega))
      (LineBundleClass.mk L) = LineBundleClass.mk B)
    (s : ι → LineSection (threefoldThickeningTwist σ n m L))
    (t : κ → LineSection (threefoldThickeningTwist σ n m L.dual))
    (hs : GeneratesInCodimOne fun i ↦ pullbackLineSection (threefoldIntoThickening σ n (by omega)) (s i))
    (ht : GeneratesInCodimOne fun k ↦ pullbackLineSection (threefoldIntoThickening σ n (by omega)) (t k)) :
    ∃ W : InvertibleSheaf (A), LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) =
      LineBundleClass.mk B := by
  obtain ⟨W, hW⟩ := threefoldSurface_extend_of_thickening σ hσ n m hm _
    (threefoldIntoThickening_comp σ n (by omega)) L s t hs ht
  exact ⟨W, hW.trans hL⟩

end DKInequality
