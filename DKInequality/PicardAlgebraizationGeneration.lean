module

public import DKInequality.PicardAlgebraizationGenerationAffine
import DKInequality.BundleEuler
import DKInequality.FourfoldPivotCoverage
import DKInequality.AbelianPolarizations
import DKInequality.LineBundleProducts
import DKInequality.SectionTensorCoefficients
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! Generation in codimension one for spaces of sections of bounded codimension. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open DKInequality.ProjectiveFourfold

@[expose] public section
noncomputable section
namespace DKInequality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace PicardAlgebraization

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]

/-- For all sufficiently positive twists the base locus of a linear system
of bounded codimension contains only closed points. -/
theorem eventually_generates_nonclosed [CompactSpace X] [QuasiSeparatedSpace X]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] (H L : InvertibleSheaf X)
    (hH : HasAffineNonvanishingCover H) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (P : InvertibleSheaf X),
      LineBundleClass.mk P = LineBundleClass.mk L * LineBundleClass.mk H ^ m →
      ∀ W : Submodule ℂ Γ(P.obj, ⊤), Module.Finite ℂ (Γ(P.obj, ⊤) ⧸ W) →
      Module.finrank ℂ (Γ(P.obj, ⊤) ⧸ W) ≤ C →
      ∀ x : X, ¬ IsClosed {x} → ∃ w : W, x ∈ P.obj.nonvanishingLocus w.val := by
  classical
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  choose s hs hU using hH
  let U (x : X) := H.obj.nonvanishingLocus (s x)
  choose v hv using fun x : X ↦ affine_local_generator L (hU x) x (hs x)
  let V (x : X) := L.obj.nonvanishingLocus (v x)
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hv x⟩)
  choose S hS using fun x : X ↦ chart_generators (hU x)
  let r (x : X) (j : ↥(S x) × Fin (C+1)) : Γ(X, U x) := j.1.val ^ (j.2 : ℕ)
  choose N hN using fun x : X ↦ eventually_realize_coefficients H L (s x) (v x) (r x)
  refine ⟨J.sup N, fun m hm P hP W hfin hW x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
  obtain ⟨w,b,hw,hb⟩ := hN y m ((Finset.le_sup hy).trans hm) P hP
  refine generates_on_chart P (hU y) w C (S y) (hS y)
    (fun z i ↦ b (z,i)) (fun z i ↦ hb (z,i)) W hW x ?_ hx
  rw [hw]
  exact hxy

omit [X.Over (Spec (.of ℂ))] in
/-- Section notation and the zero-ideal formulation of generation agree. -/
theorem generates_of_nonvanishing {P : InvertibleSheaf X}
    (W : Set Γ(P.obj, ⊤))
    (h : ∀ x : X, Order.coheight x ≤ 1 → ∃ w : W, x ∈ P.obj.nonvanishingLocus w.val) :
    GeneratesInCodimOne (L := P) (fun w : W ↦ P.obj.unitHomEquivTop.symm w.val) := by
  intro x hx
  obtain ⟨w,hw⟩ := h x hx
  refine ⟨w, ?_⟩
  let t : LineSection P := P.obj.unitHomEquivTop.symm w.val
  change x ∈ (sectionZeroIdeal P t).support.compl
  rw [← lineSectionOpen_eq_support_compl]
  have ht : t.app ⊤ (1 : Γ(X, ⊤)) = w.val :=
    (unitHomEquivTop_apply P.obj _).symm.trans (Equiv.apply_symm_apply _ _)
  rwa [lineSectionOpen, ht]

omit [X.Over (Spec (.of ℂ))] in
/-- An arbitrary collection of liftable global sections is enough. -/
theorem generates_of_lifts {T : Scheme.{0}} (j : X ⟶ T) (Q : InvertibleSheaf T)
    (W : Set Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤))
    (hW : GeneratesInCodimOne (L := (InvertibleSheaf.pullback j).obj Q)
      (fun w : W ↦ ((InvertibleSheaf.pullback j).obj Q).obj.unitHomEquivTop.symm w.val))
    (hl : ∀ w : W, ∃ y : Γ(Q.obj, ⊤), pullbackGlobal j y = w.val) :
    GeneratesInCodimOne (fun y : Γ(Q.obj, ⊤) ↦
      pullbackLineSection j (L := Q) (Q.obj.unitHomEquivTop.symm y)) := by
  let P := (InvertibleSheaf.pullback j).obj Q
  intro x hx
  obtain ⟨w, hw⟩ := hW x hx
  obtain ⟨y, hy⟩ := hl w
  refine ⟨y, ?_⟩
  have he : pullbackLineSection j (L := Q) (Q.obj.unitHomEquivTop.symm y) =
      P.obj.unitHomEquivTop.symm w.val := by
    apply P.obj.unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply, ← hy]
    have h (s : LineSection Q) : P.obj.unitHomEquivTop (pullbackLineSection j s) =
        pullbackGlobal j (Q.obj.unitHomEquivTop s) := by
      rw [pullbackGlobal_eq_pullbackSectionsLE, Scheme.Modules.unitHomEquivTop_apply,
        Scheme.Modules.unitHomEquivTop_apply]
      exact pullbackLineSection_app_one_of_le j s ⊤ ⊤ (by simp)
    rw [h, Equiv.apply_symm_apply]
  change x ∉ (sectionZeroIdeal P (pullbackLineSection j (L := Q) (Q.obj.unitHomEquivTop.symm y))).support
  rw [he]
  exact hw

/-- There is a space of liftable sections of codimension at most C. -/
def LiftableCodimension {T : Scheme.{0}} (j : X ⟶ T) (Q : InvertibleSheaf T) (C : ℕ) : Prop :=
  ∃ W : Submodule ℂ Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤),
    Module.finrank ℂ (Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤) ⧸ W) ≤ C ∧
      ∀ w : W, ∃ y : Γ(Q.obj, ⊤), pullbackGlobal j y = w.val

/-- A linear model for restriction gives the liftable subspace by taking its range. -/
theorem LiftableCodimension.of_range {T : Scheme.{0}} {j : X ⟶ T}
    {Q : InvertibleSheaf T} {C : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A]
    (f : A →ₗ[ℂ] Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤))
    (hf : ∀ a, ∃ y : Γ(Q.obj, ⊤), pullbackGlobal j y = f a)
    (hc : Module.finrank ℂ (Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤) ⧸ LinearMap.range f) ≤ C) :
    LiftableCodimension j Q C := by
  refine ⟨LinearMap.range f, hc, fun w ↦ ?_⟩
  obtain ⟨a,ha⟩ := w.property
  obtain ⟨y,hy⟩ := hf a
  exact ⟨y,hy.trans ha⟩

/-- In finite dimension the bound can also be checked by comparing the
dimension of the image with that of the space of sections on the surface. -/
theorem LiftableCodimension.of_finrank {T : Scheme.{0}} {j : X ⟶ T}
    {Q : InvertibleSheaf T} {C : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A]
    [Module.Finite ℂ Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤)]
    (f : A →ₗ[ℂ] Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤))
    (hf : ∀ a, ∃ y : Γ(Q.obj, ⊤), pullbackGlobal j y = f a)
    (hc : Module.finrank ℂ Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤) ≤
      Module.finrank ℂ (LinearMap.range f) + C) :
    LiftableCodimension j Q C := by
  refine LiftableCodimension.of_range f hf ?_
  have h := (LinearMap.range f).finrank_quotient_add_finrank
  omega

end PicardAlgebraization

open PicardAlgebraization

variable (σ : LineSection threefoldSurfaceLine)
  [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]

local notation "Σ₀" => threefoldSurface σ
local notation "iΣ" => threefoldSurfaceInclusion σ

local instance : (Σ₀).Over (Spec (.of ℂ)) := ⟨threefoldSurfaceToComplex σ⟩

/-- Uniform generation in codimension one for a fixed line on the smooth
integral surface in E³ and an arbitrary bound on codimension. -/
theorem threefoldSurface_generates_eventually (L : InvertibleSheaf (Σ₀)) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (P : InvertibleSheaf (Σ₀)),
      LineBundleClass.mk P = LineBundleClass.mk (threefoldSurfaceTwist σ m L) →
      ∀ W : Submodule ℂ Γ(P.obj, ⊤), Module.finrank ℂ (Γ(P.obj, ⊤) ⧸ W) ≤ C →
      GeneratesInCodimOne (L := P) (fun w : W ↦ P.obj.unitHomEquivTop.symm w.val) := by
  have : (Σ₀).IsProjectiveOver ℂ := threefoldSurface_projective σ
  have : IsProper ((Σ₀) ↘ Spec (.of ℂ)) := Scheme.IsProjectiveOver.isProper ℂ
  have : CompactSpace (Σ₀) := QuasiCompact.compactSpace_of_compactSpace ((Σ₀) ↘ Spec (.of ℂ))
  have : QuasiSeparatedSpace (Σ₀) :=
    (quasiSeparated_iff_quasiSeparatedSpace ((Σ₀) ↘ Spec (.of ℂ))).mp inferInstance
  let H := (InvertibleSheaf.pullback (iΣ)).obj threefoldHyperplane
  obtain ⟨M,hM⟩ := eventually_generates_nonclosed H L
    (threefoldHyperplane_hasAffineNonvanishingCover.pullback (iΣ)) C
  refine ⟨M, fun m hm P hP W hW ↦ ?_⟩
  have hd : 0 < topologicalKrullDim (Σ₀) := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension (threefoldSurfaceToComplex σ) (n := 2)]
    norm_num
  have := finite_projective_of_positive_dimension ℂ hd P.obj 0
  have : Module.Finite ℂ Γ(P.obj, ⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv ℂ (Σ₀) P.obj)
  have hP' : LineBundleClass.mk P = LineBundleClass.mk L * LineBundleClass.mk H ^ m := by
    rw [hP, LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow, LineBundleClass.pullback_mk]
  refine generates_of_nonvanishing (P := P) W fun x hx ↦
    hM m hm P hP' W inferInstance hW x (fun hc ↦ ?_)
  rw [coheight_eq_of_isClosed_of_smoothOfRelativeDimension (threefoldSurfaceToComplex σ)
    (n := 2) hc] at hx
  norm_num at hx

/-- Generation for pullbacks of all global sections of a line on a thickening. -/
theorem threefoldSurface_generates_pullbacks_eventually (L : InvertibleSheaf (Σ₀)) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ {T : Scheme.{0}} (j : (Σ₀) ⟶ T) (Q : InvertibleSheaf T),
      LineBundleClass.pullback j (LineBundleClass.mk Q) =
        LineBundleClass.mk (threefoldSurfaceTwist σ m L) →
      ∀ W : Submodule ℂ Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤),
      Module.finrank ℂ (Γ(((InvertibleSheaf.pullback j).obj Q).obj, ⊤) ⧸ W) ≤ C →
      (∀ w : W, ∃ y : Γ(Q.obj, ⊤), pullbackGlobal j y = w.val) →
      GeneratesInCodimOne (fun y : Γ(Q.obj, ⊤) ↦
        pullbackLineSection j (L := Q) (Q.obj.unitHomEquivTop.symm y)) := by
  obtain ⟨M,hM⟩ := threefoldSurface_generates_eventually σ L C
  refine ⟨M, fun m hm T j Q hQ W hW hl ↦ ?_⟩
  rw [LineBundleClass.pullback_mk] at hQ
  exact generates_of_lifts j Q W (hM m hm _ hQ W hW) hl

/-- Given a lift of the line and codimension bounds on sections lifting
to the same neighborhood for that line and its inverse, the original
class comes from E³. The lower bound on m is uniform in n and the lift. -/
theorem threefoldSurface_algebraize_of_codimension (hσ : σ ≠ 0)
    (B : InvertibleSheaf (Σ₀)) (C D : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (n : ℕ) (hm : 4*m < 3*n)
      (L : InvertibleSheaf ((iΣ).ker ^ n).subscheme),
      let j := threefoldIntoThickening σ n (by omega)
      LineBundleClass.pullback j (LineBundleClass.mk L) = LineBundleClass.mk B →
      LiftableCodimension j (threefoldThickeningTwist σ n m L) C →
      LiftableCodimension j (threefoldThickeningTwist σ n m L.dual) D →
      ∃ W : InvertibleSheaf threefoldAbelianBase.toScheme,
        LineBundleClass.pullback (iΣ) (LineBundleClass.mk W) = LineBundleClass.mk B := by
  obtain ⟨M,hM⟩ := threefoldSurface_generates_pullbacks_eventually σ B C
  obtain ⟨N,hN⟩ := threefoldSurface_generates_pullbacks_eventually σ B.dual D
  refine ⟨max M N, fun m hm n hn L ↦ ?_⟩
  intro j hL hs ht
  obtain ⟨W,hW,hw⟩ := hs
  obtain ⟨Z,hZ,hz⟩ := ht
  have he : LineBundleClass.pullback j (LineBundleClass.mk (threefoldThickeningTwist σ n m L)) =
      LineBundleClass.mk (threefoldSurfaceTwist σ m B) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, hL,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      threefoldIntoThickening_comp, LineBundleClass.pullback_mk]
  have he' : LineBundleClass.pullback j (LineBundleClass.mk (threefoldThickeningTwist σ n m L.dual)) =
      LineBundleClass.mk (threefoldSurfaceTwist σ m B.dual) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, hL, LineBundleClass.inv_mk, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, threefoldIntoThickening_comp,
      LineBundleClass.pullback_mk]
  exact threefoldSurface_algebraize_lift σ hσ n m hn B L hL _ _
    (hM m ((le_max_left _ _).trans hm) j _ he W hW hw)
    (hN m ((le_max_right _ _).trans hm) j _ he' Z hZ hz)

end DKInequality
