module

public import DKInequality.FourfoldAllVertices
public import DKInequality.FourfoldNonvertexFiber
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! The nonvertex fibres after taking a product with projective space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.ProjectiveFourfold.AbelianFourfoldModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "a₆" => fourfoldAbelianBase.toOver.hom
local notation "A₆" => fourfoldAbelianBase.toScheme
attribute [local instance] proper_base_for_plane

variable (B : AbelianFourfoldModel) (m : ℕ) {K : Type} [Field K]
local notation "πm" => projectiveSpaceMap ℂ m

/-- The projective-space product preserves the fibre square with its given arrows. -/
theorem targetProduct_cartesian {T : Scheme} {j : T ⟶ B.Y.scheme}
    {q : T ⟶ Spec (.of K)} {b : Spec (.of K) ⟶ A₆}
    (h : IsPullback j q B.targetToBase b) :
    IsPullback (projectiveSpaceProductMap B.Y.toBase j m)
      (pullback.fst (j ≫ B.Y.toBase) πm ≫ q) (B.productTargetToBase m) b :=
  (projectiveSpaceProductMap_cartesian B.Y.toBase j m).paste_vert h

theorem targetProduct_range {T : Scheme} {j : T ⟶ B.Y.scheme}
    {q : T ⟶ Spec (.of K)} {b : Spec (.of K) ⟶ A₆}
    (h : IsPullback j q B.targetToBase b) :
    Set.range (projectiveSpaceProductMap B.Y.toBase j m) =
      B.productTargetToBase m ⁻¹' Set.range b :=
  Scheme.Pullback.range_fst_of_isPullback (B.targetProduct_cartesian m h)

theorem targetProduct_geometry {T : Scheme} (j : T ⟶ B.Y.scheme)
    (q : T ⟶ Spec (.of K)) {n : ℕ} [SmoothOfRelativeDimension n q] [IsIntegral T] :
    SmoothOfRelativeDimension (n + m) (pullback.fst (j ≫ B.Y.toBase) πm ≫ q) ∧
      IsIntegral (projectiveSpaceProduct (j ≫ B.Y.toBase) m) := by
  have : SmoothOfRelativeDimension m πm := symmetricProjectiveSpace_smoothOfRelativeDimension ℂ m
  have := SmoothOfRelativeDimension.smooth n q
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian q
  refine ⟨?_, projectiveSpaceProduct_integral (j ≫ B.Y.toBase) m⟩
  rw [Nat.add_comm]
  infer_instance

/-- The alternatives for the scheme-theoretic fibre persist over arbitrary
residue fields, and give dimensions `m` and `1 + m` over those fields. -/
theorem nonvertex_product_residue_fiber (x : A₆) (hx : x ∉ (vertexIdeal B.f).support)
    (hr : x ∈ Set.range (B.productTargetToBase m)) :
    let f := B.productTargetToBase m
    IsIntegral (f.fiber x) ∧ (SmoothOfRelativeDimension m (f.fiberToSpecResidueField x) ∨
      SmoothOfRelativeDimension (1 + m) (f.fiberToSpecResidueField x)) := by
  let p := B.targetToBase
  let b := (A₆).fromSpecResidueField x
  have hr' : x ∈ Set.range p := by
    obtain ⟨y, rfl⟩ := hr
    exact ⟨pullback.fst B.Y.toBase πm y, rfl⟩
  obtain ⟨hI, h⟩ := B.nonvertex_residue_fiber x hx hr'
  have hh : IsPullback (p.fiberι x) (p.fiberToSpecResidueField x) p b :=
    IsPullback.of_hasPullback _ _
  have hp := B.targetProduct_cartesian m hh
  have aux (n : ℕ) (hn : SmoothOfRelativeDimension n (p.fiberToSpecResidueField x)) :
      IsIntegral ((B.productTargetToBase m).fiber x) ∧
        SmoothOfRelativeDimension (n + m) ((B.productTargetToBase m).fiberToSpecResidueField x) := by
    obtain ⟨hs, hi⟩ := B.targetProduct_geometry m (p.fiberι x) (p.fiberToSpecResidueField x) (n := n)
    refine ⟨IsIntegral.of_isIso hp.isoPullback.hom, ?_⟩
    change SmoothOfRelativeDimension (n + m) (pullback.snd (B.productTargetToBase m) b)
    rw [← hp.isoPullback_inv_snd]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (n + m))
      hp.isoPullback.inv _).mpr hs
  rcases h with h | ⟨h, _⟩
  · obtain ⟨hi, hs⟩ := aux 0 inferInstance
    exact ⟨hi, Or.inl (by simpa only [Nat.zero_add] using hs)⟩
  · obtain ⟨hi, hs⟩ := aux 1 h
    exact ⟨hi, Or.inr hs⟩

/-- At a closed point this retains the specified complex point of the target or
of the centre, so that the normal bundle can be computed on its fibre. -/
theorem nonvertex_closed_fiber (x : A₆) (hxc : IsClosed {x})
    (hx : x ∉ (vertexIdeal B.f).support) (hr : x ∈ Set.range (B.productTargetToBase m)) :
    let b := pointOfClosedPoint a₆ x hxc
    (∃ y : Spec (.of ℂ) ⟶ B.Y.scheme, y ≫ B.Y.toBase = 𝟙 _ ∧
      IsPullback y (𝟙 _) B.targetToBase b ∧
      Set.range (projectiveSpaceProductMap B.Y.toBase y m) = B.productTargetToBase m ⁻¹' {x}) ∨
    (∃ c : Spec (.of ℂ) ⟶ B.I.subscheme, c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _ ∧
      IsPullback (B.exceptionalCurveι c) (B.exceptionalCurveToPoint c) B.targetToBase b ∧
      Set.range (projectiveSpaceProductMap B.Y.toBase (B.exceptionalCurveι c) m) =
        B.productTargetToBase m ⁻¹' {x}) := by
  intro b
  have he : Set.range b = {x} := by
    ext t
    constructor
    · rintro ⟨u, rfl⟩
      exact pointOfClosedPoint_apply a₆ x hxc u
    · intro h
      have ht : t = x := h
      subst t
      exact ⟨_, pointOfClosedPoint_apply a₆ x hxc (IsLocalRing.closedPoint ℂ)⟩
  have hb : Set.range b ⊆ matrixNonzeroOpen B.f := by
    rw [he, Set.singleton_subset_iff, matrixNonzeroOpen_eq_vertex_support_compl]
    exact hx
  have hr' : Set.range b ⊆ Set.range B.targetToBase := by
    rw [he, Set.singleton_subset_iff]
    obtain ⟨y, rfl⟩ := hr
    exact ⟨pullback.fst B.Y.toBase πm y, rfl⟩
  rcases B.nonvertex_fiber b hb hr' with ⟨y, hy⟩ | ⟨c, hc, h⟩
  · refine Or.inl ⟨y, ?_, hy, by rw [B.targetProduct_range m hy, he]⟩
    change y ≫ B.targetToBase ≫ a₆ = _
    rw [← Category.assoc, hy.w, Category.id_comp]
    exact pointOfClosedPoint_comp a₆ x hxc
  · refine Or.inr ⟨c, ?_, hc, by rw [B.targetProduct_range m hc, he]⟩
    change c ≫ B.I.subschemeι ≫ B.imageToBase ≫ a₆ = _
    rw [← Category.assoc B.I.subschemeι, ← Category.assoc, h]
    exact pointOfClosedPoint_comp a₆ x hxc

end DKInequality.ProjectiveFourfold.AbelianFourfoldModel
