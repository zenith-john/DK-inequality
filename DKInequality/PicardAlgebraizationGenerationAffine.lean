module

public import DKInequality.PicardAlgebraizationThickening
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import DKInequality.FourfoldVertexConstruction
import DKInequality.ThreefoldProjectiveFiniteness
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Algebraic.Basic

/-! Affine coordinate functions detect nonclosed points in a bounded number of sections. -/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section
namespace DKInequality.PicardAlgebraization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Algebra

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- An algebra generator is transcendental modulo any nonmaximal prime. -/
theorem exists_transcendental_generator (S : Finset R) (hS : Algebra.adjoin k (S : Set R) = ⊤)
    (p : Ideal R) [p.IsPrime] (hp : ¬ p.IsMaximal) :
    ∃ s : S, Transcendental k (Ideal.Quotient.mk p s.val) := by
  by_contra! h
  have hint : Algebra.IsIntegral k (R ⧸ p) := by
    constructor
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ Algebra.adjoin k (S : Set R) := hS.symm ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem z hz => exact (not_not.mp (h ⟨z,hz⟩) : IsAlgebraic k _).isIntegral
    | algebraMap a =>
      exact isIntegral_algebraMap (x := a)
    | add u v _ _ hu hv => rw [map_add]; exact hu.add hv
    | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul hv
  exact hp (Ideal.Quotient.maximal_of_isField _
    (isField_of_isIntegral_of_isField' (R := k) (Field.toIsField k)))

/-- The same finite list of coordinates works simultaneously at every nonclosed point. -/
theorem exists_independent_powers (S : Finset R) (hS : Algebra.adjoin k (S : Set R) = ⊤)
    (p : Ideal R) [p.IsPrime] (hp : ¬ p.IsMaximal) (C : ℕ) :
    ∃ s : S, LinearIndependent k
      (fun i : Fin (C+1) ↦ Ideal.Quotient.mk p (s.val ^ (i : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_transcendental_generator S hS p hp
  let a := Ideal.Quotient.mk p s.val
  have hi : Function.Injective (Polynomial.aeval a).toLinearMap :=
    transcendental_iff_injective.mp hs
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval a).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨s, ?_⟩
  simpa only [Function.comp_def, Polynomial.coe_basisMonomials,
    ← Polynomial.X_pow_eq_monomial, AlgHom.toLinearMap_apply, map_pow,
    Polynomial.aeval_X, a] using h.comp (fun i : Fin (C+1) ↦ i.val) Fin.val_injective

end Algebra

variable {X : Scheme.{0}}

/-- On any affine neighborhood one can choose a section generating at the given point. -/
theorem affine_local_generator (L : InvertibleSheaf X) {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) : ∃ v : Γ(L.obj, U), x ∈ L.obj.nonvanishingLocus v := by
  obtain ⟨V, t, hxV⟩ := L.obj.exists_mem_trivialization x
  obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hx
  let j := homOfLE hr
  let i := homOfLE (X.basicOpen_le r)
  let v := L.obj.presheaf.map j.op (trivializationGenerator L.obj t)
  obtain ⟨n, y, hy⟩ := L.obj.exists_pow_smul_eq_map hU r rfl (X.basicOpen_le r) v
  have hm : x ∈ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op y) := by
    rw [← hy, nonvanishingLocus_smul, nonvanishingLocus_map,
      nonvanishingLocus_trivializationGenerator]
    refine ⟨?_, hxr, hxV⟩
    cases n with
    | zero => rw [pow_zero, X.basicOpen_one]; exact hxr
    | succ n =>
      rw [X.basicOpen_pow _ (Nat.succ_pos n), X.basicOpen_res]
      exact ⟨hxr, hxr⟩
  rw [nonvanishingLocus_map] at hm
  exact ⟨y, hm.2⟩

variable [X.Over (Spec (.of ℂ))]

/-- Use the structure morphism to define scalars on affine coordinates. -/
abbrev chartAlgebra (U : X.Opens) : Algebra ℂ Γ(X, U) :=
  ((X.baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra

theorem chart_generators [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := chartAlgebra U
    ∃ S : Finset Γ(X, U), Algebra.adjoin ℂ (S : Set Γ(X, U)) = ⊤ := by
  let := chartAlgebra U
  have he : Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X, U))) =
      hU.fromSpec ≫ (X ↘ Spec (.of ℂ)) := by
    change Spec.map ((X.baseRingToStructurePresheaf ℂ).app (op U)) = _
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact (hU.fromSpec_comp_eq_SpecMap _).symm
  have hf : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X, U)))) := by
    rw [he]
    infer_instance
  exact (RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf)).out

omit [X.Over (Spec (.of ℂ))] in
theorem chart_not_maximal [JacobsonSpace X] {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (h : ¬ IsClosed {x}) :
    ¬ (hU.primeIdealOf ⟨x,hx⟩).asIdeal.IsMaximal := by
  intro hm
  have hc := (hU.primeIdealOf ⟨x,hx⟩).isClosed_singleton_iff_isMaximal.mpr hm
  apply h
  apply isClosed_singleton_of_isLocallyClosed_singleton
  rw [← show hU.fromSpec (hU.primeIdealOf ⟨x,hx⟩) = x from hU.fromSpec_primeIdealOf _,
    ← Set.image_singleton]
  exact hc.isLocallyClosed.image hU.fromSpec.isOpenEmbedding.isInducing
    hU.fromSpec.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- If the coefficients of C+1 global sections in a local frame are independent
modulo the prime of x, a space of codimension at most C has no base point at x. -/
theorem generates_of_independent_coefficients (P : InvertibleSheaf X)
    {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (v : Γ(P.obj, U)) (hv : x ∈ P.obj.nonvanishingLocus v)
    {C : ℕ} (a : Fin (C+1) → Γ(X, U))
    (ha : letI := chartAlgebra U
          LinearIndependent ℂ (fun i ↦ Ideal.Quotient.mk
            (hU.primeIdealOf ⟨x,hx⟩).asIdeal (a i)))
    (b : Fin (C+1) → Γ(P.obj, ⊤))
    (hb : ∀ i, P.obj.presheaf.map U.leTop.op (b i) = a i • v)
    (W : Submodule ℂ Γ(P.obj, ⊤)) [Module.Finite ℂ (Γ(P.obj, ⊤) ⧸ W)]
    (hW : Module.finrank ℂ (Γ(P.obj, ⊤) ⧸ W) ≤ C) :
    ∃ w : W, x ∈ P.obj.nonvanishingLocus w.val := by
  let := chartAlgebra U
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  by_contra hn
  have hi : LinearIndependent ℂ (fun i ↦ W.mkQ (b i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let w := ∑ j, c j • b j
    have hw : w ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change W.mkQ w = 0
      simpa only [w, map_sum, _root_.map_smul] using hc
    let r := ∑ j, c j • a j
    have hr : P.obj.presheaf.map U.leTop.op w = r • v := by
      unfold w r
      rw [map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [base_smul_globalSections, P.obj.map_smul, hb, ← mul_smul, Algebra.smul_def]
      rw [show algebraMap ℂ Γ(X, U) = ((X.baseRingToStructurePresheaf ℂ).app (op U)).hom from rfl,
        Scheme.baseRingToStructurePresheaf_app]
      rfl
    have hrp : r ∈ p := by
      by_contra hrp
      apply hn
      refine ⟨⟨w, hw⟩, ?_⟩
      have : x ∈ P.obj.nonvanishingLocus (P.obj.presheaf.map U.leTop.op w) := by
        rw [hr, nonvanishingLocus_smul]
        exact ⟨(hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx⟩ r).mpr hrp, hv⟩
      rw [nonvanishingLocus_map] at this
      exact this.2
    have hz : Ideal.Quotient.mkₐ ℂ p r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrp
    unfold r at hz
    rw [map_sum] at hz
    simp only [_root_.map_smul] at hz
    exact Fintype.linearIndependent_iff.mp ha c hz i
  have h := hi.fintype_card_le_finrank.trans hW
  rw [Fintype.card_fin] at h
  omega

/-- The local test for generation uses powers of finitely many affine coordinates.
The test is uniform in both the point and the subspace. -/
theorem generates_on_chart [JacobsonSpace X]
    (P : InvertibleSheaf X) {U : X.Opens} (hU : IsAffineOpen U)
    (v : Γ(P.obj, U)) (C : ℕ) (S : Finset Γ(X, U))
    (hS : letI := chartAlgebra U
          Algebra.adjoin ℂ (S : Set Γ(X, U)) = ⊤)
    (b : S → Fin (C+1) → Γ(P.obj, ⊤))
    (hb : ∀ r i, P.obj.presheaf.map U.leTop.op (b r i) = (r.val ^ (i : ℕ)) • v)
    (W : Submodule ℂ Γ(P.obj, ⊤)) [Module.Finite ℂ (Γ(P.obj, ⊤) ⧸ W)]
    (hW : Module.finrank ℂ (Γ(P.obj, ⊤) ⧸ W) ≤ C)
    (x : X) (hv : x ∈ P.obj.nonvanishingLocus v) (hx : ¬ IsClosed {x}) :
    ∃ w : W, x ∈ P.obj.nonvanishingLocus w.val := by
  let := chartAlgebra U
  have h := P.obj.nonvanishingLocus_le v hv
  obtain ⟨r, hr⟩ := exists_independent_powers S hS _ (chart_not_maximal hU x h hx) C
  exact generates_of_independent_coefficients P hU x h v hv
    (fun i ↦ r.val ^ (i : ℕ)) hr (b r) (hb r) W hW

omit [X.Over (Spec (.of ℂ))] in
/-- Clear denominators on an affine nonvanishing chart once. For all larger
twists the resulting sections still realize the same functions in a frame. -/
theorem eventually_realize_coefficients [CompactSpace X] [QuasiSeparatedSpace X]
    (H L : InvertibleSheaf X) (s : Γ(H.obj, ⊤))
    (v : Γ(L.obj, H.obj.nonvanishingLocus s))
    {J : Type} [Fintype J] (r : J → Γ(X, H.obj.nonvanishingLocus s)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (P : InvertibleSheaf X),
      LineBundleClass.mk P = LineBundleClass.mk L * LineBundleClass.mk H ^ m →
      ∃ (w : Γ(P.obj, H.obj.nonvanishingLocus s)) (b : J → Γ(P.obj, ⊤)),
        P.obj.nonvanishingLocus w = L.obj.nonvanishingLocus v ∧
        ∀ j, P.obj.presheaf.map (H.obj.nonvanishingLocus s).leTop.op (b j) = r j • w := by
  let U := H.obj.nonvanishingLocus s
  obtain ⟨n, τ, hτ⟩ := exists_common_twistedExtensions L.obj
    (fun _ : J ↦ s) (fun j ↦ r j • v)
  refine ⟨n+1, fun m hm P hP ↦ ?_⟩
  have hm' : 0 < m := by omega
  choose a ha using fun j : J ↦
    exists_twistedExtension_of_le L.obj s (r j • v)
      (show n ≤ m by omega) ⟨τ j, hτ j⟩
  let Q := rightPow H m
  have he : LineBundleClass.mk (L.tensorProduct Q) = LineBundleClass.mk P := by
    rw [hP, LineBundleClass.mk_tensorProduct, ProjectiveFiniteness.rightPow_class]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp he
  let d := InvertibleSheaf.tensorProductObjIso L Q
  let g : L.obj ⊗ Q.obj ≅ P.obj := d.symm ≪≫ e
  let z : Γ(Q.obj, U) := tensorPowSection (H.obj.presheaf.map U.leTop.op s) m
  have hz : Q.obj.nonvanishingLocus z = U := by
    rw [nonvanishingLocus_positive_tensorPowSection H _ hm', nonvanishingLocus_map]
    exact inf_idem U
  refine ⟨g.hom.app U (tmulRight L.obj z v), fun j ↦ g.hom.app ⊤ (a j), ?_, fun j ↦ ?_⟩
  · change P.obj.nonvanishingLocus (e.hom.app U (d.inv.app U (tmulRight L.obj z v))) = _
    rw [nonvanishingLocus_hom_app e, nonvanishingLocus_tensorSectionOn (L := L) (M := Q),
      hz, inf_eq_left.mpr (L.obj.nonvanishingLocus_le v)]
  · have hnat := PresheafOfModulesOfCommRing.naturality_apply g.hom.val U.leTop.op (a j)
    change g.hom.app U ((L.obj ⊗ Q.obj).presheaf.map U.leTop.op (a j)) =
      P.obj.presheaf.map U.leTop.op (g.hom.app ⊤ (a j)) at hnat
    have heq : (L.obj ⊗ Q.obj).presheaf.map U.leTop.op (a j) =
        tmulRight L.obj z (r j • v) := ha j
    rw [← hnat, heq, LinearMap.map_smul, Scheme.Modules.Hom.app_smul]

end DKInequality.PicardAlgebraization
