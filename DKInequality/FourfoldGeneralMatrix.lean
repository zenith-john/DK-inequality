module

public import DKInequality.FourfoldGeneralCoefficients
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-! Global choice of a transverse section matrix on the abelian sixfold. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {A : Scheme}

set_option backward.isDefEq.respectTransparency false in
/-- Apply one linear combination to global sections. In any affine frame
its coefficient is the corresponding linear combination of the functions. -/
theorem exists_matrix_of_global_combinations
    (a : A ⟶ Spec (.of ℂ)) (L : InvertibleSheaf A) {T : Type} [Fintype T]
    (s : T → Γ(L.obj, ⊤)) (c : MatrixEntry → T → ℂ) :
    ∃ f : SectionMatrix L, ∀ (V : A.affineOpens) (v : Γ(L.obj, V))
      (r : T → Γ(A, V)), (∀ t, L.obj.presheaf.map V.val.leTop.op (s t) = r t • v) →
      ∀ i j, (f i j).app V (1 : Γ(A, V)) =
        (∑ t, incidenceBaseAlgebraMap ℂ a V (c (i, j) t) * r t) • v := by
  let e := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm
  let u (p : MatrixEntry) := ∑ t, a.appTop (e (c p t)) • s t
  let f : SectionMatrix L := fun i j ↦ L.obj.unitHomEquivTop.symm (u (i, j))
  refine ⟨f, fun V v r hr i j ↦ ?_⟩
  have hc : (a.appLE ⊤ V.val le_top).hom.comp e.toRingHom = incidenceBaseAlgebraMap ℂ a V := by
    have hspec : Spec.map (CommRingCat.ofHom ((a.appLE ⊤ V.val le_top).hom.comp e.toRingHom)) =
        Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap ℂ a V)) := by
      rw [incidenceBaseAlgebraMap_spec]
      exact (V.property.fromSpec_comp_eq_SpecMap a).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have htop : (f i j).app ⊤ (1 : Γ(A, ⊤)) = u (i, j) :=
    (unitHomEquivTop_apply L.obj _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [← LineSection.restrict_app_one, htop]
  unfold u
  rw [map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [L.obj.map_smul, hr, ← mul_smul, ← hc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every closed point on a smooth complex sixfold has cotangent dimension
six on any affine chart containing it. -/
theorem affine_cotangent_finrank_six (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a]
    (V : A.affineOpens) (x : V.val) (hx : IsClosed ({x.val} : Set A)) :
    let P := (V.property.primeIdealOf x).asIdeal
    Module.finrank (Γ(A, V) ⧸ P) P.Cotangent = 6 := by
  let P := (V.property.primeIdealOf x).asIdeal
  let S := A.presheaf.stalk x.val
  let : Algebra Γ(A, V) S := (A.presheaf.germ V.val x.val x.property).hom.toAlgebra
  have : P.IsMaximal := V.property.primeIdealOf_isMaximal_of_isClosed x hx
  have : IsLocalization.AtPrime S P := V.property.isLocalization_stalk x
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  have : IsRegularLocalRing S := isRegularLocalRing_stalk_of_smooth a x.val
  have hdim : ringKrullDim S = 6 :=
    ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq a 6).mp inferInstance).2 x.val hx
  exact_mod_cast ((Ideal.isRegularLocalRing_iff_finrank_cotangent P S).mp inferInstance).trans hdim



/-- A chartwise certificate for general coefficients. The derivations are
absolute, so they can differentiate the complex coefficients themselves. -/
@[expose] def HasDualEntryDerivations {L : InvertibleSheaf A} (f : SectionMatrix L) : Prop :=
  ∀ x : A, ∃ (V : A.affineOpens) (_ : x ∈ V.val) (v : Γ(L.obj, V)) (r : MatrixEntry → Γ(A, V)),
    L.obj.nonvanishingLocus v = V.val ∧
    (∀ i l, (f i l).app V (1 : Γ(A, V)) = r (i, l) • v) ∧
    ∃ hq : Algebra ℚ Γ(A, V), letI := hq
    ∃ d : MatrixEntry → Derivation ℚ Γ(A, V) Γ(A, V),
      ∀ p q, d p (r q) = if q = p then 1 else 0

set_option backward.isDefEq.respectTransparency false in
/-- A finite system of generating sections on a smooth complex scheme
admits six linear combinations with dual derivations on every chart. -/
theorem exists_matrix_with_dual_entry_derivations_of_cover
    (a : A ⟶ Spec (.of ℂ)) [Smooth a]
    (L : InvertibleSheaf A) {J : Type} [Fintype J]
    (s : J → Γ(L.obj, ⊤)) (V : J → A.affineOpens)
    (hV : ∀ j, L.obj.nonvanishingLocus (s j) = (V j).val)
    (hcover : ∀ x : A, ∃ j, x ∈ (V j).val) :
    ∃ f : SectionMatrix L, HasDualEntryDerivations f := by
  classical
  let R (j : J) := Γ(A, V j)
  let v (j : J) := L.obj.presheaf.map (V j).val.leTop.op (s j)
  have hv (j : J) : L.obj.nonvanishingLocus (v j) = (V j).val := by
    unfold v
    rw [nonvanishingLocus_map, hV, inf_idem]
  have hcoeff (j t : J) : ∃ z : R j,
      L.obj.presheaf.map (V j).val.leTop.op (s t) = z • v j ∧ (t = j → z = 1) := by
    by_cases he : t = j
    · subst t
      exact ⟨1, (one_smul _ _).symm, fun _ ↦ rfl⟩
    obtain ⟨z, hz⟩ := surjective_smul_of_le_nonvanishingLocus (hv j).ge
      (L.obj.presheaf.map (V j).val.leTop.op (s t))
    exact ⟨z, hz.symm, fun h ↦ (he h).elim⟩
  choose r hr hr1 using hcoeff
  let : ∀ j, Algebra ℂ (R j) := fun j ↦ affineMatrixAlgebra ℂ a (V j)
  let : ∀ j, Algebra ℚ (R j) := fun j ↦
    ((algebraMap ℂ (R j)).comp (algebraMap ℚ ℂ)).toAlgebra
  have : ∀ j, IsScalarTower ℚ ℂ (R j) := fun j ↦ IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ∀ j, Algebra.FormallySmooth ℂ (R j) := by
    intro j
    have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (R j)))) := by
      change Smooth (Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap ℂ a (V j))))
      rw [incidenceBaseAlgebraMap_spec]
      infer_instance
    have : Algebra.Smooth ℂ (R j) := RingHom.smooth_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
    infer_instance
  obtain ⟨c, hc⟩ := exists_general_affine_matrix (fun j ↦ ↥(R j)) r
  obtain ⟨f, hf⟩ := exists_matrix_of_global_combinations a L s c
  refine ⟨f, fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcover x
  let u (p : MatrixEntry) : R j := ∑ t, algebraMap ℂ (R j) (c p t) * r j t
  obtain ⟨d, hd⟩ := hc j j
  refine ⟨V j, hj, v j, u, hv j, hf (V j) (v j) (r j) (hr j), inferInstanceAs (Algebra ℚ (R j)),
    d, fun p q ↦ ?_⟩
  simpa only [hr1 j j rfl] using hd p q

set_option backward.isDefEq.respectTransparency false in
/-- Dual entry derivations imply transversality of all six zero divisors. -/
theorem HasDualEntryDerivations.transverseVertices
    (a : A ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension 6 a]
    {L : InvertibleSheaf A} {f : SectionMatrix L} (h : HasDualEntryDerivations f) :
    TransverseVertices f := by
  intro x hx hclosed
  obtain ⟨V, hj, v, u, hv, he, hQ, d, hd⟩ := h x
  let y := V.property.primeIdealOf ⟨x, hj⟩
  have hmax : y.asIdeal.IsMaximal := V.property.primeIdealOf_isMaximal_of_isClosed ⟨x, hj⟩ hclosed
  have hy : y ∈ V.property.fromSpec ⁻¹' ((vertexIdeal f).support : Set A) := by
    change V.property.fromSpec (V.property.primeIdealOf ⟨x, hj⟩) ∈ (vertexIdeal f).support
    rw [V.property.fromSpec_primeIdealOf]
    exact hx
  rw [(vertexIdeal f).fromSpec_preimage_support V.property] at hy
  change (vertexIdeal f).ideal V ≤ y.asIdeal at hy
  rw [vertexIdeal_eq_span_entryCoefficients f V v hv (fun i l ↦ u (i, l)) he] at hy
  refine ⟨V, hj, v, fun i l ↦ u (i, l), hv, he, ?_⟩
  exact le_span_sup_square_of_dual_derivations y.asIdeal u
    (fun p ↦ hy (Ideal.subset_span (Set.mem_range_self p)))
    ((show Fintype.card MatrixEntry = 6 by decide).trans
      (affine_cotangent_finrank_six a V ⟨x, hj⟩ hclosed).symm)
    d 1 (hmax.ne_top ∘ (Ideal.eq_top_iff_one _).mpr) hd

/-- A single matrix in the original polarization admits chartwise dual
derivations simultaneously on the entire abelian sixfold. -/
theorem exists_abelian_matrix_with_dual_entry_derivations :
    ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f := by
  classical
  let A := fourfoldAbelianBase.toScheme
  let a := fourfoldAbelianBase.toOver.hom
  have : A.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace a
  choose s hs ha using fourfoldHyperplane_hasAffineNonvanishingCover
  let U (x : A) := fourfoldHyperplane.obj.nonvanishingLocus (s x)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set A))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hs x⟩)
  let V (j : J) : A.affineOpens := ⟨U j.val, ha j.val⟩
  have hcover (x : A) : ∃ j, x ∈ (V j).val := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  have : Smooth a := SmoothOfRelativeDimension.smooth 6 a
  exact exists_matrix_with_dual_entry_derivations_of_cover a fourfoldHyperplane
    (fun j : J ↦ s j.val) V (fun _ ↦ rfl) hcover

/-- General matrices in the original polarization have finite reduced
vertex scheme. Nonemptiness is a separate intersection question. -/
theorem exists_abelian_matrix_transverse_vertices :
    ∃ f : SectionMatrix fourfoldHyperplane, TransverseVertices f ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ fourfoldAbelianBase.toOver.hom) ∧
      IsReduced (vertexIdeal f).subscheme := by
  let a := fourfoldAbelianBase.toOver.hom
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper a := Scheme.IsProjectiveOver.isProper ℂ
  obtain ⟨f, h⟩ := exists_abelian_matrix_with_dual_entry_derivations
  have hf := h.transverseVertices a
  exact ⟨f, hf, (transverseVertices_iff_finite_reduced a f).mp hf⟩

end DKInequality.ProjectiveFourfold
