module

public import DKInequality.FourfoldVertexConstruction
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! First-order evaluation of a common space of global sections. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

/-- At a rational point, the constant function and a set of generators of
the point ideal span the first-order neighborhood over the ground field. -/
theorem span_quotient_square_one_insert_generators {k R ι : Type*}
    [Field k] [CommRing R] [Algebra k R] [Fintype ι]
    (I : Ideal R) (hI : Function.Surjective (algebraMap k (R ⧸ I)))
    (r : ι → R) (hr : Ideal.span (Set.range r) = I) :
    Submodule.span k (insert (1 : R ⧸ I ^ 2)
      (Set.range fun i ↦ Ideal.Quotient.mk (I ^ 2) (r i))) = ⊤ := by
  let q := Ideal.Quotient.mk (I ^ 2)
  let V := Submodule.span k (insert (1 : R ⧸ I ^ 2) (Set.range (q ∘ r)))
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := hI (Ideal.Quotient.mk I x)
  have hc' : x - algebraMap k R c ∈ I := by
    change Ideal.Quotient.mk I (algebraMap k R c) = Ideal.Quotient.mk I x at hc
    exact Ideal.Quotient.eq.mp hc.symm
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hr.symm ▸ hc')
  choose b hb using fun i ↦ hI (Ideal.Quotient.mk I (a i))
  have hmul (i : ι) : q (a i * r i) = b i • q (r i) := by
    have hbi := hb i
    change Ideal.Quotient.mk I (algebraMap k R (b i)) = Ideal.Quotient.mk I (a i) at hbi
    have hi : a i - algebraMap k R (b i) ∈ I := Ideal.Quotient.eq.mp hbi.symm
    have hi' : r i ∈ I := hr ▸ Ideal.subset_span (Set.mem_range_self i)
    rw [Algebra.smul_def, show algebraMap k (R ⧸ I ^ 2) (b i) = q (algebraMap k R (b i))
      from rfl, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [← sub_mul, pow_two]
    exact Ideal.mul_mem_mul hi hi'
  have hx : q x = c • (1 : R ⧸ I ^ 2) + ∑ i, b i • q (r i) := by
    calc
      q x = q (algebraMap k R c + ∑ i, a i * r i) := by
        rw [ha, add_sub_cancel]
      _ = _ := by
        rw [map_add, map_sum]
        simp only [hmul, Algebra.smul_def, mul_one]
        rfl
  change q x ∈ V
  rw [hx]
  apply V.add_mem
  · exact V.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  · exact V.sum_mem fun i _ ↦ V.smul_mem _ (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

/-- A fixed set of algebra generators together with one spans all first jets,
simultaneously at every rational point. -/
theorem span_quotient_square_of_adjoin {k R : Type*}
    [Field k] [CommRing R] [Algebra k R]
    (T : Set R) (h1 : 1 ∈ T) (hT : Algebra.adjoin k T = ⊤)
    (I : Ideal R) (hI : Function.Surjective (algebraMap k (R ⧸ I))) :
    Submodule.span k (Ideal.Quotient.mk (I ^ 2) '' T) = ⊤ := by
  let q := Ideal.Quotient.mk (I ^ 2)
  let V := Submodule.span k (q '' T)
  have hc (a : k) : q (algebraMap k R a) ∈ V := by
    have hone : (1 : R ⧸ I ^ 2) ∈ V := by
      rw [← map_one q]
      exact Submodule.subset_span (Set.mem_image_of_mem q h1)
    change algebraMap k (R ⧸ I ^ 2) a ∈ V
    simpa only [Algebra.smul_def, mul_one] using V.smul_mem a hone
  have he (x : R) : ∃ a : k, x - algebraMap k R a ∈ I := by
    obtain ⟨a, ha⟩ := hI (Ideal.Quotient.mk I x)
    exact ⟨a, Ideal.Quotient.eq.mp ha.symm⟩
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change q x ∈ V
  have hx : x ∈ Algebra.adjoin k T := hT.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Submodule.subset_span (Set.mem_image_of_mem q hy)
  | algebraMap a => exact hc a
  | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := he x
    obtain ⟨b, hb⟩ := he y
    have hm : q (x * y) = a • q y + b • q x - q (algebraMap k R (a * b)) := by
      rw [Algebra.smul_def, Algebra.smul_def,
        show algebraMap k (R ⧸ I ^ 2) a = q (algebraMap k R a) from rfl,
        show algebraMap k (R ⧸ I ^ 2) b = q (algebraMap k R b) from rfl,
        ← map_mul, ← map_mul, ← map_add, ← map_sub]
      apply Ideal.Quotient.eq.mpr
      rw [map_mul, pow_two]
      convert Ideal.mul_mem_mul ha hb using 1
      ring
    rw [hm]
    exact V.sub_mem (V.add_mem (V.smul_mem a hy) (V.smul_mem b hx)) (hc _)

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme}

set_option backward.isDefEq.respectTransparency false in
/-- One finite set of functions generates first jets everywhere on an affine chart. -/
theorem exists_affine_jet_generators (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    (V : A.affineOpens) :
    letI := affineMatrixAlgebra k a V
    ∃ T : Finset Γ(A, V), ∀ x : PrimeSpectrum Γ(A, V), x.asIdeal.IsMaximal →
      Submodule.span k (Ideal.Quotient.mk (x.asIdeal ^ 2) '' (T : Set Γ(A, V))) = ⊤ := by
  classical
  let R := Γ(A, V)
  let : Algebra k R := affineMatrixAlgebra k a V
  have ha : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap k a V)))
    rw [incidenceBaseAlgebraMap_spec]
    infer_instance
  have hf : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ha)
  obtain ⟨S, hS⟩ := hf.out
  refine ⟨insert 1 S, fun x hx ↦ span_quotient_square_of_adjoin _
    (Finset.mem_insert_self _ _) ?_ _ (affine_vertex_rational_quotient a V x hx)⟩
  exact top_unique (hS.ge.trans (Algebra.adjoin_mono fun y hy ↦ Finset.mem_insert_of_mem hy))

/-- One frame on the chart identifies a finite family of global sections
with functions whose images span every first infinitesimal neighborhood. -/
@[expose] def GeneratesFirstJetsOn (a : A ⟶ Spec (.of k)) (L : InvertibleSheaf A)
    (V : A.affineOpens) : Prop :=
  letI := affineMatrixAlgebra k a V
  ∃ (v : Γ(L.obj, V)) (T : Finset Γ(A, V)) (f : T → LineSection L),
    L.obj.nonvanishingLocus v = V.val ∧
    (∀ i : T, (f i).app V (1 : Γ(A, V)) = i.val • v) ∧
    ∀ x : PrimeSpectrum Γ(A, V), x.asIdeal.IsMaximal →
      Submodule.span k (Ideal.Quotient.mk (x.asIdeal ^ 2) '' (T : Set Γ(A, V))) = ⊤

set_option backward.isDefEq.respectTransparency false in
/-- A single positive power generates first jets on a finite affine cover. -/
theorem exists_power_generating_first_jets [CompactSpace A] [QuasiSeparatedSpace A]
    (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    (L : InvertibleSheaf A) (hL : HasAffineNonvanishingCover L) :
    ∃ (N : ℕ) (J : Finset A) (V : J → A.affineOpens), 0 < N ∧
      (∀ x : A, ∃ j, x ∈ (V j).val) ∧
      ∀ j, GeneratesFirstJetsOn a (rightPow L N) (V j) := by
  classical
  choose s hs ha using hL
  let U (x : A) := L.obj.nonvanishingLocus (s x)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set A))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hs x⟩)
  let V (j : J) : A.affineOpens := ⟨U j.val, ha j.val⟩
  choose T hT using fun j : J ↦ exists_affine_jet_generators a (V j)
  obtain ⟨N, hN, hf⟩ := exists_sections_with_common_chart_coefficients L
    (fun j : J ↦ s j.val) (ι := fun j ↦ ↥(T j)) (fun _ i ↦ i.val)
  refine ⟨N, J, V, hN, fun x ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  · obtain ⟨f, v, hv, he⟩ := hf j
    exact ⟨v, T j, f, hv, he, hT j⟩

/-- The fixed abelian sixfold admits a common polarization generating all first jets. -/
theorem exists_abelian_power_generating_first_jets :
    ∃ (N : ℕ) (J : Finset fourfoldAbelianBase.toScheme)
      (V : J → fourfoldAbelianBase.toScheme.affineOpens), 0 < N ∧
      (∀ x : fourfoldAbelianBase.toScheme, ∃ j, x ∈ (V j).val) ∧
      ∀ j, GeneratesFirstJetsOn fourfoldAbelianBase.toOver.hom
        (rightPow fourfoldHyperplane N) (V j) := by
  have : fourfoldAbelianBase.toScheme.IsProjectiveOver ℂ := fourfoldAbelianBase_projective
  have : IsProper fourfoldAbelianBase.toOver.hom := Scheme.IsProjectiveOver.isProper ℂ
  have : CompactSpace fourfoldAbelianBase.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace fourfoldAbelianBase.toOver.hom
  have : QuasiSeparatedSpace fourfoldAbelianBase.toScheme :=
    (quasiSeparated_iff_quasiSeparatedSpace fourfoldAbelianBase.toOver.hom).mp inferInstance
  exact exists_power_generating_first_jets fourfoldAbelianBase.toOver.hom
    fourfoldHyperplane fourfoldHyperplane_hasAffineNonvanishingCover

open AlgebraicGeometry.Scheme.Modules

omit [IsAlgClosed k] in
set_option backward.isDefEq.respectTransparency false in
/-- In a generating chart, six independently prescribed first jets at a
closed point lift to an actual global matrix in the same line bundle. -/
theorem GeneratesFirstJetsOn.exists_matrix {a : A ⟶ Spec (.of k)}
    {L : InvertibleSheaf A} {V : A.affineOpens} (h : GeneratesFirstJetsOn a L V) :
    ∃ v : Γ(L.obj, V), L.obj.nonvanishingLocus v = V.val ∧
      ∀ (x : PrimeSpectrum Γ(A, V)), x.asIdeal.IsMaximal →
      ∀ b : Fin 2 → Fin 3 → Γ(A, V) ⧸ x.asIdeal ^ 2,
      ∃ (f : SectionMatrix L) (r : Fin 2 → Fin 3 → Γ(A, V)), ∀ i j,
        (f i j).app V (1 : Γ(A, V)) = r i j • v ∧
        Ideal.Quotient.mk (x.asIdeal ^ 2) (r i j) = b i j := by
  let := affineMatrixAlgebra k a V
  obtain ⟨v, T, f, hv, hf, hT⟩ := h
  refine ⟨v, hv, fun x hx b ↦ ?_⟩
  let q := Ideal.Quotient.mk (x.asIdeal ^ 2)
  have lift (z : Γ(A, V) ⧸ x.asIdeal ^ 2) :
      ∃ (s : Γ(L.obj, ⊤)) (r : Γ(A, V)),
        L.obj.presheaf.map V.val.leTop.op s = r • v ∧ q r = z := by
    have hz : z ∈ Submodule.span k (q '' (T : Set Γ(A, V))) := by
      rw [show Submodule.span k (q '' (T : Set Γ(A, V))) = ⊤ from hT x hx]
      exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, rfl⟩ := hy
      exact ⟨(f ⟨r, hr⟩).app ⊤ (1 : Γ(A, ⊤)), r,
        (LineSection.restrict_app_one _ V.val).trans (hf ⟨r, hr⟩), rfl⟩
    | zero => exact ⟨0, 0, by rw [map_zero, zero_smul], map_zero q⟩
    | add y z _ _ hy hz =>
      obtain ⟨s, r, hs, rfl⟩ := hy
      obtain ⟨t, u, ht, rfl⟩ := hz
      exact ⟨s + t, r + u, by rw [map_add, hs, ht, add_smul], map_add q r u⟩
    | smul c y _ hy =>
      obtain ⟨s, r, hs, rfl⟩ := hy
      let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm
      have hc : (a.appLE ⊤ V.val le_top).hom.comp e.toRingHom = incidenceBaseAlgebraMap k a V := by
        have hspec : Spec.map (CommRingCat.ofHom ((a.appLE ⊤ V.val le_top).hom.comp e.toRingHom)) =
            Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap k a V)) := by
          rw [incidenceBaseAlgebraMap_spec]
          exact (V.property.fromSpec_comp_eq_SpecMap a).symm
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
      refine ⟨a.appTop (e c) • s, algebraMap k Γ(A, V) c * r, ?_, ?_⟩
      · rw [L.obj.map_smul, hs, ← mul_smul]
        change ((a.appLE ⊤ V.val le_top).hom.comp e.toRingHom c * r) • v = _
        rw [hc]
        rfl
      · rw [map_mul, Algebra.smul_def]
        rfl
  choose s r hs using fun i j ↦ lift (b i j)
  let F : SectionMatrix L := fun i j ↦ L.obj.unitHomEquivTop.symm (s i j)
  refine ⟨F, r, fun i j ↦ ⟨?_, (hs i j).2⟩⟩
  have htop : (F i j).app ⊤ (1 : Γ(A, ⊤)) = s i j :=
    (unitHomEquivTop_apply L.obj _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [← LineSection.restrict_app_one, htop]
  exact (hs i j).1

/-- A single power works at every closed point of the chosen sixfold.
The frame and neighborhood are chosen before the matrix jets. -/
theorem exists_abelian_power_with_matrix_jet_interpolation :
    let A := fourfoldAbelianBase.toScheme
    ∃ N : ℕ, 0 < N ∧ ∀ x : A, IsClosed ({x} : Set A) →
      ∃ (V : A.affineOpens) (hx : x ∈ V.val) (v : Γ((rightPow fourfoldHyperplane N).obj, V)),
        (rightPow fourfoldHyperplane N).obj.nonvanishingLocus v = V.val ∧
        let P := (V.property.primeIdealOf ⟨x, hx⟩).asIdeal
        ∀ b : Fin 2 → Fin 3 → Γ(A, V) ⧸ P ^ 2,
        ∃ (f : SectionMatrix (rightPow fourfoldHyperplane N)) (r : Fin 2 → Fin 3 → Γ(A, V)),
          ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v ∧
            Ideal.Quotient.mk (P ^ 2) (r i j) = b i j := by
  obtain ⟨N, J, V, hN, hc, hg⟩ := exists_abelian_power_generating_first_jets
  refine ⟨N, hN, fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hc x
  obtain ⟨v, hv, h⟩ := (hg j).exists_matrix
  exact ⟨V j, hj, v, hv, h _ ((V j).property.primeIdealOf_isMaximal_of_isClosed ⟨x, hj⟩ hx)⟩

end DKInequality.ProjectiveFourfold
