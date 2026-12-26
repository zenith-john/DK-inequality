module

public import DKInequality.FourfoldComponentExceptional
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A rank-one point of the center near any transverse vertex. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A}

/-- The generic point of the axis on which only the upper right entry of
the two-by-two block varies specializes to every common zero of the coordinates. -/
private theorem matrix_axis_generization (x : PrimeSpectrum (UniversalMatrixRing k))
    (hx : ∀ i j, universalMatrix k i j ∈ x.asIdeal) :
    ∃ y : PrimeSpectrum (UniversalMatrixRing k), y ⤳ x ∧
      universalMatrix k 0 1 ∉ y.asIdeal ∧
      ∀ i j, (i, j) ≠ ((0 : Fin 2), (1 : Fin 3)) → universalMatrix k i j ∈ y.asIdeal := by
  let M := UniversalMatrixRing k
  let φ : M →+* M := matrixCoefficientMap C
    (fun i j ↦ if (i,j) = ((0 : Fin 2), (1 : Fin 3)) then universalMatrix k i j else 0)
  let q := Ideal.Quotient.mk x.asIdeal
  have he : q.comp φ = q := by
    apply ringHom_ext
    · intro c
      rw [RingHom.comp_apply, show φ (C c) = C c from matrixCoefficientMap_C _ _ c]
    · rintro ⟨i, j⟩
      change q (φ (universalMatrix k i j)) = q (universalMatrix k i j)
      dsimp only [φ]
      rw [matrixCoefficientMap_entry]
      split
      · rfl
      · rw [map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr (hx i j)]
  let y : PrimeSpectrum M := ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  refine ⟨y, (PrimeSpectrum.le_iff_specializes _ _).mp ?_, ?_, ?_⟩
  · change RingHom.ker φ ≤ x.asIdeal
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hp,
      map_zero]
  · change φ (universalMatrix k 0 1) ≠ 0
    dsimp only [φ]
    rw [matrixCoefficientMap_entry, ite_eq_left rfl]
    exact X_ne_zero _
  · intro i j hij
    change φ (universalMatrix k i j) = 0
    dsimp only [φ]
    rw [matrixCoefficientMap_entry, ite_eq_right hij]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The trace-zero rank-one locus meets every ambient open containing a
transverse vertex. This also works when the selected open is very small. -/
theorem exists_rankOne_center_near_vertex [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] (f : SectionMatrix L)
    [IsReduced (vertexIdeal f).subscheme] [IsFinite ((vertexIdeal f).subschemeι ≫ a)]
    (W : A.Opens) (z : (vertexIdeal f).subscheme) (hz : (vertexIdeal f).subschemeι z ∈ W) :
    ∃ x : A, x ∈ W ∧ x ∈ matrixNonzeroOpen f ∧
      x ∈ (determinantalIdeal f).support ∧ x ∈ (centerBaseIdeal f).support := by
  obtain ⟨V, v, r, hxV, hv, hr, he⟩ := exists_etale_vertex_frame a f z
  let α := incidenceBaseAlgebraMap k a V
  let φ := matrixCoefficientMap α r
  let g := Spec.map (CommRingCat.ofHom φ)
  have : Etale g := he
  let p := V.property.primeIdealOf ⟨(vertexIdeal f).subschemeι z, hxV⟩
  have hp : V.property.fromSpec p = (vertexIdeal f).subschemeι z :=
    V.property.fromSpec_primeIdealOf _
  have hs (x : PrimeSpectrum Γ(A, V)) (I : A.IdealSheafData) :
      V.property.fromSpec x ∈ I.support ↔ I.ideal V ≤ x.asIdeal := by
    change x ∈ V.property.fromSpec ⁻¹' (I.support : Set A) ↔ _
    rw [I.fromSpec_preimage_support V.property]
    rfl
  have hz' : V.property.fromSpec p ∈ (vertexIdeal f).support := by
    rw [hp]
    change _ ∈ ((vertexIdeal f).support : Set A)
    rw [← (vertexIdeal f).range_subschemeι]
    exact Set.mem_range_self z
  have hzp := (hs p _).mp hz'
  rw [vertexIdeal_eq_span_entryCoefficients f V v hv r hr] at hzp
  have hg (i j) : universalMatrix k i j ∈ (g p).asIdeal := by
    change φ (universalMatrix k i j) ∈ p.asIdeal
    dsimp only [φ]
    rw [matrixCoefficientMap_entry]
    exact hzp (Ideal.subset_span (Set.mem_range_self (i,j)))
  obtain ⟨y, hy, hne, haxis⟩ := matrix_axis_generization (g p) hg
  let U := V.property.fromSpec ⁻¹ᵁ W
  have hy' : y ∈ g '' (U : Set _) :=
    hy.mem_open (g.isOpenMap _ U.isOpen) ⟨p, by
      change V.property.fromSpec p ∈ W
      rwa [hp], rfl⟩
  obtain ⟨w, hw, hw'⟩ := hy'
  have hmem (i j) : r i j ∈ w.asIdeal ↔ universalMatrix k i j ∈ y.asIdeal := by
    rw [← hw']
    change _ ↔ φ (universalMatrix k i j) ∈ w.asIdeal
    dsimp only [φ]
    rw [matrixCoefficientMap_entry]
  have hrow (j) : r 1 j ∈ w.asIdeal := (hmem 1 j).mpr (haxis 1 j (by simp))
  refine ⟨V.property.fromSpec w, hw, ?_, (hs w _).mpr ?_, ?_⟩
  · rw [matrixNonzeroOpen_eq_vertex_support_compl]
    intro h
    have hl := (hs w _).mp h
    rw [vertexIdeal_eq_span_entryCoefficients f V v hv r hr] at hl
    exact hne ((hmem 0 1).mp (hl (Ideal.subset_span (Set.mem_range_self (0,1)))))
  · rw [determinantalIdeal_eq_span_entryMinor f V v hv (fun p ↦ r p.1 p.2) hr]
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact w.asIdeal.sub_mem (w.asIdeal.mul_mem_left _ (hrow j)) (w.asIdeal.mul_mem_left _ (hrow i))
  · have hpre : w ∈ ((centerBaseIdeal f).comap V.property.fromSpec).support := by
      rw [flagModelCenter_comap k (Equiv.refl _) (Equiv.refl _) f V v hv r hr α,
        flagSpecIdeal, comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
        flagModelCenter_map]
      change w ∈ ((ofIdealTop (X := Spec Γ(A, V)) _).support : Set (Spec Γ(A, V)))
      rw [coe_support_ofIdealTop, Spec_zeroLocus]
      change w ∈ PrimeSpectrum.zeroLocus _
      rw [PrimeSpectrum.mem_zeroLocus]
      let J := Ideal.span {r 0 2, r 1 2, r 0 0 + r 1 1}
      have hle : J ≤ w.asIdeal := by
        apply Ideal.span_le.mpr
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
        exact ⟨(hmem 0 2).mpr (haxis 0 2 (by decide)), hrow 2,
          w.asIdeal.add_mem ((hmem 0 0).mpr (haxis 0 0 (by decide))) (hrow 1)⟩
      intro b hb
      apply hle
      let e := Scheme.ΓSpecIso Γ(A, V)
      have hi : e.inv.hom b ∈ J.map e.inv.hom := hb
      have hback := Ideal.mem_map_of_mem e.hom.hom hi
      rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
        Ideal.map_id] at hback
      have hid : e.hom.hom (e.inv.hom b) = b := by
        change (e.inv ≫ e.hom).hom b = _
        rw [e.inv_hom_id]
        rfl
      rwa [hid] at hback
    rw [support_comap] at hpre
    exact hpre

end DKInequality.ProjectiveFourfold
