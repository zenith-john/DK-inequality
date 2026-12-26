module

public import DKInequality.ThreefoldAmbientGraphChart
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! In the two Rees charts of the elementary graph, the exceptional ideals
multiply to the pullback of the Cartier equation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open Polynomial reesAlgebra
open scoped nonZeroDivisors

public section
noncomputable section
namespace DKInequality

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace GraphDivisors

variable {R : Type u} [CommRing R]

/-- The ideal sheaf on an affine spectrum given by an ideal in its coordinate ring. -/
abbrev onSpec (I : Ideal R) : (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)

abbrev pair (t : R) := onSpec (Ideal.span ({C t, X} : Set R[X]))
abbrev principal (t : R) := onSpec (Ideal.span ({C t} : Set R[X]))

private theorem pair_comap {S : Type u} [CommRing S] [Algebra R S] (t : R) (x : S)
    {y : S} (hy : Ideal.span {algebraMap R S t, x} = Ideal.span {y}) :
    (pair t).comap (Spec.map (CommRingCat.ofHom (aeval x : R[X] →ₐ[R] S).toRingHom)) =
      onSpec (Ideal.span {y}) := by
  rw [pair, onSpec, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  simp only [onSpec, CommRingCat.hom_ofHom, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, aeval_X, hy]

private theorem principal_comap {S : Type u} [CommRing S] [Algebra R S] (t : R) (x : S) :
    (principal t).comap (Spec.map (CommRingCat.ofHom (aeval x : R[X] →ₐ[R] S).toRingHom)) =
      onSpec (Ideal.span {algebraMap R S t}) := by
  rw [principal, onSpec, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  simp only [onSpec, CommRingCat.hom_ofHom, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]

/-- For the morphism `[1:ty]` the inverse image of the signed center is `(t)`. -/
theorem regular (t : R) (J : (projectiveLine R).IdealSheafData)
    (hJ : J.comap (projectiveLine.polynomialChartι R 0) = pair t) :
    J.comap (elementaryGraphRegularChartMap t) = principal t := by
  rw [elementaryGraphRegularChartMap, Scheme.IdealSheafData.comap_comp, hJ]
  exact pair_comap t (C t * X) (Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right _ _))

private theorem secondProjection {S : Type u} [CommRing S] [Algebra R S]
    (x y : S) (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (eval₂RingHom (aeval x : R[X] →ₐ[R] S).toRingHom y)) ≫
      projectiveLine.polynomialChartι R[X] i ≫ projectiveLine.baseChangeProjection R R[X] =
    Spec.map (CommRingCat.ofHom (aeval y : R[X] →ₐ[R] S).toRingHom) ≫
      projectiveLine.polynomialChartι R i := by
  rw [projectiveLine_polynomialChartι_comp_baseChangeProjection, ← Spec.map_comp_assoc]
  apply congrArg (· ≫ projectiveLine.polynomialChartι R i)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change eval₂RingHom (aeval x : R[X] →ₐ[R] S).toRingHom y ((C r).map (algebraMap R R[X])) = _
    simp [Polynomial.algebraMap_eq]
  · change eval₂RingHom (aeval x : R[X] →ₐ[R] S).toRingHom y
      ((X : R[X]).map (algebraMap R R[X])) = _
    simp

private def cover (t : R) (ht : t ∈ R⁰) :
    (Proj (grade (elementaryCenter t))).OpenCover :=
  .mkOfCovers Bool
    (fun b => if b then Spec (.of R[X]) else Spec (.of (NodeAlgebra R t)))
    (fun | true => elementaryGraphTChartι t ht | false => elementaryGraphXChartι t ht)
    (fun z => by
      have hz : z ∈ (elementaryGraphXChartι t ht).opensRange ⊔
          (elementaryGraphTChartι t ht).opensRange := by rw [elementaryGraphCharts_cover]; trivial
      rcases TopologicalSpace.Opens.mem_sup.mp hz with hx | ht'
      · exact ⟨false, hx⟩
      · exact ⟨true, ht'⟩)
    (fun | true => inferInstanceAs (IsOpenImmersion (elementaryGraphTChartι t ht))
         | false => inferInstanceAs (IsOpenImmersion (elementaryGraphXChartι t ht)))

/-- On the node chart `xv=t`, the two ideals are `(x)` and `(v)`.
On the `t` chart they are `(t)` and the unit ideal. -/
theorem rees (t : R) (ht : t ∈ R⁰) (J : (projectiveLine R).IdealSheafData)
    (h₀ : J.comap (projectiveLine.polynomialChartι R 0) = pair t)
    (h₁ : J.comap (projectiveLine.polynomialChartι R 1) = ⊤) :
    let q := Proj.toSpecCoeff (grade (elementaryCenter t))
    let u := elementaryGraphProjectiveEmbedding t ≫ projectiveLine.baseChangeProjection R R[X]
    (principal t).comap q = (pair t).comap q * J.comap u := by
  intro q u
  apply Scheme.IdealSheafData.ext_of_comap_openCover (cover t ht)
  rintro (_ | _)
  · let x := NodeAlgebra.coord t 0
    let y := NodeAlgebra.coord t 1
    have h : x * y = algebraMap R (NodeAlgebra R t) t := NodeAlgebra.coord_zero_mul_coord_one t
    have hx : Ideal.span {algebraMap R (NodeAlgebra R t) t, x} = Ideal.span {x} :=
      Ideal.span_pair_eq_span_right_iff_dvd.mpr ⟨y, h.symm⟩
    have hy : Ideal.span {algebraMap R (NodeAlgebra R t) t, y} = Ideal.span {y} :=
      Ideal.span_pair_eq_span_right_iff_dvd.mpr ⟨x, h.symm.trans (mul_comm _ _)⟩
    change ((principal t).comap q).comap (elementaryGraphXChartι t ht) =
      ((pair t).comap q * J.comap u).comap (elementaryGraphXChartι t ht)
    dsimp only [q, u]
    rw [Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      elementaryGraphXChartι_toSpecCoeff, ← Category.assoc, elementaryGraphXChartι_projectiveEmbedding,
      Category.assoc, secondProjection x y 0, Scheme.IdealSheafData.comap_comp J, h₀,
      principal_comap, pair_comap t x hx, pair_comap t y hy]
    unfold onSpec
    rw [← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul, Ideal.span_singleton_mul_span_singleton, h]
  · change ((principal t).comap q).comap (elementaryGraphTChartι t ht) =
      ((pair t).comap q * J.comap u).comap (elementaryGraphTChartι t ht)
    dsimp only [q, u]
    rw [Scheme.IdealSheafData.comap_mul, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      elementaryGraphTChartι_toSpecCoeff, ← Category.assoc, elementaryGraphTChartι_projectiveEmbedding,
      Category.assoc, secondProjection (C t * X) X 1, Scheme.IdealSheafData.comap_comp J, h₁,
      Scheme.IdealSheafData.comap_top, principal_comap,
      pair_comap t (C t * X) (Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right _ _))]
    exact (mul_one _).symm

/-- Transfer the product identity from the two explicit charts to the graph closure. -/
theorem closure (t : R) (ht : t ∈ R⁰) (J : (projectiveLine R).IdealSheafData)
    (h₀ : J.comap (projectiveLine.polynomialChartι R 0) = pair t)
    (h₁ : J.comap (projectiveLine.polynomialChartι R 1) = ⊤) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    let q := projectiveLine R ↘ Spec (.of R)
    let U := elementaryGraphInvertibleOpen t
    let g := elementaryGraphOnInvertibleOpenOverBase t
    let h := elementaryGraphOnInvertibleOpenOverBase_over t
    let p := graphClosureFst f q U g h
    (principal t).comap p = (pair t).comap p * J.comap (graphClosureSnd f q U g h) := by
  intro f q U g h p
  obtain ⟨e, he, he'⟩ := elementaryGraph_blownUpGraphClosure t ht
  have H := rees t ht J h₀ h₁
  dsimp only at H
  rw [← he, ← he', Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_mul] at H
  have hh := congrArg (fun I ↦ Scheme.IdealSheafData.comap I e.inv) H
  simpa only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Scheme.IdealSheafData.comap_id] using hh

end GraphDivisors
end DKInequality