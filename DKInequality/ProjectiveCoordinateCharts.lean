module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-! Coordinate functions on the affine charts of polynomial projective space. -/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial

public section
namespace DKInequality

noncomputable section
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {ι : Type u}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R

/-- Polynomial projective space with total-degree grading. -/
abbrev polynomialProjective (ι : Type u) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule ι R)

theorem projectiveCoordinate_mem_one (i : ι) : MvPolynomial.X i ∈ 𝒜 1 :=
  MvPolynomial.isHomogeneous_X R i

/-- The chart's degree-zero coordinate ring. -/
abbrev polynomialProjectiveChartRing (i : ι) :=
  Away 𝒜 (MvPolynomial.X i)

/-- The coordinate ratio `xⱼ/xᵢ` on the chart indexed by `i`. -/
@[expose] def polynomialProjectiveRatio (i j : ι) : polynomialProjectiveChartRing R i :=
  Away.mk 𝒜 (projectiveCoordinate_mem_one R i) 1 (MvPolynomial.X j)
    (by simpa using projectiveCoordinate_mem_one R j)

@[simp]
theorem polynomialProjectiveRatio_self (i : ι) : polynomialProjectiveRatio R i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [polynomialProjectiveRatio, Away.val_mk, val_one, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq_mul]
  simp

private theorem aeval_polynomialProjectiveRatio (i : ι) {n : ℕ} {p : MvPolynomial ι R}
    (hp : p ∈ 𝒜 n) :
    aeval (polynomialProjectiveRatio R i) p =
      Away.mk 𝒜 (projectiveCoordinate_mem_one R i) n p (by simpa using hp) := by
  apply HomogeneousLocalization.val_injective
  let T := Localization.Away (MvPolynomial.X (R := R) i)
  let a : T := Localization.mk 1 ⟨MvPolynomial.X i, 1, pow_one _⟩
  have hcoord : (algebraMap (polynomialProjectiveChartRing R i) T) ∘
      polynomialProjectiveRatio R i = fun j =>
        a * ((algebraMap (MvPolynomial ι R) T) ∘ MvPolynomial.X) j := by
    ext j
    rw [Function.comp_apply, HomogeneousLocalization.algebraMap_apply,
      polynomialProjectiveRatio, Away.val_mk, Function.comp_apply,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    congr 1 <;> simp
  have hbase : (algebraMap (polynomialProjectiveChartRing R i) T).comp
      (algebraMap R _) = (algebraMap (MvPolynomial ι R) T).comp (algebraMap R _) :=
    (IsScalarTower.algebraMap_eq R _ T).symm.trans (IsScalarTower.algebraMap_eq R _ T)
  rw [aeval_def, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, hbase, hcoord,
    ((mem_homogeneousSubmodule n p).mp hp).eval₂_const_mul, ← eval₂_comp_left]
  rw [show (eval₂ (algebraMap R (MvPolynomial ι R)) MvPolynomial.X p) = p from eval₂_eta p,
    Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
  congr 1
  · simp
  · exact Subtype.ext (by simp)

/-- The coordinate ratios generate the entire affine chart ring over the base. -/
theorem polynomialProjectiveRatio_surjective (i : ι) :
    Function.Surjective (aeval (R := R) (polynomialProjectiveRatio R i)) := by
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective 𝒜 (projectiveCoordinate_mem_one R i) z
  exact ⟨p, aeval_polynomialProjectiveRatio R i (by simpa using hp)⟩

/-- The coordinate functions generate the irrelevant ideal. -/
theorem polynomialProjective_irrelevant_le :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro p hp
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hp
  obtain ⟨n, hn, hp⟩ := hp
  change p ∈ idealOfVars ι R
  simpa only [pow_one] using (mem_pow_idealOfVars_iff 1 p).mpr fun s hs ↦ by
    rw [Finsupp.degree_eq_weight_one]
    exact (hp (mem_support_iff.mp hs)).symm ▸ hn

/-- The standard affine coordinate opens cover polynomial projective space. -/
theorem polynomialProjectiveChart_cover :
    (⨆ i : ι, Proj.basicOpen 𝒜 (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (polynomialProjective_irrelevant_le R)

/-- The affine chart immersion indexed by a coordinate. -/
abbrev polynomialProjectiveChartι (i : ι) :
    Spec (.of (polynomialProjectiveChartRing R i)) ⟶ polynomialProjective R ι :=
  Proj.awayι 𝒜 (MvPolynomial.X i) (projectiveCoordinate_mem_one R i) one_pos

theorem polynomialProjectiveChartι_over (i : ι) :
    polynomialProjectiveChartι R i ≫ Proj.toSpecCoeff 𝒜 =
      Spec.algebraMap R (polynomialProjectiveChartRing R i) :=
  Proj.awayι_toSpecCoeff 𝒜 (projectiveCoordinate_mem_one R i) one_pos

/-- Assigning an invertible value to one variable makes the coordinate system
unimodular. -/
theorem map_irrelevant_eq_top_of_unit_coordinate {S : Type u} [CommRing S]
    (f : MvPolynomial ι R →+* S) (i : ι) (h : IsUnit (f (MvPolynomial.X i))) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤ := by
  have hmem : MvPolynomial.X i ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (i := 1) one_pos (projectiveCoordinate_mem_one R i)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hmem) h

/-- The chart's ring map to the global coordinate system sends the pivot
to one and the other coordinates to their ratios. -/
def polynomialProjectiveChartCoordinates (i : ι) :
    MvPolynomial ι R →+* Γ(Spec (.of (polynomialProjectiveChartRing R i)), ⊤) :=
  (Scheme.ΓSpecIso _).inv.hom.comp (aeval (R := R) (polynomialProjectiveRatio R i)).toRingHom

@[simp]
theorem polynomialProjectiveChartCoordinates_X (i z : ι) :
    polynomialProjectiveChartCoordinates R i (MvPolynomial.X z) =
      (Scheme.ΓSpecIso (.of (polynomialProjectiveChartRing R i))).inv
        (polynomialProjectiveRatio R i z) := by
  simp [polynomialProjectiveChartCoordinates]

theorem polynomialProjectiveChartCoordinates_irrelevant (i : ι) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (polynomialProjectiveChartCoordinates R i) = ⊤ := by
  apply map_irrelevant_eq_top_of_unit_coordinate R _ i
  simp [polynomialProjectiveChartCoordinates]

theorem polynomialProjectiveChartι_fromCoordinates (i : ι) :
    Proj.fromOfGlobalSections 𝒜 (polynomialProjectiveChartCoordinates R i)
      (polynomialProjectiveChartCoordinates_irrelevant R i) = polynomialProjectiveChartι R i := by
  let a : MvPolynomial ι R →+* polynomialProjectiveChartRing R i :=
    (aeval (R := R) (polynomialProjectiveRatio R i)).toRingHom
  have ha : a (MvPolynomial.X i) = 1 := by simp [a]
  have hu : IsUnit (a (MvPolynomial.X i)) := by rw [ha]; exact isUnit_one
  have hir := map_irrelevant_eq_top_of_unit_coordinate R a i hu
  have h : Away.lift 𝒜 a hu = RingHom.id (polynomialProjectiveChartRing R i) := by
    apply RingHom.ext
    intro z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective 𝒜 (projectiveCoordinate_mem_one R i) z
    have hunit : hu.unit = 1 := Units.ext (hu.unit_spec.trans ha)
    rw [Away.lift_mk, hunit]
    simp only [one_pow, inv_one, Units.val_one, mul_one, RingHom.id_apply]
    exact aeval_polynomialProjectiveRatio R i (by simpa using hp)
  calc
    _ = Spec.map (CommRingCat.ofHom (Away.lift 𝒜 a hu)) ≫ polynomialProjectiveChartι R i :=
      Proj.fromOfGlobalSections_Spec_eq_awayLift a hir one_pos (projectiveCoordinate_mem_one R i) hu
    _ = _ := by rw [h, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- Two maps to coordinate charts that agree in projective space
have normalized coordinates proportional by a single unit. -/
theorem polynomialProjectiveChartCoordinates_rescale {W : Scheme.{u}}
    {i j : ι} (a : W ⟶ Spec (.of (polynomialProjectiveChartRing R i)))
    (b : W ⟶ Spec (.of (polynomialProjectiveChartRing R j)))
    (h : a ≫ polynomialProjectiveChartι R i = b ≫ polynomialProjectiveChartι R j) :
    ∃ c : Γ(W, ⊤)ˣ, ∀ z : ι,
      b.appTop (polynomialProjectiveChartCoordinates R j (MvPolynomial.X z)) =
        c * a.appTop (polynomialProjectiveChartCoordinates R i (MvPolynomial.X z)) := by
  let F := a.appTop.hom.comp (polynomialProjectiveChartCoordinates R i)
  let G := b.appTop.hom.comp (polynomialProjectiveChartCoordinates R j)
  have hF : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map F = ⊤ := by
    rw [← Ideal.map_map, polynomialProjectiveChartCoordinates_irrelevant, Ideal.map_top]
  have hG : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map G = ⊤ := by
    rw [← Ideal.map_map, polynomialProjectiveChartCoordinates_irrelevant, Ideal.map_top]
  have hmap : Proj.fromOfGlobalSections 𝒜 F hF = Proj.fromOfGlobalSections 𝒜 G hG := by
    dsimp only [F, G]
    rw [← Proj.fromOfGlobalSections_naturality 𝒜 _
      (polynomialProjectiveChartCoordinates_irrelevant R i) a,
      ← Proj.fromOfGlobalSections_naturality 𝒜 _
        (polynomialProjectiveChartCoordinates_irrelevant R j) b,
      polynomialProjectiveChartι_fromCoordinates, polynomialProjectiveChartι_fromCoordinates]
    exact h
  have hu : IsUnit (F (MvPolynomial.X i)) := by
    simp [F, polynomialProjectiveChartCoordinates]
  have htop : W.basicOpen (G (MvPolynomial.X i)) = ⊤ := by
    rw [← Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 G hG one_pos
      (projectiveCoordinate_mem_one R i), ← hmap,
      Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 F hF one_pos
        (projectiveCoordinate_mem_one R i), W.basicOpen_of_isUnit hu]
  have hv : IsUnit (G (MvPolynomial.X i)) := by
    have hunit (U : W.Opens) (hU : U = W.basicOpen (G (MvPolynomial.X i))) :
        IsUnit (W.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (G (MvPolynomial.X i))) := by
      subst U
      exact W.toRingedSpace.isUnit_res_basicOpen _
    simpa using hunit ⊤ htop.symm
  rw [Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift F hF one_pos
    (projectiveCoordinate_mem_one R i) hu,
    Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift G hG one_pos
      (projectiveCoordinate_mem_one R i) hv, ← Category.assoc, ← Category.assoc,
    cancel_mono] at hmap
  have hcancel {B : CommRingCat.{u}} (p q : Spec Γ(W, ⊤) ⟶ Spec B)
      (h : W.toSpecΓ ≫ p = W.toSpecΓ ≫ q) : p = q := by
    have happ := congrArg Scheme.Hom.appTop h
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      cancel_mono] at happ
    exact ext_of_isAffine happ
  have hspec := hcancel _ _ hmap
  have hlift := congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  obtain ⟨c, hc⟩ :=
    (Away.lift_eq_iff_exists_unit F G (projectiveCoordinate_mem_one R i) hu hv).mp hlift
  refine ⟨c, fun z => ?_⟩
  simpa only [F, G, RingHom.comp_apply, pow_one] using hc 1 _ (projectiveCoordinate_mem_one R z)

end
end DKInequality
