module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap

/-! Affine coordinates for a diagonal change of homogeneous coordinates on a projective line. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Polynomial HomogeneousLocalization

public section
noncomputable section

namespace DKInequality

universe u

local notation "G[" R "]" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem projectiveLine_coord_irrelevant (j : Fin 2) :
    projectiveLine.coord R j ∈ (HomogeneousIdeal.irrelevant G[R]).toIdeal :=
  HomogeneousIdeal.mem_irrelevant_of_mem G[R] one_pos (projectiveLine.coord_mem R j)

private theorem projectiveLine_coord_map_top_of_isUnit {A : Type u} [CommRing A]
    (f : _root_.SymmetricAlgebra R (Fin 2 → R) →+* A)
    (j : Fin 2) (h : IsUnit (f (projectiveLine.coord R j))) :
    (HomogeneousIdeal.irrelevant G[R]).toIdeal.map f = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (projectiveLine_coord_irrelevant j)) h

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveLine_polynomialChartι_eq_fromOfGlobalSections (j : Fin 2) :
    let d := (projectiveLine.dehomogenize R j).toRingHom
    ∃ h, projectiveLine.polynomialChartι R j =
      Proj.fromOfGlobalSections G[R] ((Scheme.ΓSpecIso (.of R[X])).inv.hom.comp d) h := by
  intro d
  have h₁ : d (projectiveLine.coord R j) = 1 := projectiveLine.dehomogenize_coord_self R j
  have hu : IsUnit (d (projectiveLine.coord R j)) := h₁ ▸ isUnit_one
  have he : Away.lift G[R] d hu = (projectiveLine.awayEquivPolynomial R j).toRingHom := by
    ext1 z
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective G[R] (projectiveLine.coord_mem R j) z
    have hunit : hu.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, h₁, Units.val_one])
    change Away.lift G[R] d hu _ = projectiveLine.awayEquivPolynomial R j _
    rw [Away.lift_mk, projectiveLine.awayEquivPolynomial_mk, hunit]
    simp only [one_pow, inv_one, Units.val_one, mul_one]
    rfl
  let h := projectiveLine_coord_map_top_of_isUnit d j hu
  have hΓ := hu.map (Scheme.ΓSpecIso (.of R[X])).inv.hom
  refine ⟨projectiveLine_coord_map_top_of_isUnit _ j hΓ, ?_⟩
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift d
    h one_pos (projectiveLine.coord_mem R j) hu, he,
    projectiveLine.polynomialChartι_def, RingEquiv.toCommRingCatIso_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- If the graded map multiplies each linear coordinate by its specified unit,
the corresponding polynomial chart is scaled by the quotient of the two units. -/
theorem projectiveLine_polynomialChartι_comp_scaled (φ : R →+* S) (f : G[R] →+*ᵍ G[S])
    (hf : HomogeneousIdeal.irrelevant G[S] ≤ (HomogeneousIdeal.irrelevant G[R]).map f)
    (c : Fin 2 → Sˣ)
    (hc : ∀ i, f (projectiveLine.coord R i) =
      algebraMap S _ (c i : S) * projectiveLine.coord S i)
    (hφ : ∀ a, f (algebraMap R _ a) = algebraMap S _ (φ a)) (j : Fin 2) :
    projectiveLine.polynomialChartι S j ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : S →+* S[X]).comp φ)
        (C ((c j.rev : S) * ↑(c j)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R j := by
  let d := (projectiveLine.dehomogenize S j).toRingHom
  let g := d.comp f.toRingHom
  have hg (i : Fin 2) : g (projectiveLine.coord R i) =
      C (c i : S) * (projectiveLine.dehomogenize S j) (projectiveLine.coord S i) := by
    change (projectiveLine.dehomogenize S j) (f (projectiveLine.coord R i)) = _
    rw [hc, map_mul, AlgHom.commutes, Polynomial.algebraMap_eq]
  have hgj : g (projectiveLine.coord R j) = C (c j : S) := by
    rw [hg, projectiveLine.dehomogenize_coord_self, mul_one]
  have hu : IsUnit (g (projectiveLine.coord R j)) := hgj.symm ▸ ((c j).isUnit.map C)
  let e := projectiveLine.awayEquivPolynomial R j
  let ℓ := Away.lift G[R] g hu
  let ρ := eval₂RingHom ((C : S →+* S[X]).comp φ) (C ((c j.rev : S) * ↑(c j)⁻¹) * X)
  have hl : ℓ = ρ.comp e.toRingHom := by
    have hs : Function.Surjective e.symm.toRingHom := e.symm.surjective
    apply (RingHom.cancel_right hs).mp
    have h₀ : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x ↦ e.apply_symm_apply x
    rw [RingHom.comp_assoc, h₀, RingHom.comp_id]
    apply Polynomial.ringHom_ext
    · intro a
      change ℓ (e.symm (algebraMap R (Polynomial R) a)) = ρ (C a)
      rw [e.symm.commutes]
      have hR : ℓ (algebraMap R _ a) = g (algebraMap R _ a) := by
        change Away.lift G[R] g hu (algebraMap R _ a) = _
        rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
          ← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap,
          SetLike.GradeZero.coe_algebraMap]
      rw [hR]
      change (projectiveLine.dehomogenize S j) (f (algebraMap R _ a)) = ρ (C a)
      rw [hφ, AlgHom.commutes, Polynomial.algebraMap_eq]
      simp [ρ]
    · have hcu : hu.unit = Units.map (C : S →+* S[X]) (c j) := by
        apply Units.ext
        exact (IsUnit.unit_spec hu).trans hgj
      change ℓ (e.symm X) = ρ X
      rw [projectiveLine.awayEquivPolynomial_symm_X]
      dsimp only [ℓ]
      rw [Away.lift_mk, pow_one, hcu, ← map_inv, Units.coe_map, hg,
        projectiveLine.dehomogenize_coord_rev]
      change C (c j.rev : S) * X * C (↑(c j)⁻¹ : S) =
        (eval₂RingHom ((C : S →+* S[X]).comp φ) (C ((c j.rev : S) * ↑(c j)⁻¹) * X)) X
      rw [coe_eval₂RingHom, eval₂_X, map_mul]
      ac_rfl
  obtain ⟨h, hchart⟩ := projectiveLine_polynomialChartι_eq_fromOfGlobalSections (R := S) j
  rw [hchart, Proj.fromOfGlobalSections_map]
  change Proj.fromOfGlobalSections G[R] ((Scheme.ΓSpecIso (.of S[X])).inv.hom.comp g) _ = _
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift g
    (projectiveLine_coord_map_top_of_isUnit g j hu) one_pos (projectiveLine.coord_mem R j) hu]
  change Spec.map (CommRingCat.ofHom ℓ) ≫ projectiveLine.awayι R j = _
  rw [hl, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, projectiveLine.polynomialChartι_def,
    RingEquiv.toCommRingCatIso_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A diagonal linear isomorphism induces the coordinate ratios on the two
standard polynomial charts. -/
theorem projectiveLine_polynomialChartι_comp_linearIso
    (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) (c : Fin 2 → Rˣ)
    (hc : ∀ i, e (Pi.single i 1) = (c i : R) • Pi.single i 1) (j : Fin 2) :
    projectiveLine.polynomialChartι R j ≫ (Proj.symmetricAlgebraMapIso R e).hom =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (C : R →+* R[X])
        (C ((c j.rev : R) * ↑(c j)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R j := by
  rw [Proj.symmetricAlgebraMapIso_hom]
  apply projectiveLine_polynomialChartι_comp_scaled (RingHom.id R)
  · intro i
    have hcoord : _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1) =
        projectiveLine.coord R i := by
      fin_cases i <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R 0]
    rw [_root_.SymmetricAlgebra.gradedMap_apply, ← hcoord,
      _root_.SymmetricAlgebra.map_apply_ι]
    change _root_.SymmetricAlgebra.ι R (Fin 2 → R) (e (Pi.single i 1)) = _
    rw [hc, map_smul, Algebra.smul_def]
  · intro r
    rw [_root_.SymmetricAlgebra.gradedMap_apply]
    exact (_root_.SymmetricAlgebra.map R e.toLinearMap).commutes r

/-- Exchange the two basis vectors of the free module underlying the projective line. -/
@[expose] def reversePair (R : Type u) [CommRing R] : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun v i := v i.rev
  invFun v i := v i.rev
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exchange the homogeneous coordinates over the same base ring. -/
@[expose] def projectiveLineReverse (R : Type u) [CommRing R] :
    projectiveLine R ≅ projectiveLine R :=
  Proj.symmetricAlgebraMapIso R (reversePair R)

@[reassoc] theorem projectiveLineReverse_over (R : Type u) [CommRing R] :
    (projectiveLineReverse R).hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) := by
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact Proj.symmetricAlgebraMapIso_hom_projToSpec R (reversePair R)

set_option backward.isDefEq.respectTransparency false in
/-- Exchanging homogeneous coordinates exchanges the chart indices while
preserving the polynomial variable in their respective affine charts. -/
@[reassoc] theorem projectiveLine_polynomialChartι_reverse (R : Type u) [CommRing R] (j : Fin 2) :
    projectiveLine.polynomialChartι R j ≫ (projectiveLineReverse R).hom =
      projectiveLine.polynomialChartι R j.rev := by
  have h : (projectiveLine.dehomogenize R j).comp
      (_root_.SymmetricAlgebra.map R (reversePair R).toLinearMap) =
      projectiveLine.dehomogenize R j.rev := by
    apply _root_.SymmetricAlgebra.algHom_ext
    apply (Pi.basisFun R (Fin 2)).ext
    intro i
    rw [Pi.basisFun_apply]
    have hi : (reversePair R).toLinearMap (Pi.single i 1) = Pi.single i.rev 1 := by
      ext k
      change (Pi.single i 1 : Fin 2 → R) k.rev = _
      fin_cases i <;> fin_cases k <;> simp
    change projectiveLine.dehomogenize R j (_root_.SymmetricAlgebra.map R
      (reversePair R).toLinearMap (_root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1))) =
      projectiveLine.dehomogenize R j.rev (_root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1))
    rw [_root_.SymmetricAlgebra.map_apply_ι, hi]
    have he (k l : Fin 2) : projectiveLine.dehomogenize R k (projectiveLine.coord R l) =
        if l = k then 1 else X := by
      by_cases hl : l = k
      · simp [hl]
      · have hl' : l = k.rev := by fin_cases l <;> fin_cases k <;> simp_all
        rw [ite_eq_right hl, hl', projectiveLine.dehomogenize_coord_rev]
    have hc (k : Fin 2) : _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single k 1) =
        projectiveLine.coord R k := by
      fin_cases k <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R 0]
    rw [hc, hc, he, he]
    simp only [Fin.rev_eq_iff]
  obtain ⟨_, hj⟩ := projectiveLine_polynomialChartι_eq_fromOfGlobalSections (R := R) j
  obtain ⟨_, hr⟩ := projectiveLine_polynomialChartι_eq_fromOfGlobalSections (R := R) j.rev
  unfold projectiveLineReverse
  rw [hj, hr, Proj.symmetricAlgebraMapIso_hom, Proj.fromOfGlobalSections_map]
  congr 1
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom, _root_.SymmetricAlgebra.gradedMap_apply]
  exact congrArg (Scheme.ΓSpecIso (.of R[X])).inv.hom (DFunLike.congr_fun h x)

end DKInequality
