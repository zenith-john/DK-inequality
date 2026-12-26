module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-! Comparing polynomial presentations of projective space to the symmetric-algebra model. -/

open CategoryTheory AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

section Basis

variable (R : Type max u v) [CommRing R]
variable {ι : Type v} {M : Type max u v} [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
local notation "ℬ" => MvPolynomial.homogeneousSubmodule ι R

private abbrev polynomialBasisEquiv := SymmetricAlgebra.equivMvPolynomial b

private def polynomialBasisGradedHom : 𝒜 →+*ᵍ ℬ where
  toRingHom := (polynomialBasisEquiv R b).toRingHom
  map_mem {i} x hx := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b i x).mpr hx

private def polynomialBasisGradedInv : ℬ →+*ᵍ 𝒜 where
  toRingHom := (polynomialBasisEquiv R b).symm.toRingHom
  map_mem {i} x hx := by
    have hx' : x.IsHomogeneous i := by rwa [← MvPolynomial.mem_homogeneousSubmodule]
    apply (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b i _).mp
    simpa [polynomialBasisEquiv] using hx'

/-- A basis identifies the projective spectrum of the symmetric algebra with polynomial
projective space. -/
def polynomialProjectiveBasisIso :
    Proj ℬ ≅ Proj 𝒜 :=
  Proj.mapIso (polynomialBasisGradedHom R b) (polynomialBasisGradedInv R b)
    (polynomialBasisEquiv R b).apply_symm_apply (polynomialBasisEquiv R b).symm_apply_apply

private theorem polynomialProjectiveBasisIso_hom_eq :
    ∃ hf, (polynomialProjectiveBasisIso R b).hom = Proj.map (polynomialBasisGradedHom R b) hf :=
  ⟨_, Proj.mapIso_hom (polynomialBasisGradedHom R b) (polynomialBasisGradedInv R b)
    (polynomialBasisEquiv R b).apply_symm_apply (polynomialBasisEquiv R b).symm_apply_apply⟩

/-- The projective space comparison is over the base ring. -/
theorem polynomialProjectiveBasisIso_over :
    (polynomialProjectiveBasisIso R b).hom ≫
        TauCeti.SymmetricAlgebra.projToSpec R M = Proj.toSpecCoeff ℬ := by
  obtain ⟨hf, hh⟩ := polynomialProjectiveBasisIso_hom_eq R b
  rw [hh, TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  exact (polynomialBasisEquiv R b).commutes r

end Basis

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin n → R)
local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin n) R

/-- Polynomial projective space is the projective spectrum of the symmetric algebra
of a free module of rank `n`. -/
def polynomialProjectiveSpaceIso : Proj ℬ ≅ Proj 𝒜 :=
  polynomialProjectiveBasisIso R (Pi.basisFun R (Fin n))

private theorem polynomialProjectiveSpaceIso_hom_eq :
    ∃ hf, (polynomialProjectiveSpaceIso R n).hom =
      Proj.map (polynomialBasisGradedHom R (Pi.basisFun R (Fin n))) hf :=
  polynomialProjectiveBasisIso_hom_eq R _

theorem polynomialProjectiveSpaceIso_over :
    (polynomialProjectiveSpaceIso R n).hom ≫
        TauCeti.SymmetricAlgebra.projToSpec R (Fin n → R) = Proj.toSpecCoeff ℬ :=
  polynomialProjectiveBasisIso_over R _

/-- Polynomial coordinates correspond to the images of the basis vectors in the
symmetric algebra. -/
theorem polynomialProjectiveSpaceIso_preimage_basicOpen (i : Fin n) :
    (polynomialProjectiveSpaceIso R n).hom ⁻¹ᵁ
        Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R (Fin n → R) (Pi.basisFun R (Fin n) i)) =
      Proj.basicOpen ℬ (MvPolynomial.X i) := by
  obtain ⟨hf, hh⟩ := polynomialProjectiveSpaceIso_hom_eq R n
  rw [hh, Proj.map_preimage_basicOpen]
  congr 1
  exact SymmetricAlgebra.equivMvPolynomial_ι_apply _ _

private theorem homogeneousLocalization_map_eq_id {B : Type*} [CommRing B] [Algebra R B]
    {σ : ℕ → Submodule R B} [GradedAlgebra σ]
    {P : Submonoid B} {f : σ →+*ᵍ σ} (hf : f = .id σ) (hP : P ≤ P.comap f) :
    HomogeneousLocalization.map f hP = RingHom.id _ := by
  subst f
  exact HomogeneousLocalization.map_id ..

open HomogeneousLocalization in
/-- The polynomial and symmetric-algebra presentations give the same degree-zero
localization at corresponding coordinates. -/
def symmetricProjectiveAwayEquiv (i : Fin n) :
    Away 𝒜 (SymmetricAlgebra.ι R (Fin n → R) (Pi.basisFun R (Fin n) i)) ≃+*
      Away ℬ (MvPolynomial.X i) := by
  let b := Pi.basisFun R (Fin n)
  let s := SymmetricAlgebra.ι R (Fin n → R) (b i)
  let f := polynomialBasisGradedHom R b
  let g := polynomialBasisGradedInv R b
  have hf : f s = MvPolynomial.X i := SymmetricAlgebra.equivMvPolynomial_ι_apply _ _
  have hg : g (MvPolynomial.X i) = s :=
    (congrArg g hf).symm.trans ((polynomialBasisEquiv R b).symm_apply_apply s)
  have hfg : g.comp f = .id 𝒜 := by
    apply GradedRingHom.ext
    intro x
    exact (polynomialBasisEquiv R b).symm_apply_apply x
  have hgf : f.comp g = .id ℬ := by
    apply GradedRingHom.ext
    intro x
    exact (polynomialBasisEquiv R b).apply_symm_apply x
  have hF : Submonoid.powers s ≤ (Submonoid.powers (MvPolynomial.X i)).comap f := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [hf]⟩
  have hG : Submonoid.powers (MvPolynomial.X i) ≤ (Submonoid.powers s).comap g := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by simp [hg]⟩
  exact RingEquiv.ofRingHom (HomogeneousLocalization.map f hF) (HomogeneousLocalization.map g hG)
    ((HomogeneousLocalization.map_comp hG hF).symm.trans (homogeneousLocalization_map_eq_id R hgf _))
    ((HomogeneousLocalization.map_comp hF hG).symm.trans (homogeneousLocalization_map_eq_id R hfg _))

open HomogeneousLocalization in
theorem symmetricProjectiveAwayEquiv_ratio (i j : Fin n) :
    symmetricProjectiveAwayEquiv R n i
        (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.basisFun R _ i))
          1 (SymmetricAlgebra.ι R (Fin n → R) (Pi.basisFun R _ j))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.basisFun R _ j))) =
      Away.mk ℬ (MvPolynomial.isHomogeneous_X R i)
        1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j) := by
  have h (z : Fin n) :
      polynomialBasisGradedHom R (Pi.basisFun R (Fin n))
        (SymmetricAlgebra.ι R (Fin n → R) (Pi.basisFun R (Fin n) z)) = MvPolynomial.X z :=
    SymmetricAlgebra.equivMvPolynomial_ι_apply _ _
  simp only [symmetricProjectiveAwayEquiv, RingEquiv.ofRingHom_apply, Away.mk,
    HomogeneousLocalization.map_mk, pow_one, h]

open HomogeneousLocalization in
theorem symmetricProjectiveAwayEquiv_algebraMap (i : Fin n) (r : R) :
    symmetricProjectiveAwayEquiv R n i (algebraMap R _ r) = algebraMap R _ r := by
  have h : polynomialBasisGradedHom R (Pi.basisFun R (Fin n)) (algebraMap R _ r) =
      algebraMap R _ r := (polynomialBasisEquiv R (Pi.basisFun R (Fin n))).commutes r
  simp only [symmetricProjectiveAwayEquiv, RingEquiv.ofRingHom_apply,
    HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
  change HomogeneousLocalization.map _ _ (mk ⟨0, algebraMap R (𝒜 0) r, 1, one_mem _⟩) =
    mk ⟨0, algebraMap R (ℬ 0) r, 1, one_mem _⟩
  rw [HomogeneousLocalization.map_mk]
  have h₁ : polynomialBasisGradedHom R (Pi.basisFun R (Fin n))
      (↑(1 : 𝒜 0) : SymmetricAlgebra R (Fin n → R)) = 1 :=
    map_one (polynomialBasisGradedHom R _)
  simp only [show (↑(algebraMap R (𝒜 0) r) : SymmetricAlgebra R (Fin n → R)) =
    algebraMap R _ r from rfl, h, h₁]
  rfl

private theorem polynomialBasicOpen_cover :
    ⨆ i : Fin n, Proj.basicOpen ℬ (MvPolynomial.X i) = ⊤ := by
  simp_rw [← polynomialProjectiveSpaceIso_preimage_basicOpen R n]
  rw [← Scheme.Hom.preimage_iSup,
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin n → R) (Pi.basisFun R (Fin n))
      (Pi.basisFun R (Fin n)).span_eq, Scheme.Hom.preimage_top]

/-- The projective comparison pulls the symmetric-algebra twisting sheaves back to
the corresponding polynomial twisting sheaves. -/
def polynomialProjectiveSpaceIso_pullbackTwistingSheaf (j : ℤ) :
    (Scheme.Modules.pullback (polynomialProjectiveSpaceIso R n).hom).obj (Proj.twistingSheaf 𝒜 j) ≅
      Proj.twistingSheaf ℬ j := by
  let hf := Classical.choose (polynomialProjectiveSpaceIso_hom_eq R n)
  have hh := Classical.choose_spec (polynomialProjectiveSpaceIso_hom_eq R n)
  rw [hh]
  exact Proj.pullbackTwistingSheafIso (polynomialBasisGradedHom R (Pi.basisFun R (Fin n))) hf
    (SymmetricAlgebra.ι R (Fin n → R)) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R _ id (by simp)) j

/-- The polynomial model of the projective line is TauCeti's projective line. -/
abbrev polynomialProjectiveLineIso :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R) ≅
      TauCeti.AlgebraicGeometry.projectiveLine R :=
  polynomialProjectiveSpaceIso R 2

/-- The projective-line comparison takes the standard chart of the symmetric
coordinate to the standard chart of the corresponding polynomial variable. -/
theorem polynomialProjectiveLineIso_preimage_basicOpen (i : Fin 2) :
    (polynomialProjectiveLineIso R).hom ⁻¹ᵁ
        Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
          (TauCeti.AlgebraicGeometry.projectiveLine.coord R i) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) R) (MvPolynomial.X i) := by
  have h : SymmetricAlgebra.ι R (Fin 2 → R) (Pi.basisFun R (Fin 2) i) =
      TauCeti.AlgebraicGeometry.projectiveLine.coord R i := by
    rw [TauCeti.AlgebraicGeometry.projectiveLine.ι_eq_smul_coord_add_smul_coord R i]
    fin_cases i <;> simp
  simpa only [h] using polynomialProjectiveSpaceIso_preimage_basicOpen R 2 i

section Coefficients

variable {R} {S : Type u} [CommRing S]

private def polynomialCoefficientGradedMap (e : R ≃+* S) :
    ℬ →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin n) S where
  toRingHom := (MvPolynomial.mapEquiv (Fin n) e).toRingHom
  map_mem {i} p hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    exact hp.map e.toRingHom

/-- An isomorphism of coefficient rings induces an isomorphism of polynomial
projective spaces, contravariantly. -/
def polynomialProjectiveSpaceCoefficientIso (e : R ≃+* S) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin n) S) ≅ Proj ℬ :=
  Proj.mapIso (polynomialCoefficientGradedMap n e) (polynomialCoefficientGradedMap n e.symm)
    (MvPolynomial.mapEquiv (Fin n) e).apply_symm_apply
    (MvPolynomial.mapEquiv (Fin n) e).symm_apply_apply

private theorem polynomialProjectiveSpaceCoefficientIso_hom_eq (e : R ≃+* S) :
    ∃ hf, (polynomialProjectiveSpaceCoefficientIso n e).hom =
      Proj.map (polynomialCoefficientGradedMap n e) hf :=
  ⟨_, Proj.mapIso_hom (polynomialCoefficientGradedMap n e)
    (polynomialCoefficientGradedMap n e.symm) (MvPolynomial.mapEquiv (Fin n) e).apply_symm_apply
    (MvPolynomial.mapEquiv (Fin n) e).symm_apply_apply⟩

/-- The projective comparison induced by a coefficient-ring isomorphism lies over its map
on affine base schemes. -/
theorem polynomialProjectiveSpaceCoefficientIso_over (e : R ≃+* S) :
    (polynomialProjectiveSpaceCoefficientIso n e).hom ≫ Proj.toSpecCoeff ℬ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin n) S) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) := by
  obtain ⟨hf, hh⟩ := polynomialProjectiveSpaceCoefficientIso_hom_eq n e
  rw [hh, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, Proj.toSpecCoeff_def]
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  simp [polynomialCoefficientGradedMap, GradedRingHom.gradedZeroRingHom]

/-- Changing coefficient rings by an isomorphism preserves all standard charts. -/
theorem polynomialProjectiveSpaceCoefficientIso_preimage_basicOpen (e : R ≃+* S) (i : Fin n) :
    (polynomialProjectiveSpaceCoefficientIso n e).hom ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X i) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) S) (MvPolynomial.X i) := by
  obtain ⟨hf, hh⟩ := polynomialProjectiveSpaceCoefficientIso_hom_eq n e
  rw [hh, Proj.map_preimage_basicOpen]
  congr 1
  exact MvPolynomial.map_X e.toRingHom i

/-- The comparison along an isomorphism of coefficient rings pulls back each
twisting sheaf to its counterpart over the new ring. -/
def polynomialProjectiveSpaceCoefficientIso_pullbackTwistingSheaf (e : R ≃+* S) (j : ℤ) :
    (Scheme.Modules.pullback (polynomialProjectiveSpaceCoefficientIso n e).hom).obj
      (Proj.twistingSheaf ℬ j) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin n) S) j := by
  let hf := Classical.choose (polynomialProjectiveSpaceCoefficientIso_hom_eq n e)
  have hh := Classical.choose_spec (polynomialProjectiveSpaceCoefficientIso_hom_eq n e)
  rw [hh]
  refine Proj.pullbackTwistingSheafIso (polynomialCoefficientGradedMap n e) hf
    (fun i : Fin n => MvPolynomial.X i) (fun i => ?_) (polynomialBasicOpen_cover R n) j
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X (R := R) i

end Coefficients

section CoordinateSections

local notation "𝒢₂" => MvPolynomial.homogeneousSubmodule (Fin 2) R

theorem polynomialVariable_mem_degreeOne (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∈ (𝒢₂ 1) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X (R := R) i

/-- The degree-`m` power of either coordinate, as a global section of `𝒪(m)`
on the polynomial projective line. -/
def polynomialProjectiveLineCoordinateSection (m : ℕ) (i : Fin 2) :
    Γ(Proj.twistingSheaf 𝒢₂ (m : ℤ), ⊤) := by
  have hm : MvPolynomial.X i ^ m ∈ (𝒢₂ m) := by
    simpa using SetLike.pow_mem_graded m (polynomialVariable_mem_degreeOne R i)
  exact Proj.toTwistingSheaf 𝒢₂ rfl ⊤ ⟨MvPolynomial.X i ^ m, hm⟩

/-- The coordinate-power section is the standard trivializing section on its own
coordinate chart. -/
theorem polynomialProjectiveLineCoordinateSection_restrict (m : ℕ) (i : Fin 2) :
    (Proj.twistingSheaf 𝒢₂ (m : ℤ)).presheaf.map
        (homOfLE (le_top (a := Proj.basicOpen 𝒢₂ (MvPolynomial.X i)))).op
        (polynomialProjectiveLineCoordinateSection R m i) =
      Proj.twistingSheaf.chartGenerator (m : ℤ) (MvPolynomial.X i)
        (polynomialVariable_mem_degreeOne R i) (Proj.basicOpen 𝒢₂ (MvPolynomial.X i)) le_rfl := by
  unfold polynomialProjectiveLineCoordinateSection
  rw [Proj.res_toTwistingSheaf]
  apply Proj.twistingSheaf.ext
  intro x
  rw [Proj.toTwistingSheaf_apply_apply, Proj.twistingSheaf.chartGenerator_apply]
  simp
  rfl

/-- The two coordinate-power sections cover the projective line by opens on which
the corresponding section generates the twisting sheaf's module of sections. -/
theorem polynomialProjectiveLineCoordinateSection_generates (m : ℕ) (x : Proj 𝒢₂) :
    ∃ i : Fin 2, x ∈ Proj.basicOpen 𝒢₂ (MvPolynomial.X i) ∧
      ∀ v : Γ(Proj.twistingSheaf 𝒢₂ (m : ℤ), Proj.basicOpen 𝒢₂ (MvPolynomial.X i)),
        ∃ c : Γ(Proj 𝒢₂, Proj.basicOpen 𝒢₂ (MvPolynomial.X i)),
          v = c • (Proj.twistingSheaf 𝒢₂ (m : ℤ)).presheaf.map
            (homOfLE (le_top (a := Proj.basicOpen 𝒢₂ (MvPolynomial.X i)))).op
            (polynomialProjectiveLineCoordinateSection R m i) := by
  have hx : x ∈ ⨆ i : Fin 2, Proj.basicOpen 𝒢₂ (MvPolynomial.X i) := by
    rw [polynomialBasicOpen_cover R 2]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨i, hi, fun v => ?_⟩
  obtain ⟨c, hc⟩ := (Proj.twistingSheaf.chartSectionsLinearEquiv (m : ℤ)
    (MvPolynomial.X i) (polynomialVariable_mem_degreeOne R i)
    (Proj.basicOpen 𝒢₂ (MvPolynomial.X i)) le_rfl).surjective v
  use c
  rw [polynomialProjectiveLineCoordinateSection_restrict, ← hc]
  exact Proj.twistingSheaf.chartSectionsLinearEquiv_apply _ _ _ _ _ _

end CoordinateSections

end DKInequality
