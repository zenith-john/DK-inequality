module

public import DKInequality.ThreefoldAffineBlowupBaseChange
public import DKInequality.ThreefoldCanonicalBaseChange

/-! Differential frames on affine charts of the smooth pullback of a plane blowup. -/

@[expose] public section

open Polynomial KaehlerDifferential TauCeti TauCeti.Localization TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace DKInequality

universe u

noncomputable section

variable {k R A : Type u} [Field k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra R A] [Algebra k A] [IsScalarTower k R A] [Module.Flat R A]
  [Algebra (MvPolynomial (Fin 1) R) A] [IsScalarTower R (MvPolynomial (Fin 1) R) A]
  [Algebra.FormallyEtale (MvPolynomial (Fin 1) R) A]

set_option maxHeartbeats 600000 in
/-- The basis of the differential module on a polynomial plane chart lifts to
the actual base-changed blowup chart, preserving the transverse coordinate. -/
theorem exists_affineBlowupBaseChange_differentialFrame (I : Ideal R)
    {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    let C := I.affineBlowup b (Localization.Away b)
    letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
    let I' := I.map (algebraMap R A)
    let a' := algebraMap R A a
    let b' := algebraMap R A b
    let B := I'.affineBlowup b' (Localization.Away b')
    letI : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    ∀ (e : MvPolynomial (Fin 2) k ≃ₐ[k] C),
      e (MvPolynomial.X 0) = algebraMap R C b →
      e (MvPolynomial.X 1) = (⟨divBy a b, I.divBy_mem_affineBlowup ha⟩ : C) →
      ∃ basis : Module.Basis (Fin 1 ⊕ Fin 2) B Ω[B⁄k],
        basis (.inl 0) = D k B
          (algebraMap A B (algebraMap (MvPolynomial (Fin 1) R) A (MvPolynomial.X 0))) ∧
        basis (.inr 0) = D k B (algebraMap A B b') ∧
        basis (.inr 1) = D k B
          (⟨divBy a' b', I'.divBy_mem_affineBlowup (Ideal.mem_map_of_mem _ ha)⟩ : B) := by
  dsimp only
  let C := I.affineBlowup b (Localization.Away b)
  let _ : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let I' := I.map (algebraMap R A)
  let a' := algebraMap R A a
  let b' := algebraMap R A b
  let B := I'.affineBlowup b' (Localization.Away b')
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro e h0 h1
  let E := ((Algebra.TensorProduct.comm R C A).restrictScalars k).trans
    ((affineBlowupFlatBaseChangeEquiv (A := A) I hb).restrictScalars k)
  obtain ⟨basis, hL, hR⟩ := exists_planeProduct_baseChange_differentialFrame (R := R) (C := C) (A := A) e
  let x : Fin 1 ⊕ Fin 2 → C ⊗[R] A := Sum.elim
    (fun i ↦ 1 ⊗ₜ[R] algebraMap (MvPolynomial (Fin 1) R) A (MvPolynomial.X i))
    (fun i ↦ e (MvPolynomial.X i) ⊗ₜ[R] (1 : A))
  have hx (i : Fin 1 ⊕ Fin 2) : basis i = D k (C ⊗[R] A) (x i) := by
    rcases i with i | i
    · fin_cases i
      exact hL
    · exact hR i
  obtain ⟨basis', h'⟩ := exists_basis_D_of_algEquiv E basis x hx
  refine ⟨basis', ?_, ?_, ?_⟩
  · rw [h']
    apply congrArg (D k B)
    exact (affineBlowupFlatBaseChangeEquiv (A := A) I hb).commutes
      (algebraMap (MvPolynomial (Fin 1) R) A (MvPolynomial.X 0))
  · rw [h']
    apply congrArg (D k B)
    change affineBlowupFlatBaseChangeEquiv (A := A) I hb
      (1 ⊗ₜ[R] e (MvPolynomial.X 0)) = _
    have h := (Algebra.TensorProduct.includeRight : C →ₐ[R] A ⊗[R] C).commutes b
    change (1 : A) ⊗ₜ[R] algebraMap R C b = algebraMap A (A ⊗[R] C) b' at h
    rw [h0, h]
    exact (affineBlowupFlatBaseChangeEquiv (A := A) I hb).commutes b'
  · rw [h']
    apply congrArg (D k B)
    change affineBlowupFlatBaseChangeEquiv (A := A) I hb
      (1 ⊗ₜ[R] e (MvPolynomial.X 1)) = _
    rw [h1]
    exact affineBlowupFlatBaseChangeEquiv_divBy (A := A) I ha hb

section Plane

variable (k : Type u) [Field k]

/-- The two polynomial coordinates of the t-chart are its exceptional
coordinate and the slope, in that order. -/
theorem exists_planeBlowup_tChart_polynomialCoordinates :
    let R := k[X][X]
    let t : k[X] := X
    let I := elementaryCenter t
    let b := C t
    let A := I.affineBlowup b (Localization.Away b)
    letI : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    ∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] A,
      e (MvPolynomial.X 0) = algebraMap R A b ∧
      e (MvPolynomial.X 1) = ⟨divBy X b, I.divBy_mem_affineBlowup (mem_elementaryCenter_X t)⟩ := by
  let R := k[X][X]
  let t : k[X] := X
  let I := elementaryCenter t
  let b := C t
  let A := I.affineBlowup b (Localization.Away b)
  let _ : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k[X] A := IsScalarTower.to₁₂₄ k k[X] R A
  have ht : t ∈ nonZeroDivisors k[X] := mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero
  let δ := (elementaryGraphTChart t ht).restrictScalars k
  let e := (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans
    ((planePolynomialEquiv k).trans δ.symm)
  refine ⟨e, ?_, ?_⟩
  · apply δ.injective
    change δ (δ.symm (planePolynomialEquiv k ((MvPolynomial.renameEquiv k
      (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 0)))) = δ (algebraMap R A b)
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left, planePolynomialEquiv_X_one]
    change C t = elementaryGraphTChart t ht (algebraMap R A (algebraMap k[X] R t))
    rw [← IsScalarTower.algebraMap_apply k[X] R A, AlgEquiv.commutes]
    rfl
  · apply δ.injective
    change δ (δ.symm (planePolynomialEquiv k ((MvPolynomial.renameEquiv k
      (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 1)))) = _
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_right, planePolynomialEquiv_X_zero]
    symm
    have hr := elementaryGraphTChart_ratio t ht
    rw [reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne] at hr
    exact hr

/-- The two polynomial coordinates of the x-chart are its exceptional
coordinate and the slope, in that order. -/
theorem exists_planeBlowup_xChart_polynomialCoordinates :
    let R := k[X][X]
    let t : k[X] := X
    let I := elementaryCenter t
    let b : R := X
    let A := I.affineBlowup b (Localization.Away b)
    letI : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    ∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] A,
      e (MvPolynomial.X 0) = algebraMap R A b ∧
      e (MvPolynomial.X 1) = ⟨divBy (C t) b, I.divBy_mem_affineBlowup (mem_elementaryCenter_C t)⟩ := by
  let R := k[X][X]
  let t : k[X] := X
  let I := elementaryCenter t
  let b : R := X
  let A := I.affineBlowup b (Localization.Away b)
  let N := NodeAlgebra k[X] t
  let _ : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  let _ : Algebra k N := planeNodeAlgebra k
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k[X] A := IsScalarTower.to₁₂₄ k k[X] R A
  have : IsScalarTower k k[X] N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ht : t ∈ nonZeroDivisors k[X] := mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero
  let δ : A ≃ₐ[k] N := (elementaryGraphXChart t ht).restrictScalars k
  let e := (planeNodeEquiv k).symm.trans δ.symm
  refine ⟨e, ?_, ?_⟩
  · apply δ.injective
    change δ (δ.symm ((planeNodeEquiv k).symm (MvPolynomial.X 0))) = δ (algebraMap R A b)
    rw [AlgEquiv.apply_symm_apply, planeNodeEquiv_symm_X]
    exact (elementaryGraphXChart_base_X t ht).symm
  · apply δ.injective
    change δ (δ.symm ((planeNodeEquiv k).symm (MvPolynomial.X 1))) = _
    rw [AlgEquiv.apply_symm_apply, planeNodeEquiv_symm_X]
    symm
    have hr := elementaryGraphXChart_ratio t ht
    rw [reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne] at hr
    exact hr
/-- A common transverse coordinate and the differential frames on the base
of a plane blowup and on both genuine affine blowup charts. -/
def SmoothPlaneBlowupDifferentialFrames (A : Type u) [CommRing A]
    [Algebra k A] [Algebra k[X][X] A] : Prop :=
    let R := k[X][X]
    let t : k[X] := X
    let I := elementaryCenter t
    let a : R := X
    let b := C t
    let a' := algebraMap R A a
    let b' := algebraMap R A b
    let J := I.map (algebraMap R A)
    let Xa := J.affineBlowup a' (Localization.Away a')
    let Xb := J.affineBlowup b' (Localization.Away b')
    letI : Algebra k Xa := ((algebraMap A Xa).comp (algebraMap k A)).toAlgebra
    letI : Algebra k Xb := ((algebraMap A Xb).comp (algebraMap k A)).toAlgebra
    ∃ z : A,
      (∃ frame : Module.Basis (Fin 1 ⊕ Fin 2) A Ω[A⁄k],
        frame (.inl 0) = D k A z ∧ frame (.inr 0) = D k A a' ∧ frame (.inr 1) = D k A b') ∧
      (∃ frame : Module.Basis (Fin 1 ⊕ Fin 2) Xa Ω[Xa⁄k],
        frame (.inl 0) = D k Xa (algebraMap A Xa z) ∧
        frame (.inr 0) = D k Xa (algebraMap A Xa a') ∧
        frame (.inr 1) = D k Xa ⟨divBy b' a', J.divBy_mem_affineBlowup
          (Ideal.mem_map_of_mem _ (mem_elementaryCenter_C t))⟩) ∧
      (∃ frame : Module.Basis (Fin 1 ⊕ Fin 2) Xb Ω[Xb⁄k],
        frame (.inl 0) = D k Xb (algebraMap A Xb z) ∧
        frame (.inr 0) = D k Xb (algebraMap A Xb b') ∧
        frame (.inr 1) = D k Xb ⟨divBy a' b', J.divBy_mem_affineBlowup
          (Ideal.mem_map_of_mem _ (mem_elementaryCenter_X t))⟩)

set_option maxHeartbeats 1000000 in
/-- The same transverse coordinate works on the source and on both blowup
charts of a standard-smooth relative curve over the coordinate plane. -/
theorem exists_smoothPlaneBlowup_differentialFrames {A : Type u} [CommRing A]
    [Algebra k A] [Algebra k[X][X] A] [IsScalarTower k k[X][X] A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k[X][X] A] :
    SmoothPlaneBlowupDifferentialFrames k A := by
  dsimp only [SmoothPlaneBlowupDifferentialFrames]
  let R := k[X][X]
  let P := MvPolynomial (Fin 1) R
  let I := elementaryCenter (X : k[X])
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 R A
  let _ : Algebra P A := g.toRingHom.toAlgebra
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : IsScalarTower k P A := IsScalarTower.to₁₃₄ k R P A
  have : Algebra.Etale P A := (RingHom.etale_algebraMap (R := P) (S := A)).mp hg
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := k[X][X]) (S := A) 1
  have : Algebra.Smooth R A := inferInstanceAs (Algebra.Smooth k[X][X] A)
  let z := algebraMap P A (MvPolynomial.X 0)
  refine ⟨z, ?_, ?_, ?_⟩
  · obtain ⟨frame, hf, he⟩ := exists_planeProduct_differentialFrame (T := A) (planePolynomialEquiv k)
    refine ⟨frame, hf, ?_, ?_⟩
    · rw [he, planePolynomialEquiv_X_zero, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply R P A]
    · rw [he, planePolynomialEquiv_X_one, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply R P A]
  · obtain ⟨e, he₀, he₁⟩ := exists_planeBlowup_xChart_polynomialCoordinates k
    exact exists_affineBlowupBaseChange_differentialFrame (k := k) (A := A) I
      (mem_elementaryCenter_C (X : k[X])) (mem_elementaryCenter_X (X : k[X])) e he₀ he₁
  · obtain ⟨e, he₀, he₁⟩ := exists_planeBlowup_tChart_polynomialCoordinates k
    exact exists_affineBlowupBaseChange_differentialFrame (k := k) (A := A) I
      (mem_elementaryCenter_X (X : k[X])) (mem_elementaryCenter_C (X : k[X])) e he₀ he₁
end Plane
section Threefold

variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

theorem SmoothCurveCenter.exists_local_blowupDifferentialFrames
    {U₀ E₀ : Scheme.{u}} {s₀ : U₀ ⟶ Spec (.of k)} {ι₀ : E₀ ⟶ U₀}
    [IsClosedImmersion ι₀] (H : SmoothCurveCenter s₀ ι₀)
    (y : E₀) :
    ∃ (V : (U₀).affineOpens)
      (hy : ι₀ y ∈ V.val)
      (a b : Γ(U₀, V)),
      (ι₀.ker).ideal V = Ideal.span {a, b} ∧
        ∃ g : Γ(U₀, V),
          g ∉ (V.property.primeIdealOf ⟨ι₀ y, hy⟩).asIdeal ∧
          let R := Γ(U₀, V)
          let A := Localization.Away g
          letI := (affineStructureMap (s₀) V.val).hom.toAlgebra
          letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
          ((ι₀.ker).ideal V).map (algebraMap R A) =
            (elementaryCenter (X : k[X])).map (algebraMap k[X][X] A) ∧
          SmoothPlaneBlowupDifferentialFrames k A := by
  obtain ⟨V, hy, a, b, hab, g, hg, h1, _⟩ :=
    H.exists_local_differentialFrame y
  let R := Γ(U₀, V)
  let A := Localization.Away g
  let _ : Algebra k R := (affineStructureMap (s₀) V.val).hom.toAlgebra
  let φ : k[X][X] →ₐ[k] R := planePairMap a b
  let _ : Algebra k[X][X] R := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X][X] R := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : IsScalarTower k k[X][X] A := IsScalarTower.to₁₂₄ k k[X][X] R A
  refine ⟨V, hy, a, b, hab, g, hg, ?_, ?_⟩
  · have hm : (elementaryCenter (X : k[X])).map (algebraMap k[X][X] R) = Ideal.span {a, b} := by
      change (elementaryCenter (X : k[X])).map φ.toRingHom = _
      rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, planePairMap_X, planePairMap_C_X]
      rfl
    rw [IsScalarTower.algebraMap_eq k[X][X] R A, ← Ideal.map_map, hm, hab]
  · have : Algebra.IsStandardSmoothOfRelativeDimension 1 k[X][X] A := h1
    exact exists_smoothPlaneBlowup_differentialFrames k

/-- Around every actual center point one can refine to a principal affine
open where the localized center ideal is the plane origin ideal pulled back
by its own two equations. The same transverse coordinate completes those
equations and the transformed coordinates to differential frames. -/
theorem threefoldCenterIdeal_exists_local_blowupDifferentialFrames [SmoothOfRelativeDimension 2 p]
    (y : threefoldExceptional o) :
    ∃ (V : (threefoldIntermediate o).affineOpens)
      (hy : threefoldCenterι o σ₁ σ₂ hσ y ∈ V.val)
      (a b : Γ(threefoldIntermediate o, V)),
      (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V = Ideal.span {a, b} ∧
        ∃ g : Γ(threefoldIntermediate o, V),
          g ∉ (V.property.primeIdealOf ⟨threefoldCenterι o σ₁ σ₂ hσ y, hy⟩).asIdeal ∧
          let R := Γ(threefoldIntermediate o, V)
          let A := Localization.Away g
          letI := (affineStructureMap (threefoldIntermediateToField o) V.val).hom.toAlgebra
          letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
          ((threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V).map (algebraMap R A) =
            (elementaryCenter (X : k[X])).map (algebraMap k[X][X] A) ∧
          SmoothPlaneBlowupDifferentialFrames k A := by
  exact (threefoldCenter_smoothCurveCenter o σ₁ σ₂ hσ).exists_local_blowupDifferentialFrames y

end Threefold
end

end DKInequality
