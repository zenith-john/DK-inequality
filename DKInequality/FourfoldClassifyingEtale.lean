module

public import DKInequality.FourfoldVertexBlowup
public import TauCeti.RingTheory.Kaehler.FormallyEtale
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.Kaehler.Hypersurface

/-! Étaleness of the matrix classifying map on its Jacobian open. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential MvPolynomial
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

abbrev MatrixEntry := Fin 2 × Fin 3

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- The determinant of the six entry differentials in a basis of the
relative Kähler differentials. -/
def matrixEntryJacobian (b : Module.Basis MatrixEntry R Ω[R⁄k]) (r : Fin 2 → Fin 3 → R) : R :=
  b.det fun p ↦ D k R (r p.1 p.2)

/-- When the entries cut out a reduced rational point in the chart, their
Jacobian determinant is nonzero at that point. -/
theorem matrixEntryJacobian_notMem_of_rational_zero
    (b : Module.Basis MatrixEntry R Ω[R⁄k]) (r : Fin 2 → Fin 3 → R)
    (hmax : (Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2)).IsMaximal)
    (hrat : Function.Surjective (algebraMap k
      (R ⧸ Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2)))) :
    matrixEntryJacobian b r ∉ Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2) := by
  let s := Set.range fun p : MatrixEntry ↦ r p.1 p.2
  let K := R ⧸ Ideal.span s
  let : Field K := Ideal.Quotient.field (Ideal.span s)
  have : Subsingleton Ω[K⁄k] := KaehlerDifferential.subsingleton_of_surjective k K hrat
  let v (p : MatrixEntry) : K ⊗[R] Ω[R⁄k] := (1 : K) ⊗ₜ[R] D k R (r p.1 p.2)
  have hv : Submodule.span K (Set.range v) = ⊤ := by
    have h := TauCeti.ker_mapBaseChange_quotient_span (K := k) s
    have hzero : (mapBaseChange k R K) = 0 := Subsingleton.elim _ _
    rw [hzero, LinearMap.ker_zero] at h
    rw [show Set.range v = (fun g ↦ (1 : K) ⊗ₜ[R] D k R g) '' s by
      exact Set.range_comp' (fun g ↦ (1 : K) ⊗ₜ[R] D k R g) (fun p : MatrixEntry ↦ r p.1 p.2)]
    exact h.symm
  let c := b.baseChange K
  let d := basisOfTopLeSpanOfCardEqFinrank v hv.ge (Module.finrank_eq_card_basis c).symm
  have hdet : algebraMap R K (matrixEntryJacobian b r) = c.det d := by
    simp only [d, coe_basisOfTopLeSpanOfCardEqFinrank, matrixEntryJacobian, Module.Basis.det_apply,
      RingHom.map_det]
    congr 1
    ext i j
    simp [v, c, Module.Basis.toMatrix_apply, Algebra.smul_def]
  have hn := (c.isUnit_det d).ne_zero
  rw [← hdet] at hn
  exact fun h ↦ hn (Ideal.Quotient.eq_zero_iff_mem.mpr h)

/-- The classifying map becomes étale on the affine principal open where the
six entry differentials are independent. -/
theorem etale_matrixCoefficientMap_localization [Algebra.Smooth k R]
    (b : Module.Basis MatrixEntry R Ω[R⁄k]) (r : Fin 2 → Fin 3 → R) :
    Etale (Spec.map (CommRingCat.ofHom
      ((algebraMap R (Localization.Away (matrixEntryJacobian b r))).comp
        (matrixCoefficientMap (algebraMap k R) r)))) := by
  let d := matrixEntryJacobian b r
  let R' := Localization.Away d
  let t (p : MatrixEntry) : R' := algebraMap R R' (r p.1 p.2)
  have h : (MvPolynomial.aeval (R := k) t).toRingHom.Etale :=
    b.etale_aeval_localization_away_det (fun p ↦ r p.1 p.2) d rfl
  have hmap : (algebraMap R R').comp (matrixCoefficientMap (algebraMap k R) r) =
      (MvPolynomial.aeval (R := k) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp [IsScalarTower.algebraMap_apply k R R']
    · rintro ⟨i, j⟩
      change algebraMap R R' (matrixCoefficientMap (algebraMap k R) r (universalMatrix k i j)) =
        aeval t (X (i, j))
      rw [matrixCoefficientMap_entry, aeval_X]
  change Etale (Spec.map (CommRingCat.ofHom
    ((algebraMap R R').comp (matrixCoefficientMap (algebraMap k R) r))))
  rw [hmap, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact h

section Affine

variable (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) (V : A.affineOpens)

/-- Use the base ring structure coming from the scheme's structure morphism. -/
abbrev affineMatrixAlgebra : Algebra k Γ(A, V) := (incidenceBaseAlgebraMap k a V).toAlgebra

/-- The determinant in the cotangent frame on an actual affine base chart. -/
abbrev affineMatrixJacobian
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) : Γ(A, V) :=
  letI := affineMatrixAlgebra k a V
  matrixEntryJacobian b r

abbrev affineMatrixJacobianOpen
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) : A.affineOpens :=
  ⟨A.basicOpen (affineMatrixJacobian k a V b r), V.property.basicOpen _⟩

theorem affineMatrixJacobianOpen_le
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) : (affineMatrixJacobianOpen k a V b r).val ≤ V.val :=
  A.basicOpen_le _

def affineMatrixRestrict (W : A.affineOpens) (hWV : W.val ≤ V.val) : Γ(A, V) →+* Γ(A, W) :=
  (A.presheaf.map (homOfLE hWV).op).hom

set_option backward.isDefEq.respectTransparency false in
theorem affineMatrixRestrict_base (W : A.affineOpens) (hWV : W.val ≤ V.val) :
    (affineMatrixRestrict V W hWV).comp (incidenceBaseAlgebraMap k a V) =
      incidenceBaseAlgebraMap k a W := by
  have h : Spec.map (CommRingCat.ofHom (affineMatrixRestrict V W hWV)) ≫ V.property.fromSpec =
      W.property.fromSpec := by
    have h' := IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 A) V.property W.property hWV
    rw [Category.comp_id] at h'
    have hh : Scheme.Hom.appLE (𝟙 A) V.val W.val hWV =
        A.presheaf.map (homOfLE hWV).op := by
      rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    rw [hh] at h'
    exact h'
  have hh : Spec.map (CommRingCat.ofHom
      ((affineMatrixRestrict V W hWV).comp (incidenceBaseAlgebraMap k a V))) =
      Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap k a W)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, incidenceBaseAlgebraMap_spec,
      ← Category.assoc, h, incidenceBaseAlgebraMap_spec]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)

set_option backward.isDefEq.respectTransparency false in
/-- On the affine Jacobian open in the actual base, the classifying morphism
for the restricted six matrix coefficients is étale. -/
theorem etale_affineMatrixJacobianOpen [Smooth a]
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) :
    let W := affineMatrixJacobianOpen k a V b r
    let res := affineMatrixRestrict V W (affineMatrixJacobianOpen_le k a V b r)
    Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a W) fun i j ↦ res (r i j)))) := by
  intro W res
  let R := Γ(A, V)
  let : Algebra k R := affineMatrixAlgebra k a V
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    change Smooth (Spec.map (CommRingCat.ofHom (incidenceBaseAlgebraMap k a V)))
    rw [incidenceBaseAlgebraMap_spec]
    infer_instance
  let : Algebra.Smooth k R := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  let d := affineMatrixJacobian k a V b r
  let R' := Localization.Away d
  let S := Γ(A, W)
  let : Algebra R S := res.toAlgebra
  have hloc : IsLocalization.Away d S := by
    change IsLocalization.Away d Γ(A, A.basicOpen d)
    exact V.property.isLocalization_basicOpen d
  let e := IsLocalization.algEquiv (Submonoid.powers d) R' S
  let m := (algebraMap R R').comp (matrixCoefficientMap (algebraMap k R) r)
  have hm : m.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (etale_matrixCoefficientMap_localization b r)
  have he : e.toRingEquiv.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hcomp : e.toRingEquiv.toRingHom.comp m =
      matrixCoefficientMap (incidenceBaseAlgebraMap k a W) (fun i j ↦ res (r i j)) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change e (algebraMap R R' (matrixCoefficientMap (algebraMap k R) r (C s))) = _
      rw [matrixCoefficientMap_C, e.commutes, matrixCoefficientMap_C]
      exact RingHom.congr_fun
        (affineMatrixRestrict_base k a V W (affineMatrixJacobianOpen_le k a V b r)) s
    · rintro ⟨i, j⟩
      change e (algebraMap R R' (matrixCoefficientMap (algebraMap k R) r (universalMatrix k i j))) =
        matrixCoefficientMap (incidenceBaseAlgebraMap k a W) (fun i j ↦ res (r i j))
          (universalMatrix k i j)
      rw [matrixCoefficientMap_entry, matrixCoefficientMap_entry, e.commutes]
      rfl
  rw [← hcomp, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.Etale.stableUnderComposition _ _ hm he

/-- At a point of the affine chart, the Jacobian open is the locus where the
matrix of entry differentials reduced to the residue field is nonsingular. -/
theorem mem_affineMatrixJacobianOpen_iff
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) (x : A) (hx : x ∈ V.val) :
    letI := affineMatrixAlgebra k a V
    let φ := (IsLocalRing.residue (A.presheaf.stalk x)).comp (A.presheaf.germ V.val x hx).hom
    x ∈ (affineMatrixJacobianOpen k a V b r).val ↔
      Matrix.det (φ.mapMatrix (b.toMatrix fun p ↦ D k Γ(A, V) (r p.1 p.2))) ≠ 0 := by
  intro φ
  let := affineMatrixAlgebra k a V
  change x ∈ A.basicOpen (affineMatrixJacobian k a V b r) ↔ _
  rw [A.mem_basicOpen _ _ hx, ← IsLocalRing.residue_ne_zero_iff_isUnit]
  change φ (b.det fun p ↦ D k Γ(A, V) (r p.1 p.2)) ≠ 0 ↔ _
  rw [Module.Basis.det_apply, RingHom.map_det]

/-- A reduced rational zero of the six entries in an affine chart lies in the
Jacobian open when the six entries generate its ideal on that chart. -/
theorem mem_affineMatrixJacobianOpen_of_rational_zero
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) (x : PrimeSpectrum Γ(A, V))
    (hx : x.asIdeal = Ideal.span (Set.range fun p : MatrixEntry ↦ r p.1 p.2))
    (hmax : x.asIdeal.IsMaximal)
    (hrat : letI := affineMatrixAlgebra k a V
      Function.Surjective (algebraMap k (Γ(A, V) ⧸ x.asIdeal))) :
    V.property.fromSpec x ∈ (affineMatrixJacobianOpen k a V b r).val := by
  let := affineMatrixAlgebra k a V
  change x ∈ V.property.fromSpec ⁻¹ᵁ A.basicOpen (affineMatrixJacobian k a V b r)
  rw [V.property.fromSpec_preimage_basicOpen]
  change matrixEntryJacobian b r ∉ x.asIdeal
  rw [hx] at hmax hrat ⊢
  exact matrixEntryJacobian_notMem_of_rational_zero b r hmax hrat

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the Jacobian open gives a frame with étale classifying map. -/
theorem exists_etale_frame_on_JacobianOpen [Smooth a]
    {L : InvertibleSheaf A} (f : SectionMatrix L) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k]) :
    let W := affineMatrixJacobianOpen k a V b r
    ∃ (v' : Γ(L.obj, W)) (r' : Fin 2 → Fin 3 → Γ(A, W)),
      L.obj.nonvanishingLocus v' = W.val ∧
      (∀ i j, (f i j).app W (1 : Γ(A, W)) = r' i j • v') ∧
      Etale (Spec.map (CommRingCat.ofHom
        (matrixCoefficientMap (incidenceBaseAlgebraMap k a W) r'))) := by
  let W := affineMatrixJacobianOpen k a V b r
  let hWV := affineMatrixJacobianOpen_le k a V b r
  let i : W.val ⟶ V.val := homOfLE hWV
  let res := affineMatrixRestrict V W hWV
  let v' := L.obj.presheaf.map i.op v
  let r' (i : Fin 2) (j : Fin 3) := res (r i j)
  have hv' : L.obj.nonvanishingLocus v' = W.val := by
    change L.obj.nonvanishingLocus (L.obj.presheaf.map i.op v) = _
    rw [Scheme.Modules.nonvanishingLocus_map, hv, inf_eq_left.mpr hWV]
  have hr' (j : Fin 2) (l : Fin 3) :
      (f j l).app W (1 : Γ(A, W)) = r' j l • v' := by
    have hmap : L.obj.presheaf.map i.op ((f j l).app V (1 : Γ(A, V))) =
        (f j l).app W (1 : Γ(A, W)) := by
      rw [← LineSection.restrict_app_one (f j l) V.val, ← LineSection.restrict_app_one (f j l) W.val,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rw [show V.val.leTop.op ≫ i.op = W.val.leTop.op from Subsingleton.elim _ _]
    rw [← hmap, hr j l]
    exact L.obj.val.map_smul i.op (r j l) v
  have he : Etale (Spec.map (CommRingCat.ofHom
      (matrixCoefficientMap (incidenceBaseAlgebraMap k a W) r'))) :=
    etale_affineMatrixJacobianOpen k a V b r
  exact ⟨v', r', hv', hr', he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual blowup above the first image chart has an étale map to the
local-model blowup over the affine Jacobian open. -/
theorem exists_etale_firstImageBlowup_on_JacobianOpen [Smooth a]
    {L : InvertibleSheaf A} (f : SectionMatrix L) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (b : letI := affineMatrixAlgebra k a V; Module.Basis MatrixEntry Γ(A, V) Ω[Γ(A, V)⁄k]) :
    ∃ g : (firstImageBlowupOpen k a f (affineMatrixJacobianOpen k a V b r)).toScheme ⟶
        DKInequality.LocalFourfold.imageChartBlowupS k, Etale g := by
  let W := affineMatrixJacobianOpen k a V b r
  obtain ⟨v', r', hv', hr', he⟩ := exists_etale_frame_on_JacobianOpen k a V f v hv r hr b
  exact ⟨(firstImageBlowupOpenUniversalIso k a f W v' hv' r' hr').hom ≫ pullback.snd _ _,
    etale_firstImageBlowupOpen_toLocalModel k a f W v' hv' r' hr'⟩

end Affine

end DKInequality.ProjectiveFourfold
