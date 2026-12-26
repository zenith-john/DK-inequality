module

public import DKInequality.FourfoldFlagStrictTransform
public import DKInequality.FourfoldFlagScale
import DKInequality.LineBundleProducts
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! The total transform factors with multiplicity one in every order of
the row and column coordinates. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

variable {k R : Type} [Field k] [CommRing R] {A : Scheme} {L : InvertibleSheaf A}

abbrev flagSpecIdeal (I : Ideal R) : (Spec (.of R)).IdealSheafData :=
  ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)

private theorem flagSpecIdeal_regular_mod (J : Ideal R) (x : R)
    (hx : IsSMulRegular (R ⧸ J) (Ideal.Quotient.mk J x)) :
    ((flagSpecIdeal (Ideal.span {x})).comap (flagSpecIdeal J).subschemeι).IsEffectiveCartier := by
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have : IsClosedImmersion π :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hh : π.ker = (flagSpecIdeal J).subschemeι.ker := by
    dsimp only [π]
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker, ker_subschemeι]
  let l := IsClosedImmersion.lift π (flagSpecIdeal J).subschemeι hh.le
  have : IsIso l := IsClosedImmersion.isIso_lift _ _ hh
  have hπ : ((flagSpecIdeal (Ideal.span {x})).comap π).IsEffectiveCartier := by
    dsimp only [π]
    rw [flagSpecIdeal, comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    have hC := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop
      (𝟙 (Spec (.of (R ⧸ J)))) (Scheme.isSMulRegular_ΓSpecIso_inv hx)
    rwa [Scheme.Hom.id_appTop] at hC
  have hl : l ≫ π = (flagSpecIdeal J).subschemeι := IsClosedImmersion.lift_fac _ _ _
  rw [← hl, comap_comp]
  exact hπ.comap l

set_option backward.isDefEq.respectTransparency false in
private theorem centerBaseIdeal_flag_coordinates (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) :
    (centerBaseIdeal f).ideal V = Ideal.span {r 0 2, r 1 2, r 0 0 + r 1 1} := by
  have hw (S : _) (i : S ⟶ V.val) :
      Function.Bijective fun c : Γ(A, S) ↦ c • L.obj.presheaf.map i.op v := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff v (𝟙 V.val)).mp hv.ge S i
  let frame := normalizedDualFrameOfGenerator L V v hw
  have hnorm := normalizedDualFrameOfGenerator_pairing L V v hw
  have h (i j) : sectionCoefficient L (f i j) V frame = r i j :=
    sectionCoefficient_eq_of_app_one L (f i j) V frame v _ hnorm (hr i j)
  have hsum : sectionCoefficient L (f 0 0 + f 1 1) V frame = r 0 0 + r 1 1 := by
    apply sectionCoefficient_eq_of_app_one L _ V frame v _ hnorm
    rw [Scheme.Modules.Hom.add_app]
    change (f 0 0).app V (1 : Γ(A, V)) + (f 1 1).app V (1 : Γ(A, V)) = _
    rw [hr 0 0, hr 1 1, add_smul]
  rw [centerBaseIdeal, Scheme.IdealSheafData.ideal_sup, Scheme.IdealSheafData.ideal_sup]
  change (sectionZeroIdeal L (f 0 2)).ideal V ⊔ (sectionZeroIdeal L (f 1 2)).ideal V ⊔
    (sectionZeroIdeal L (f 0 0 + f 1 1)).ideal V = _
  rw [sectionZeroIdeal_ideal_eq_span_coefficient L _ V frame,
    sectionZeroIdeal_ideal_eq_span_coefficient L _ V frame,
    sectionZeroIdeal_ideal_eq_span_coefficient L _ V frame, h, h, hsum]
  simp only [← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

variable (k : Type) [Field k] (ρ : Fin 2 ≃ Fin 2) (σ : Fin 3 ≃ Fin 3)

/-- The three original equations expressed in an order in which the pivot
row and column both come first. -/
abbrev flagModelCenter : Ideal (UniversalMatrixRing k) :=
  Ideal.span {universalMatrix k (ρ.symm 0) (σ.symm 2),
    universalMatrix k (ρ.symm 1) (σ.symm 2),
    universalMatrix k (ρ.symm 0) (σ.symm 0) + universalMatrix k (ρ.symm 1) (σ.symm 1)}

theorem flagModelCenter_map (α : k →+* R) (r : Fin 2 → Fin 3 → R) :
    (flagModelCenter k ρ σ).map (matrixCoefficientMap α fun i j ↦ r (ρ i) (σ j)) =
      Ideal.span {r 0 2, r 1 2, r 0 0 + r 1 1} := by
  rw [flagModelCenter, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, map_add]
  simp only [matrixCoefficientMap_entry, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem flagModelCenter_comap (f : SectionMatrix L) (V : A.affineOpens)
    (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v)
    (α : k →+* Γ(A, V)) :
    (centerBaseIdeal f).comap V.property.fromSpec =
      (flagSpecIdeal (flagModelCenter k ρ σ)).comap (Spec.map (CommRingCat.ofHom
        (matrixCoefficientMap α fun i j ↦ r (ρ i) (σ j)))) := by
  rw [comap_fromSpec_eq_ofIdealTop, flagSpecIdeal, comap_ofIdealTop_map_ΓSpecIso_inv,
    CommRingCat.hom_ofHom, flagModelCenter_map]
  exact congrArg (fun I : Ideal Γ(A, V) ↦ ofIdealTop (X := Spec Γ(A, V))
    (I.map (Scheme.ΓSpecIso Γ(A, V)).inv.hom))
    (centerBaseIdeal_flag_coordinates f V v hv r hr)

/-- On the universal affine chart the three equations have a common
scale factor, and division leaves exactly the three direction equations. -/
theorem flagModelCenter_factor :
    (flagModelCenter k ρ σ).map (simultaneousMatrixMap k) =
      Ideal.span {flagScale k} * flagResidualIdeal k ρ σ := by
  rw [flagModelCenter, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, map_add, flagResidualIdeal, Ideal.span_mul_span, Set.singleton_mul,
    flagResidualSet, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp only [simultaneousMatrixMap_entry, mul_add]

abbrev flagExceptionalSheaf :=
  (matrixOriginSheaf k).comap (Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k)))

theorem flagExceptionalSheaf_eq :
    flagExceptionalSheaf k = flagSpecIdeal (Ideal.span {flagScale k}) := by
  rw [flagExceptionalSheaf, matrixOriginSheaf, comap_ofIdealTop_map_ΓSpecIso_inv,
    CommRingCat.hom_ofHom, matrixOriginIdeal_simultaneous]
  simp only [rowModelEntry, Matrix.cons_val_zero, mul_one]

theorem flagModelCenter_factor_sheaf :
    (flagSpecIdeal (flagModelCenter k ρ σ)).comap
      (Spec.map (CommRingCat.ofHom (simultaneousMatrixMap k))) =
    flagExceptionalSheaf k * flagSpecIdeal (flagResidualIdeal k ρ σ) := by
  rw [flagSpecIdeal, comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
    flagModelCenter_factor, Ideal.map_mul, ofIdealTop_mul, flagExceptionalSheaf_eq]

theorem flagExceptionalOnResidual :
    ((flagExceptionalSheaf k).comap (flagSpecIdeal (flagResidualIdeal k ρ σ)).subschemeι
      ).IsEffectiveCartier := by
  rw [flagExceptionalSheaf_eq]
  exact flagSpecIdeal_regular_mod _ _ (flagScale_regular_mod_residual k ρ σ)

end DKInequality.ProjectiveFourfold
