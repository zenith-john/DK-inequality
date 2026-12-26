module

public import DKInequality.ThreefoldTargetCenter
public import DKInequality.ThreefoldBundleSmooth
public import DKInequality.SymmetricProjAffinePullback
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-! Compatible affine frames of the dual inclusion and its restriction. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HomogeneousLocalization Polynomial

public section
noncomputable section

namespace DKInequality

universe u

section PullbackBasis

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F : QuasicoherentSheaf X)
  {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (g ⁻¹ᵁ U))

/-- Pull back a section to the bundled quasicoherent pullback. -/
@[expose] def pullbackQuasicoherentSection (s : Γ(F.obj, U)) :
    Γ(((QuasicoherentSheaf.pullback g).obj F).obj, g ⁻¹ᵁ U) :=
  Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) _
    (g.pullbackSections F.obj U s)

set_option backward.isDefEq.respectTransparency false in
def pullbackQuasicoherentBasis {ι : Type*} (b : Module.Basis ι Γ(X, U) Γ(F.obj, U)) :
    Module.Basis ι Γ(Y, g ⁻¹ᵁ U) Γ(((QuasicoherentSheaf.pullback g).obj F).obj, g ⁻¹ᵁ U) := by
  letI : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have : F.obj.IsQuasicoherent := F.property
  exact (b.baseChange Γ(Y, g ⁻¹ᵁ U)).map ((g.pullbackSectionsEquiv F.obj hU hV).trans
    (((Scheme.Modules.sectionsFunctor (g ⁻¹ᵁ U)).mapIso
      (eqToIso (QuasicoherentSheaf.pullback_obj_obj g F).symm)).toLinearEquiv))

set_option backward.isDefEq.respectTransparency false in
theorem pullbackQuasicoherentBasis_apply {ι : Type*}
    (b : Module.Basis ι Γ(X, U) Γ(F.obj, U)) (j : ι) :
    pullbackQuasicoherentBasis g F hU hV b j = pullbackQuasicoherentSection g F (b j) := by
  have : F.obj.IsQuasicoherent := F.property
  rw [pullbackQuasicoherentBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    LinearEquiv.trans_apply]
  exact congrArg (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) _)
    (g.pullbackSectionsEquiv_one_tmul F.obj hU hV (b j))

set_option backward.isDefEq.respectTransparency false in
theorem pullbackQuasicoherentSection_naturality {G : QuasicoherentSheaf X}
    (f : F ⟶ G) (s : Γ(F.obj, U)) :
    Scheme.Modules.Hom.app ((QuasicoherentSheaf.pullback g).map f).hom _
      (pullbackQuasicoherentSection g F s) =
      pullbackQuasicoherentSection g G (Scheme.Modules.Hom.app f.hom U s) := by
  have h : eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm ≫
      ((QuasicoherentSheaf.pullback g).map f).hom =
      (Scheme.Modules.pullback g).map f.hom ≫ eqToHom (QuasicoherentSheaf.pullback_obj_obj g G).symm := by
    rw [QuasicoherentSheaf.pullback_map_hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  unfold pullbackQuasicoherentSection
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, h,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    g.pullbackSections_naturality F.obj U f.hom s]

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackQuasicoherentSection_smul (r : Γ(X, U)) (s : Γ(F.obj, U)) :
    pullbackQuasicoherentSection g F (r • s) = (g.app U r) • pullbackQuasicoherentSection g F s := by
  unfold pullbackQuasicoherentSection
  rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]

end PullbackBasis

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The projectivization of projection onto the second summand is the closed
section `[0:1]`, including over nonreduced base rings. -/
theorem projectiveLine_map_snd_eq_infinity (R : Type u) [CommRing R] :
    let q := _root_.SymmetricAlgebra.gradedMap R (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1)
    ∃ hq, Proj.map q hq = TauCeti.SymmetricAlgebra.projToSpec R R ≫ projectiveLine.infinitySection R := by
  let l : (Fin 2 → R) →ₗ[R] R := LinearMap.proj 1
  let q := _root_.SymmetricAlgebra.gradedMap R l
  have hl : Function.Surjective l := fun r ↦ ⟨fun _ ↦ r, rfl⟩
  have hq := HomogeneousIdeal.irrelevant_le_map_of_surjective q
    (by simpa only [q, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
      _root_.SymmetricAlgebra.map_surjective R l hl)
  refine ⟨hq, ?_⟩
  let x := projectiveLine.coord R 0
  let y := projectiveLine.coord R 1
  let ξ := _root_.SymmetricAlgebra.ι R R (1 : R)
  have hcoord (j : Fin 2) : _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single j 1) =
      projectiveLine.coord R j := by
    fin_cases j <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R 0]
  have hq₀ : q x = 0 := by
    simp [q, x, ← hcoord, l]
  have hq₁ : q y = ξ := by
    simp [q, y, ← hcoord, l, ξ]
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R R
  let c := Proj.awayι G (q y) (q.map_mem (projectiveLine.coord_mem R 1)) one_pos
  have hc : IsIso c := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top c
    rw [Proj.opensRange_awayι, hq₁]
    have h := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R R
      (fun _ : PUnit.{1} ↦ (1 : R)) (by simp)
    simpa [ξ, G] using h
  let μ : R[X] →+* Away G (q y) :=
    (Away.map q y).comp (projectiveLine.awayEquivPolynomial R 1).symm.toRingHom
  have hm : c ≫ Proj.map q hq = Spec.map (CommRingCat.ofHom μ) ≫ projectiveLine.polynomialChartι R 1 := by
    rw [Proj.awayι_comp_map q hq one_pos y (projectiveLine.coord_mem R 1),
      projectiveLine.polynomialChartι_def, ← Spec.map_comp_assoc,
      RingEquiv.toCommRingCatIso_hom, ← CommRingCat.ofHom_comp]
    apply congrArg (· ≫ projectiveLine.awayι R 1)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact congrArg (Away.map q y) ((projectiveLine.awayEquivPolynomial R 1).symm_apply_apply r).symm
  have hmX : μ X = 0 := by
    change (Away.map q y) ((projectiveLine.awayEquivPolynomial R 1).symm X) = 0
    rw [projectiveLine.awayEquivPolynomial_symm_X, Away.map_mk]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, val_zero]
    rw [show q (projectiveLine.coord R (1 : Fin 2).rev) = 0 from hq₀, Localization.mk_zero]
  let ν := (fromZeroRingHom G (Submonoid.powers (q y))).comp (algebraMap R (G 0))
  have hν : c ≫ TauCeti.SymmetricAlgebra.projToSpec R R = Spec.map (CommRingCat.ofHom ν) := by
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.awayι_toSpecCoeff G _ _
  have hbase : Proj.map q hq ≫ (projectiveLine R ↘ Spec (.of R)) =
      TauCeti.SymmetricAlgebra.projToSpec R R := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.projToSpec_def,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def,
      Proj.map_toSpecCoeff]
    intro r
    apply Subtype.ext
    simp [q, GradedRingHom.gradedZeroRingHom]
  have hμC : μ.comp C = ν := by
    have h : Spec.map (CommRingCat.ofHom (μ.comp C)) = Spec.map (CommRingCat.ofHom ν) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      simpa only [Category.assoc, hbase, hν, projectiveLine.polynomialChartι_over,
        Polynomial.algebraMap_eq] using
        (congrArg (· ≫ (projectiveLine R ↘ Spec (.of R))) hm).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hμ : μ = ν.comp (evalRingHom (0 : R)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply, coe_evalRingHom, eval_C] using RingHom.congr_fun hμC r
    · simpa only [RingHom.comp_apply, coe_evalRingHom, eval_X, map_zero] using hmX
  rw [← cancel_epi c, hm, ← Category.assoc c, hν, projectiveLine.infinitySection_def,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hμ]

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
variable (o : ThreefoldRationalPoint p)

local notation "B" => threefoldBlownUpBase o
local notation "E" => threefoldExceptional o
local notation "i" => threefoldExceptionalι o

variable (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
variable (hV : Scheme.Modules.isFiniteLocallyFree _
  (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))

set_option quotPrecheck false
local notation "V" => (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ :
  FiniteLocallyFreeSheaf B)
local notation "Q" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V))
local notation "Q₀" => ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj
  (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o)))
local notation "F" => ((QuasicoherentSheaf.pullback i).obj Q)
local notation "F₀" => ((QuasicoherentSheaf.pullback i).obj Q₀)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The two affine dual bases put the actual elementary inclusion in diagonal form. -/
theorem threefoldBundleDualInclusion_exists_bases (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) :
    ∃ (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val)),
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 0) = v 0 ∧
        Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 := by
  obtain ⟨eM, eN, he⟩ := c.exists_dualCoordinateEquivs U.property
    (threefoldAmbientBundle o).property hV
  let R := Γ(B, U.val)
  let e : (Fin 2 → R) ≃ₗ[R] R × R := LinearEquiv.finTwoArrow R R
  let v₀ := (Pi.basisFun R (Fin 2)).map (e.trans eM.symm)
  let v := (Pi.basisFun R (Fin 2)).map (e.trans eN.symm)
  have h₀ : e (Pi.basisFun R (Fin 2) 0) = (1, 0) := by ext <;> simp [e]
  have h₁ : e (Pi.basisFun R (Fin 2) 1) = (0, 1) := by ext <;> simp [e]
  have hd (s : Γ((Q₀).obj, U.val)) :
      eN (Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val s) =
        ((eM s).1, c.t * (eM s).2) := by
    have hs := he s
    rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom, Scheme.Modules.sectionsFunctor_map] at hs
    exact hs
  have hM (j : Fin 2) : eM (v₀ j) = e (Pi.basisFun R (Fin 2) j) := by
    change eM (eM.symm _) = _
    exact eM.apply_symm_apply _
  have hN (j : Fin 2) : eN (v j) = e (Pi.basisFun R (Fin 2) j) := by
    change eN (eN.symm _) = _
    exact eN.apply_symm_apply _
  refine ⟨v₀, v, eN.injective ?_, eN.injective ?_⟩
  · rw [hd]
    erw [hM, hN, h₀, mul_zero]
  · rw [hd]
    erw [hM, map_smul, hN, h₁]
    exact Prod.ext (mul_zero _).symm rfl

section TransformChart

local notation "D" => (threefoldTransformOpen o).toScheme
local notation "j₀" => (threefoldTransformOpen o).ι

set_option backward.isDefEq.respectTransparency false in
private theorem threefoldTransformChart_affine_unit (U : (B).affineOpens) (t : Γ(B, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t}) :
    IsAffineOpen (j₀ ⁻¹ᵁ U.val) ∧ IsUnit ((j₀).app U.val t) := by
  let T := Γ(D, j₀ ⁻¹ᵁ U.val)
  let : Algebra Γ(B, U.val) T := ((j₀).app U.val).hom.toAlgebra
  have : IsLocalization.Away t T := isLocalization_cartierComplement (threefoldExceptionalIdeal o) U t ht
  exact ⟨U.property.preimage j₀, IsLocalization.Away.algebraMap_isUnit t⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On the transform open of an actual Cartier chart, the dual inclusion has
the projective coordinates `[x : ty]` in the pulled-back adapted bases. -/
theorem threefoldProjectivizedDualInclusionOnOpen_cartierChart_of_bases
    (U : (B).affineOpens) (t₀ : Γ(B, U.val))
    (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t₀})
    (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q₀).obj, U.val))
    (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val))
    (hv₀ : Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 0) = v 0)
    (hv₁ : Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = t₀ • v 1) :
    ∃ (hW : IsAffineOpen (j₀ ⁻¹ᵁ U.val)),
      let W : (D).AffineZariskiSite := ⟨_, hW⟩
      let R := Γ(D, W.toOpens)
      let Qopen₀ := (QuasicoherentSheaf.pullback j₀).obj Q₀
      let Qopen := (QuasicoherentSheaf.pullback j₀).obj Q
      let A₀ := (gradedSymmetricAlgebra D).obj Qopen₀
      let A := (gradedSymmetricAlgebra D).obj Qopen
      ∃ (w₀ : Module.Basis (Fin 2) R Γ(Qopen₀.obj, W.toOpens))
        (w : Module.Basis (Fin 2) R Γ(Qopen.obj, W.toOpens)) (t : Rˣ),
        (∀ l, w₀ l = pullbackQuasicoherentSection j₀ Q₀ (v₀ l)) ∧
        (∀ l, w l = pullbackQuasicoherentSection j₀ Q (v l)) ∧
        (t : R) = (j₀).app U.val t₀ ∧ ∀ l : Fin 2,
          let u : Fin 2 → Rˣ := fun n ↦ if n = 0 then 1 else t
          projectiveLine.polynomialChartι R l ≫ (symmetricBasisProjIso Qopen W w).inv ≫
            A.obj.relativeProjCover.f W ≫ (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C : R →+* R[X])
            (C ((u l.rev : R) * ↑(u l)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R l ≫
              (symmetricBasisProjIso Qopen₀ W w₀).inv ≫ A₀.obj.relativeProjCover.f W := by
  obtain ⟨hW, ht⟩ := threefoldTransformChart_affine_unit o U t₀ hI
  let w₀ := pullbackQuasicoherentBasis j₀ Q₀ U.property hW v₀
  let w := pullbackQuasicoherentBasis j₀ Q U.property hW v
  have hw₀ := pullbackQuasicoherentBasis_apply j₀ Q₀ U.property hW v₀
  have hw := pullbackQuasicoherentBasis_apply j₀ Q U.property hW v
  refine ⟨hW, w₀, w, ht.unit, hw₀, hw, ht.unit_spec, ?_⟩
  have := threefoldBundleDualInclusion_isIso_pullback o m a b hV
  intro l
  let e := asIso ((QuasicoherentSheaf.pullback j₀).map (threefoldBundleDualInclusion o m a b hV))
  refine symmetricBasisProjIso_iso_polynomialChart e ⟨_, hW⟩ w₀ w
    (fun n ↦ if n = 0 then 1 else ht.unit) ?_ l
  intro l'
  change Scheme.Modules.Hom.app ((QuasicoherentSheaf.pullback j₀).map
    (threefoldBundleDualInclusion o m a b hV)).hom _ (w₀ l') = _
  rw [hw₀, pullbackQuasicoherentSection_naturality, hw]
  fin_cases l'
  · change pullbackQuasicoherentSection j₀ Q
      (Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 0)) =
        (1 : Γ(D, j₀ ⁻¹ᵁ U.val)) • pullbackQuasicoherentSection j₀ Q (v 0)
    rw [hv₀, one_smul]
  · change pullbackQuasicoherentSection j₀ Q
      (Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1)) =
        (ht.unit : Γ(D, j₀ ⁻¹ᵁ U.val)) • pullbackQuasicoherentSection j₀ Q (v 1)
    rw [hv₁, pullbackQuasicoherentSection_smul, ht.unit_spec]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
theorem threefoldProjectivizedDualInclusionOnOpen_cartierChart
    (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    ∃ (hW : IsAffineOpen (j₀ ⁻¹ᵁ U.val)),
      let W : (D).AffineZariskiSite := ⟨_, hW⟩
      let R := Γ(D, W.toOpens)
      let Qopen₀ := (QuasicoherentSheaf.pullback j₀).obj Q₀
      let Qopen := (QuasicoherentSheaf.pullback j₀).obj Q
      let A₀ := (gradedSymmetricAlgebra D).obj Qopen₀
      let A := (gradedSymmetricAlgebra D).obj Qopen
      ∃ (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q₀).obj, U.val))
        (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val))
        (w₀ : Module.Basis (Fin 2) R Γ(Qopen₀.obj, W.toOpens))
        (w : Module.Basis (Fin 2) R Γ(Qopen.obj, W.toOpens)) (t : Rˣ),
        (∀ l, w₀ l = pullbackQuasicoherentSection j₀ Q₀ (v₀ l)) ∧
        (∀ l, w l = pullbackQuasicoherentSection j₀ Q (v l)) ∧
        (t : R) = (j₀).app U.val c.t ∧ ∀ l : Fin 2,
          let u : Fin 2 → Rˣ := fun n ↦ if n = 0 then 1 else t
          projectiveLine.polynomialChartι R l ≫ (symmetricBasisProjIso Qopen W w).inv ≫
            A.obj.relativeProjCover.f W ≫ (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C : R →+* R[X])
            (C ((u l.rev : R) * ↑(u l)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R l ≫
              (symmetricBasisProjIso Qopen₀ W w₀).inv ≫ A₀.obj.relativeProjCover.f W := by
  obtain ⟨v₀, v, hv₀, hv₁⟩ := threefoldBundleDualInclusion_exists_bases o m a b hV U c
  obtain ⟨hW, h⟩ := threefoldProjectivizedDualInclusionOnOpen_cartierChart_of_bases
    o m a b hV U c.t hI v₀ v hv₀ hv₁
  exact ⟨hW, v₀, v, h⟩

end TransformChart

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On the exceptional curve the actual restricted first coordinate survives, and
the second coordinate is zero. The two bases are pullbacks of the Cartier chart bases. -/
theorem threefoldResidualDualInclusion_exists_bases (U : (B).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}) :
    let U' := i ⁻¹ᵁ U.val
    ∃ (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val))
      (w₀ : Module.Basis (Fin 2) Γ(E, U') Γ((F₀).obj, U'))
      (w : Module.Basis (Fin 2) Γ(E, U') Γ((F).obj, U')),
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 0) = v 0 ∧
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 ∧
      (∀ j, w₀ j = pullbackQuasicoherentSection i Q₀ (v₀ j)) ∧
      (∀ j, w j = pullbackQuasicoherentSection i Q (v j)) ∧
      Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom U' (w₀ 0) = w 0 ∧
      Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom U' (w₀ 1) = 0 := by
  obtain ⟨v₀, v, hv₀, hv₁⟩ := threefoldBundleDualInclusion_exists_bases o m a b hV U c
  let w₀ := pullbackQuasicoherentBasis i Q₀ U.property (U.property.preimage i) v₀
  let w := pullbackQuasicoherentBasis i Q U.property (U.property.preimage i) v
  have hw₀ j := pullbackQuasicoherentBasis_apply i Q₀ U.property (U.property.preimage i) v₀ j
  have hw j := pullbackQuasicoherentBasis_apply i Q U.property (U.property.preimage i) v j
  have ht : (i).app U.val c.t = 0 := by
    apply RingHom.mem_ker.mp
    rw [show RingHom.ker ((i).app U.val).hom = (threefoldExceptionalIdeal o).ideal U from
      (threefoldExceptionalIdeal o).ker_subschemeι_app U, hI]
    exact Ideal.subset_span (by simp)
  refine ⟨v₀, v, w₀, w, hv₀, hv₁, hw₀, hw, ?_, ?_⟩
  · erw [hw₀, hw, threefoldResidualDualInclusion,
      pullbackQuasicoherentSection_naturality, hv₀]
  · erw [hw₀, threefoldResidualDualInclusion,
      pullbackQuasicoherentSection_naturality, hv₁, pullbackQuasicoherentSection_smul, ht,
      zero_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The quotient defining the actual target center reads off the second coordinate
in a basis where the restricted inclusion has matrix `diag(1,0)`. -/
theorem threefoldTargetCenterQuotientMap_coord {U : (E).Opens} (hU : IsAffineOpen U)
    (w₀ : Module.Basis (Fin 2) Γ(E, U) Γ((F₀).obj, U))
    (w : Module.Basis (Fin 2) Γ(E, U) Γ((F).obj, U))
    (hw₀ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom U (w₀ 0) = w 0)
    (hw₁ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom U (w₀ 1) = 0) :
    ∃ e : Γ((threefoldTargetCenterQuotient o m a b hV).obj, U) ≃ₗ[Γ(E, U)] Γ(E, U),
      ∀ s : Γ((F).obj, U),
        e (Scheme.Modules.Hom.app (threefoldTargetCenterQuotientMap o m a b hV).hom U s) =
          w.coord 1 s := by
  let d := (threefoldResidualDualInclusion o m a b hV).hom
  let l : Γ((F₀).obj, U) →ₗ[Γ(E, U)] Γ((F).obj, U) :=
    ((Scheme.Modules.sectionsFunctor U).map d).hom
  let f := w.coord 1
  have hl₀ : l (w₀ 0) = w 0 := hw₀
  have hl₁ : l (w₀ 1) = 0 := hw₁
  have hf₀ : f (w 0) = 0 := by simp [f, Module.Basis.coord_apply]
  have hf₁ : f (w 1) = 1 := by simp [f, Module.Basis.coord_apply]
  have hs : Function.Surjective f := fun r ↦ ⟨r • w 1, by rw [map_smul, hf₁, smul_eq_mul, mul_one]⟩
  have hker : LinearMap.range l = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      have hy : w₀.repr y 0 • w₀ 0 + w₀.repr y 1 • w₀ 1 = y := by
        simpa only [Fin.sum_univ_two] using w₀.sum_repr y
      rw [← hy, map_add, map_smul, map_smul, hl₀, hl₁, smul_zero, add_zero]
      rw [map_smul f, hf₀, smul_zero]
    · intro hx
      have hx' : w.repr x 1 = 0 := hx
      refine ⟨w.repr x 0 • w₀ 0, ?_⟩
      have hsum : w.repr x 0 • w 0 + w.repr x 1 • w 1 = x := by
        simpa only [Fin.sum_univ_two] using w.sum_repr x
      rw [hx', zero_smul, add_zero] at hsum
      rw [map_smul, hl₀, hsum]
  have : (F₀).obj.IsQuasicoherent := (F₀).property
  have : (F).obj.IsQuasicoherent := (F).property
  let e := (Scheme.Modules.sectionsCokernelEquiv d hU).trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hs))
  refine ⟨e, fun s ↦ ?_⟩
  change e (Scheme.Modules.Hom.app (cokernel.π d) U s) = f s
  dsimp only [e, LinearEquiv.trans_apply]
  erw [Scheme.Modules.sectionsCokernelEquiv_π_app, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- On each affine chart with the adapted dual bases, the actual center in the
exceptional bundle is the section with homogeneous coordinates `[0:1]`. -/
theorem threefoldTargetCenterExceptionalι_chart (U : (E).AffineZariskiSite)
    (w₀ : Module.Basis (Fin 2) Γ(E, U.toOpens) Γ((F₀).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(E, U.toOpens) Γ((F).obj, U.toOpens))
    (hw₀ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      U.toOpens (w₀ 0) = w 0)
    (hw₁ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      U.toOpens (w₀ 1) = 0) :
    let T := Γ(E, U.toOpens)
    let C := ((gradedSymmetricAlgebra E).obj (threefoldTargetCenterQuotient o m a b hV)).obj
    let A := ((gradedSymmetricAlgebra E).obj F).obj
    let d := symmetricSectionsProjIso F U.property ≪≫ Proj.symmetricAlgebraMapIso T w.equivFun.symm
    IsIso (Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens)) ∧
      IsPullback (C.relativeProjCover.f U)
        (Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens) ≫ projectiveLine.infinitySection T)
        (threefoldTargetCenterExceptionalι o m a b hV) (d.inv ≫ A.relativeProjCover.f U) := by
  intro T C A d
  let Qc := threefoldTargetCenterQuotient o m a b hV
  let q := threefoldTargetCenterQuotientMap o m a b hV
  obtain ⟨e, he⟩ := threefoldTargetCenterQuotientMap_coord o m a b hV U.property w₀ w hw₀ hw₁
  let l := ((Scheme.Modules.sectionsFunctor U.toOpens).map q.hom).hom
  let ρ : (F).obj ⟶ Qc.obj := q.hom
  have : Epi ρ := inferInstanceAs (Epi (threefoldTargetCenterQuotientMap o m a b hV).hom)
  have hl : Function.Surjective l :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (X := E) ρ U.toOpens U.property
  let L := _root_.SymmetricAlgebra.gradedMap T l
  have hL : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map L :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective L
      (by simpa only [L, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
        _root_.SymmetricAlgebra.map_surjective T l hl)
  obtain ⟨h₁, hchart⟩ := symmetricRelativeProjClosedImmersion_chart q U
  let M := CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra E).map q).hom U.toOpens
  obtain ⟨h₂, hsnd⟩ := projectiveLine_map_snd_eq_infinity T
  let dC := symmetricSectionsProjIso Qc U.property ≪≫ Proj.symmetricAlgebraMapIso T e.symm
  have hmap : Proj.map M h₁ ≫ d.hom = dC.hom ≫
      Proj.map (_root_.SymmetricAlgebra.gradedMap T (LinearMap.proj (R := T) (φ := fun _ : Fin 2 ↦ T) 1)) h₂ := by
    change (Proj.map M h₁) ≫ (symmetricSectionsProjIso F U.property).hom ≫
        (Proj.symmetricAlgebraMapIso T w.equivFun.symm).hom =
      ((symmetricSectionsProjIso Qc U.property).hom ≫ (Proj.symmetricAlgebraMapIso T e.symm).hom) ≫ _
    rw [← Category.assoc, symmetricSectionsProjIso_hom_map F U.property q h₁ hL]
    simp only [Category.assoc, Proj.symmetricAlgebraMapIso_hom]
    rw [← Proj.map_comp, ← Proj.map_comp]
    apply congrArg ((symmetricSectionsProjIso Qc U.property).hom ≫ ·)
    apply Proj.map_congr
    change L.comp (_root_.SymmetricAlgebra.gradedMap T w.equivFun.symm.toLinearMap) = _
    dsimp only [L]
    simp only [_root_.SymmetricAlgebra.gradedMap_comp]
    congr 1
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (l (w.equivFun.symm x)) = e (e.symm (x 1))
    erw [he, e.apply_symm_apply, Module.Basis.coord_equivFun_symm]
  have hover : dC.hom ≫ TauCeti.SymmetricAlgebra.projToSpec T T =
      Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens) := by
    dsimp only [dC, Iso.trans_hom]
    erw [Category.assoc, Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over Qc U.property
  have hiso : IsIso (Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens)) := by
    have := isIso_projToSpec_symSelf T
    rw [← hover]
    infer_instance
  have hcomm : C.relativeProjCover.f U ≫ threefoldTargetCenterExceptionalι o m a b hV =
      (Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens) ≫ projectiveLine.infinitySection T) ≫
        d.inv ≫ A.relativeProjCover.f U := by
    rw [threefoldTargetCenterExceptionalι, hchart]
    simp only [← Category.assoc]
    apply congrArg (· ≫ A.relativeProjCover.f U)
    apply (cancel_mono d.hom).mp
    change Proj.map M h₁ ≫ d.hom =
      ((Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens) ≫ projectiveLine.infinitySection T) ≫ d.inv) ≫ d.hom
    rw [Category.assoc _ d.inv, Iso.inv_hom_id, Category.comp_id, hmap, hsnd, ← Category.assoc, hover]
  let π := (projectiveLine T ↘ Spec (.of T))
  have hπ : π = TauCeti.SymmetricAlgebra.projToSpec T (Fin 2 → T) :=
    TauCeti.SymmetricAlgebra.over_eq_projToSpec T (Fin 2 → T)
  have hd : d.hom ≫ π = Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) := by
    dsimp only [d, Iso.trans_hom]
    rw [hπ]
    erw [Category.assoc, Proj.symmetricAlgebraMapIso_hom_projToSpec]
    exact symmetricSectionsProjIso_over F U.property
  have hbot : IsPullback (d.inv ≫ A.relativeProjCover.f U) (π ≫ U.property.isoSpec.inv)
      A.relativeProjToBase U.toOpens.ι := by
    refine (A.isPullback_relativeProjCover U).flip.of_iso' d.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) ?_ (by simp) (by simp)
    have hd' : d.inv ≫ Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) = π := by
      rw [← hd, Iso.inv_hom_id_assoc]
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.property.isoSpec.inv) hd')
  refine ⟨hiso, IsPullback.of_bot ?_ hcomm hbot⟩
  have hinf : projectiveLine.infinitySection T ≫ π ≫ U.property.isoSpec.inv = U.property.isoSpec.inv :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U.property.isoSpec.inv) (projectiveLine.infinitySection_over T)).trans (Category.id_comp _))
  have hcenter : threefoldTargetCenterExceptionalι o m a b hV ≫ A.relativeProjToBase = C.relativeProjToBase :=
    threefoldTargetCenterExceptionalι_over o m a b hV
  rw [hcenter, Category.assoc, hinf]
  exact (C.isPullback_relativeProjCover U).flip

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial chart of the exceptional projective bundle defined by a dual basis. -/
@[expose] def threefoldTargetExceptionalPolynomialChartι (U : (E).AffineZariskiSite)
    (w : Module.Basis (Fin 2) Γ(E, U.toOpens) Γ((F).obj, U.toOpens)) (j : Fin 2) :
    let T := Γ(E, U.toOpens)
    Spec (.of T[X]) ⟶ threefoldTargetExceptional o m a b hV :=
  let T := Γ(E, U.toOpens)
  let d := symmetricSectionsProjIso F U.property ≪≫ Proj.symmetricAlgebraMapIso T w.equivFun.symm
  projectiveLine.polynomialChartι T j ≫ d.inv ≫ ((gradedSymmetricAlgebra E).obj F).obj.relativeProjCover.f U

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- On the chart where the second coordinate is nonzero, the restriction of the
actual center ideal to the exceptional projective bundle is `(X)`. -/
theorem threefoldTargetCenterExceptionalIdeal_secondChart (U : (E).AffineZariskiSite)
    (w₀ : Module.Basis (Fin 2) Γ(E, U.toOpens) Γ((F₀).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(E, U.toOpens) Γ((F).obj, U.toOpens))
    (hw₀ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      U.toOpens (w₀ 0) = w 0)
    (hw₁ : Scheme.Modules.Hom.app (threefoldResidualDualInclusion o m a b hV).hom
      U.toOpens (w₀ 1) = 0) :
    let T := Γ(E, U.toOpens)
    (threefoldTargetCenterExceptionalι o m a b hV).ker.comap
        (threefoldTargetExceptionalPolynomialChartι o m a b hV U w 1) =
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({X} : Set T[X])).map
        (Scheme.ΓSpecIso (.of T[X])).inv.hom) := by
  intro T
  let C := ((gradedSymmetricAlgebra E).obj (threefoldTargetCenterQuotient o m a b hV)).obj
  let n := Proj.toSpecCoeff (C.gradedSectionsGrading U.toOpens)
  let z := Spec.map (CommRingCat.ofHom (evalRingHom (0 : T)))
  obtain ⟨hiso, h⟩ := threefoldTargetCenterExceptionalι_chart o m a b hV U w₀ w hw₀ hw₁
  have : IsIso n := hiso
  have hsmall : IsPullback (n ≫ z) (𝟙 _) (projectiveLine.polynomialChartι T 1)
      (n ≫ projectiveLine.infinitySection T) :=
    IsPullback.of_vert_isIso_mono ⟨by simp only [z, projectiveLine.infinitySection_def,
      Category.assoc, Category.id_comp]⟩
  have hbig := hsmall.paste_vert h.flip
  rw [threefoldTargetExceptionalPolynomialChartι, ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ hbig,
    Scheme.Hom.ker_comp_of_isIso]
  dsimp only [z]
  rw [Scheme.Hom.ker_Spec_map]
  simp only [CommRingCat.hom_ofHom, ker_evalRingHom, map_zero, sub_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The exact center equation on the exceptional bundle can be reached from a
Cartier affine chart at any point of the exceptional curve. The coordinates on
the exceptional bundle are pulled back from a basis over the original chart. -/
theorem threefoldTargetCenter_exists_exceptionalChart_equation
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (y : E) :
    ∃ (U : (B).affineOpens) (_ : (i) y ∈ U.val)
      (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
        U.val),
      (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t} ∧
      let U' := affinePreimageChart (i) (⟨U.val, U.property⟩ : (B).AffineZariskiSite)
      let T := Γ(E, U'.toOpens)
      ∃ (v : Module.Basis (Fin 2) Γ(B, U.val) Γ((Q).obj, U.val))
        (w : Module.Basis (Fin 2) T Γ((F).obj, U'.toOpens)),
        (∀ j, w j = pullbackQuasicoherentSection (i) Q (v j)) ∧
        (threefoldTargetCenterExceptionalι o m a b hV).ker.comap
            (threefoldTargetExceptionalPolynomialChartι o m a b hV U' w 1) =
          Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({X} : Set T[X])).map
            (Scheme.ΓSpecIso (.of T[X])).inv.hom) := by
  obtain ⟨U, hU, c, hc⟩ :=
    threefoldElementaryKernel_exists_CartierChart o (threefoldExceptionalTwist o m) a b hab ((i) y)
  obtain ⟨v₀, v, w₀, w, _, _, _, hw, hw₀, hw₁⟩ :=
    threefoldResidualDualInclusion_exists_bases o m a b hV U c hc
  exact ⟨U, hU, c, hc, v, w, hw,
    threefoldTargetCenterExceptionalIdeal_secondChart o m a b hV
      (affinePreimageChart (i) ⟨U.val, U.property⟩) w₀ w hw₀ hw₁⟩

end DKInequality
