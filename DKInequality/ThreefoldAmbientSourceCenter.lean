module

public import DKInequality.ThreefoldAmbientProjective
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The source center in the projectivization of the ambient dual sheaf. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace DKInequality

universe u

noncomputable section

open Polynomial HomogeneousLocalization

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The projectivization of projection onto the first summand is the closed
section `[1:0]`, including over nonreduced base rings. -/
theorem projectiveLine_map_fst_eq_zero (R : Type u) [CommRing R] :
    let q := _root_.SymmetricAlgebra.gradedMap R (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0)
    ∃ hq, Proj.map q hq = TauCeti.SymmetricAlgebra.projToSpec R R ≫ Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) ≫
        projectiveLine.polynomialChartι R 0 := by
  let l : (Fin 2 → R) →ₗ[R] R := LinearMap.proj 0
  let q := _root_.SymmetricAlgebra.gradedMap R l
  have hl : Function.Surjective l := fun r ↦ ⟨fun _ ↦ r, rfl⟩
  have hq := HomogeneousIdeal.irrelevant_le_map_of_surjective q
    (by simpa only [q, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
      _root_.SymmetricAlgebra.map_surjective R l hl)
  refine ⟨hq, ?_⟩
  let x := projectiveLine.coord R 1
  let y := projectiveLine.coord R 0
  let ξ := _root_.SymmetricAlgebra.ι R R (1 : R)
  have hcoord (j : Fin 2) : _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single j 1) =
      projectiveLine.coord R j := by
    fin_cases j <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R 0]
  have hq₀ : q x = 0 := by
    simp [q, x, ← hcoord, l]
  have hq₁ : q y = ξ := by
    simp [q, y, ← hcoord, l, ξ]
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R R
  let c := Proj.awayι G (q y) (q.map_mem (projectiveLine.coord_mem R 0)) one_pos
  have hc : IsIso c := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top c
    rw [Proj.opensRange_awayι, hq₁]
    have h := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R R
      (fun _ : PUnit.{1} ↦ (1 : R)) (by simp)
    simpa [ξ, G] using h
  let μ : R[X] →+* Away G (q y) :=
    (Away.map q y).comp (projectiveLine.awayEquivPolynomial R 0).symm.toRingHom
  have hm : c ≫ Proj.map q hq = Spec.map (CommRingCat.ofHom μ) ≫ projectiveLine.polynomialChartι R 0 := by
    rw [Proj.awayι_comp_map q hq one_pos y (projectiveLine.coord_mem R 0),
      projectiveLine.polynomialChartι_def, ← Spec.map_comp_assoc,
      RingEquiv.toCommRingCatIso_hom, ← CommRingCat.ofHom_comp]
    apply congrArg (· ≫ projectiveLine.awayι R 0)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact congrArg (Away.map q y) ((projectiveLine.awayEquivPolynomial R 0).symm_apply_apply r).symm
  have hmX : μ X = 0 := by
    change (Away.map q y) ((projectiveLine.awayEquivPolynomial R 0).symm X) = 0
    rw [projectiveLine.awayEquivPolynomial_symm_X, Away.map_mk]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, val_zero]
    rw [show q (projectiveLine.coord R (0 : Fin 2).rev) = 0 from hq₀, Localization.mk_zero]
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
  rw [← cancel_epi c, hm, ← Category.assoc c, hν,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hμ]

/-- Any quotient killing the second basis vector factors through the first
coordinate. This works over rings with zero divisors. -/
private theorem proj_quotient_first {R M N : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (w : Module.Basis (Fin 2) R M)
    (l : M →ₗ[R] N) (hl : Function.Surjective l) (hk : l (w 1) = 0)
    (hL : HomogeneousIdeal.irrelevant _ ≤
      (HomogeneousIdeal.irrelevant _).map (_root_.SymmetricAlgebra.gradedMap R l)) :
    Proj.map (_root_.SymmetricAlgebra.gradedMap R l) hL ≫
      (Proj.symmetricAlgebraMapIso R w.equivFun.symm).hom =
    TauCeti.SymmetricAlgebra.projToSpec R N ≫
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) ≫ projectiveLine.polynomialChartι R 0 := by
  let g : R →ₗ[R] N := LinearMap.toSpanSingleton R N (l (w 0))
  have he (x : M) : l x = g (w.coord 0 x) := by
    have hx : w.repr x 0 • w 0 + w.repr x 1 • w 1 = x := by
      simpa only [Fin.sum_univ_two] using w.sum_repr x
    have h := congrArg l hx
    rw [map_add, map_smul, map_smul, hk, smul_zero, add_zero] at h
    exact h.symm
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hl y
    exact ⟨_, (he x).symm⟩
  let G := _root_.SymmetricAlgebra.gradedMap R g
  have hG := HomogeneousIdeal.irrelevant_le_map_of_surjective G
    (by simpa only [G, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
      _root_.SymmetricAlgebra.map_surjective R g hg)
  have hover : Proj.map G hG ≫ TauCeti.SymmetricAlgebra.projToSpec R R =
      TauCeti.SymmetricAlgebra.projToSpec R N := by
    rw [TauCeti.SymmetricAlgebra.projToSpec_def,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def,
      Proj.map_toSpecCoeff]
    intro r
    apply Subtype.ext
    simp [G, GradedRingHom.gradedZeroRingHom]
  obtain ⟨h₂, hfst⟩ := projectiveLine_map_fst_eq_zero R
  rw [← hover, Category.assoc, ← hfst, Proj.symmetricAlgebraMapIso_hom,
    ← Proj.map_comp, ← Proj.map_comp]
  apply Proj.map_congr
  dsimp only [G]
  simp only [_root_.SymmetricAlgebra.gradedMap_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change l (w.equivFun.symm x) = g (x 0)
  rw [he, Module.Basis.coord_equivFun_symm]

set_option maxHeartbeats 850000 in
/-- The section of the projective bundle associated to a quotient killing
the second basis vector is given by evaluation at zero in the first chart. -/
private theorem symmetricQuotient_firstChart {Y : Scheme.{u}} {F : QuasicoherentSheaf Y}
    (K : InvertibleSheaf Y) (q : F ⟶ invertibleQuasicoherent K) [Epi q.hom]
    (U : Y.AffineZariskiSite)
    (w : Module.Basis (Fin 2) Γ(Y, U.toOpens) Γ(F.obj, U.toOpens))
    (hk : Scheme.Modules.Hom.app q.hom U.toOpens (w 1) = 0) :
    let T := Γ(Y, U.toOpens)
    let P := ((gradedSymmetricAlgebra Y).obj (invertibleQuasicoherent K)).obj
    let A := ((gradedSymmetricAlgebra Y).obj F).obj
    letI := isIso_relativeProjToBase_invertible K
    U.property.fromSpec ≫ inv P.relativeProjToBase ≫ (symmetricRelativeProjClosedImmersion q).val =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : T))) ≫ projectiveLine.polynomialChartι T 0 ≫
        (symmetricBasisProjIso F U w).inv ≫ A.relativeProjCover.f U := by
  intro T P A
  have hP : IsIso P.relativeProjToBase := isIso_relativeProjToBase_invertible K
  let n := Proj.toSpecCoeff (P.gradedSectionsGrading U.toOpens)
  have h : IsIso (n ≫ U.property.isoSpec.inv) :=
    (P.isPullback_relativeProjCover U).isIso_fst_of_isIso
  have hn : IsIso n := IsIso.of_isIso_comp_right n U.property.isoSpec.inv
  let l := ((Scheme.Modules.sectionsFunctor U.toOpens).map q.hom).hom
  have hl : Function.Surjective l :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (X := Y) q.hom U.toOpens U.property
  let G := _root_.SymmetricAlgebra.gradedMap T l
  have hG := HomogeneousIdeal.irrelevant_le_map_of_surjective G
    (by simpa only [G, Function.Surjective, _root_.SymmetricAlgebra.gradedMap_apply] using
      _root_.SymmetricAlgebra.map_surjective T l hl)
  obtain ⟨h₁, hchart⟩ := symmetricRelativeProjClosedImmersion_chart q U
  let M := CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra Y).map q).hom U.toOpens
  let d := symmetricBasisProjIso F U w
  let z := Spec.map (CommRingCat.ofHom (evalRingHom (0 : T)))
  have hm : Proj.map M h₁ ≫ d.hom = n ≫ z ≫ projectiveLine.polynomialChartι T 0 := by
    change Proj.map M h₁ ≫ (symmetricSectionsProjIso F U.property).hom ≫
      (Proj.symmetricAlgebraMapIso T w.equivFun.symm).hom = _
    rw [← Category.assoc, symmetricSectionsProjIso_hom_map F U.property q h₁ hG,
      Category.assoc, proj_quotient_first w l hl hk hG, ← Category.assoc,
      symmetricSectionsProjIso_over]
  have hbase : n ≫ U.property.fromSpec = P.relativeProjCover.f U ≫ P.relativeProjToBase :=
    (P.relativeProjCover_f_relativeProjToBase U).symm
  rw [← cancel_epi n, ← Category.assoc n, hbase, Category.assoc,
    IsIso.hom_inv_id_assoc, hchart]
  rw [← Category.assoc n z, ← Category.assoc _ (projectiveLine.polynomialChartι T 0),
    Category.assoc n z, ← hm, Category.assoc, Iso.hom_inv_id_assoc]

variable {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
  (o : ThreefoldRationalPoint p)

set_option quotPrecheck false
set_option maxHeartbeats 700000

local notation "B" => threefoldBlownUpBase o
local notation "E" => threefoldExceptional o
local notation "j" => threefoldExceptionalι o
local notation "Q" => threefoldAmbientDual o
set_option backward.isDefEq.respectTransparency false

/-- The actual ambient dual restricted to the exceptional divisor. -/
abbrev threefoldAmbientExceptionalDual := (QuasicoherentSheaf.pullback j).obj Q

/-- The basis of the ambient dual, pulled back to the exceptional divisor. -/
def threefoldAmbientExceptionalDualIsoFree :
    threefoldAmbientExceptionalDual o ≅ QuasicoherentSheaf.free E (ULift.{u} (Fin 2)) :=
  (QuasicoherentSheaf.pullback j).mapIso (threefoldAmbientDualIsoFree o) ≪≫
    ObjectProperty.isoMk _
      (eqToIso (QuasicoherentSheaf.pullback_obj_obj j (QuasicoherentSheaf.free B (ULift.{u} (Fin 2)))) ≪≫
        (Scheme.Modules.pullback j).mapIso (eqToIso (QuasicoherentSheaf.free_obj B (ULift.{u} (Fin 2)))) ≪≫
        SheafOfModules.pullbackObjFreeIso (j).toRingCatSheafHom (ULift.{u} (Fin 2)) ≪≫
        eqToIso (QuasicoherentSheaf.free_obj E (ULift.{u} (Fin 2))).symm)

local notation "Qe" => threefoldAmbientExceptionalDual o

/-- Projectivizing the restricted ambient dual maps to the ambient
projective bundle by the relative Proj base-change morphism. -/
def threefoldAmbientExceptionalProjectiveι :
    ((gradedSymmetricAlgebra E).obj Qe).obj.relativeProj ⟶ threefoldAmbientProjective o :=
  (relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j Q)).hom ≫
    relativeProjMapOfAffine ((gradedSymmetricAlgebra B).obj Q) j

theorem threefoldAmbientExceptionalProjectiveι_cartesian :
    IsPullback (threefoldAmbientExceptionalProjectiveι o)
      ((gradedSymmetricAlgebra E).obj Qe).obj.relativeProjToBase
      (threefoldAmbientProjectiveToBase o) j := by
  let e := relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j Q)
  refine (isPullback_relativeProjMapOfAffine ((gradedSymmetricAlgebra B).obj Q) j).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · exact (Category.comp_id _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact relativeProjIsoOfGradedIso_over (gradedSymmetricAlgebraPullbackIso j Q)

instance : IsClosedImmersion (threefoldAmbientExceptionalProjectiveι o) :=
  MorphismProperty.of_isPullback (threefoldAmbientExceptionalProjectiveι_cartesian o).flip
    (show IsClosedImmersion j from inferInstance)

variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
  (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

/-- The signed quotient of the actual restricted ambient dual, expressed in
the pullback of its fixed free basis by the sections σ₂ and −σ₁. -/
def threefoldAmbientCenterRow : Qe ⟶ invertibleQuasicoherent L :=
  (threefoldAmbientExceptionalDualIsoFree o).hom ≫
    projectiveLineSectionRow L (threefoldCenterCoordinates o (L := L) σ₁ σ₂)

include hσ in
theorem threefoldAmbientCenterRow_epi : Epi (threefoldAmbientCenterRow o (L := L) σ₁ σ₂).hom := by
  let r := projectiveLineSectionRow L (threefoldCenterCoordinates o (L := L) σ₁ σ₂)
  let e := threefoldAmbientExceptionalDualIsoFree o
  have hr : Epi r.hom := projectiveLineSectionRow_epi L _ (threefoldCenterCoordinates_cover o (L := L) σ₁ σ₂ hσ)
  have he : IsIso e.hom.hom :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
  change Epi (e.hom.hom ≫ r.hom)
  infer_instance

/-- The center immersion in the ambient projective coordinates, constructed
by projectivizing its quotient of the actual restricted ambient dual. -/
def threefoldAmbientSourceCenterι : E ⟶ threefoldAmbientProjective o := by
  let P := ((gradedSymmetricAlgebra E).obj (invertibleQuasicoherent L)).obj
  let q := threefoldAmbientCenterRow o (L := L) σ₁ σ₂
  have hq : Epi q.hom := threefoldAmbientCenterRow_epi o (L := L) σ₁ σ₂ hσ
  have hp : IsIso P.relativeProjToBase := isIso_relativeProjToBase_invertible L
  exact inv P.relativeProjToBase ≫ (symmetricRelativeProjClosedImmersion q).val ≫
    threefoldAmbientExceptionalProjectiveι o

instance : IsClosedImmersion (threefoldAmbientSourceCenterι o (L := L) σ₁ σ₂ hσ) := by
  have hq := threefoldAmbientCenterRow_epi o (L := L) σ₁ σ₂ hσ
  have hp := isIso_relativeProjToBase_invertible L
  have hi := (symmetricRelativeProjClosedImmersion (threefoldAmbientCenterRow o (L := L) σ₁ σ₂)).property.1
  unfold threefoldAmbientSourceCenterι
  infer_instance

/-- The ambient ideal of the source center defined by the signed quotient. -/
abbrev threefoldAmbientSourceCenterIdeal := (threefoldAmbientSourceCenterι o (L := L) σ₁ σ₂ hσ).ker

open Polynomial HomogeneousLocalization

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem threefoldAmbientSourceCenterι_over :
    threefoldAmbientSourceCenterι o (L := L) σ₁ σ₂ hσ ≫ threefoldAmbientProjectiveToBase o = j := by
  have hq := threefoldAmbientCenterRow_epi o (L := L) σ₁ σ₂ hσ
  have hp := isIso_relativeProjToBase_invertible L
  have hr := (symmetricRelativeProjClosedImmersion (threefoldAmbientCenterRow o (L := L) σ₁ σ₂)).property.2
  unfold threefoldAmbientSourceCenterι
  rw [Category.assoc, Category.assoc, (threefoldAmbientExceptionalProjectiveι_cartesian o).w,
    ← Category.assoc _ _ (j), hr, IsIso.inv_hom_id_assoc]


/-- The restriction of the signed section to the adapted affine chart
is precisely the zero section after reduction along the exceptional divisor. -/
theorem threefoldAmbientSourceCenterι_firstChart (U : (B).AffineZariskiSite)
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (j) U).toOpens)
      Γ((Qe).obj, (affinePreimageChart (j) U).toOpens))
    (hw : ∀ l, w l = pullbackQuasicoherentSection (j) Q (v l))
    (hk : Scheme.Modules.Hom.app (threefoldAmbientCenterRow o σ₁ σ₂).hom
      (affinePreimageChart (j) U).toOpens (w 1) = 0) :
    let T := Γ(E, (affinePreimageChart (j) U).toOpens)
    (affinePreimageChart (j) U).property.fromSpec ≫ threefoldAmbientSourceCenterι o σ₁ σ₂ hσ =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : T))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom ((j).app U.toOpens).hom)) ≫
          projectiveLine.polynomialChartι Γ(B, U.toOpens) 0 ≫ threefoldAmbientProjectiveChart o U v := by
  intro T
  have hq := threefoldAmbientCenterRow_epi o σ₁ σ₂ hσ
  have h := symmetricQuotient_firstChart L (threefoldAmbientCenterRow o σ₁ σ₂)
    (affinePreimageChart (j) U) w hk
  unfold threefoldAmbientSourceCenterι
  rw [← Category.assoc _ (symmetricRelativeProjClosedImmersion _).val,
    ← Category.assoc _ (_ ≫ _), h]
  simp only [threefoldAmbientExceptionalProjectiveι, threefoldAmbientProjectiveChart, Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom (evalRingHom (0 : T))) ≫ ·)
    (symmetricBasisProjIso_affinePullback_polynomialChart (j) Q U v w hw 0)

/-- Over a Cartier chart the first polynomial chart cuts out the actual
source center by the ideal of the regular pair `(t,X)`. The opposite chart
lies entirely in its complement. -/
theorem threefoldAmbientSourceCenterIdeal_charts (U : (B).AffineZariskiSite)
    (t : Γ(B, U.toOpens)) (ht : (threefoldExceptionalIdeal o).ideal ⟨U.toOpens, U.property⟩ = Ideal.span {t})
    (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ((Q).obj, U.toOpens))
    (w : Module.Basis (Fin 2) Γ(E, (affinePreimageChart (j) U).toOpens)
      Γ((Qe).obj, (affinePreimageChart (j) U).toOpens))
    (hw : ∀ l, w l = pullbackQuasicoherentSection (j) Q (v l))
    (hk : Scheme.Modules.Hom.app (threefoldAmbientCenterRow o σ₁ σ₂).hom
      (affinePreimageChart (j) U).toOpens (w 1) = 0) :
    let R := Γ(B, U.toOpens)
    let θ := fun i ↦ projectiveLine.polynomialChartι R i ≫ threefoldAmbientProjectiveChart o U v
    let I := threefoldAmbientSourceCenterIdeal o σ₁ σ₂ hσ
    I.comap (θ 0) = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span ({C t, Polynomial.X} : Set R[X])).map (Scheme.ΓSpecIso (.of R[X])).inv.hom) ∧
      I.comap (θ 1) = ⊤ := by
  intro R θ I
  let U' := affinePreimageChart (j) U
  let T := Γ(E, U'.toOpens)
  let φ := ((j).app U.toOpens).hom
  let ψ := (evalRingHom (0 : T)).comp (Polynomial.mapRingHom φ)
  let z := Spec.map (CommRingCat.ofHom ψ)
  let γ := threefoldAmbientSourceCenterι o σ₁ σ₂ hσ
  let α := threefoldAmbientProjectiveChart o U v
  let π := threefoldAmbientProjectiveToBase o
  have hz : U'.property.fromSpec ≫ γ = z ≫ θ 0 := by
    dsimp only [z, ψ]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact threefoldAmbientSourceCenterι_firstChart o σ₁ σ₂ hσ U v w hw hk
  have hbase (l : Fin 2) (y : E) (hy : γ y ∈ Set.range (θ l)) :
      y ∈ Set.range U'.property.fromSpec := by
    rw [U'.property.range_fromSpec]
    change (j) y ∈ U.toOpens
    rw [← threefoldAmbientSourceCenterι_over o σ₁ σ₂ hσ, Scheme.Hom.comp_apply]
    change π (γ y) ∈ U.toOpens
    obtain ⟨x, hx⟩ := hy
    rw [← hx]
    change (α ≫ π) (projectiveLine.polynomialChartι R l x) ∈ U.toOpens
    rw [(threefoldAmbientProjectiveChart_cartesian o U v).w, Scheme.Hom.comp_apply]
    exact U.property.range_fromSpec.le ⟨_, rfl⟩
  have hpb : IsPullback z U'.property.fromSpec (θ 0) γ := by
    apply IsOpenImmersion.isPullback _ _ _ _ hz
    apply le_antisymm
    · exact fun y hy ↦ hbase 0 y hy
    · rintro y ⟨x, rfl⟩
      exact ⟨z x, congrArg (fun (f : Spec T ⟶ threefoldAmbientProjective o) ↦ f x) hz.symm⟩
  have hker : RingHom.ker φ = Ideal.span {t} :=
    ((threefoldExceptionalIdeal o).ker_subschemeι_app ⟨U.toOpens, U.property⟩).trans ht
  constructor
  · change γ.ker.comap (θ 0) = _
    rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ hpb, Scheme.Hom.ker_Spec_map,
      CommRingCat.hom_ofHom, ker_polynomial_reduce_eval_zero φ hker]
  · apply (Scheme.IdealSheafData.comap_eq_top_iff I (θ 1)).mpr
    apply le_antisymm le_top
    intro x _
    change θ 1 x ∉ (γ.ker.support : Set _)
    rw [Scheme.Hom.support_ker, γ.isClosedEmbedding.isClosed_range.closure_eq]
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := hbase 1 y ⟨x, hy.symm⟩
    have hx : θ 0 (z a) = θ 1 x :=
      (congrArg (fun (f : Spec T ⟶ threefoldAmbientProjective o) ↦ f a) hz.symm).trans hy
    have hm : projectiveLine.polynomialChartι R 0 (z a) ∈
        Set.range (projectiveLine.polynomialChartι R 1) :=
      ⟨x, (α.isOpenEmbedding.injective hx).symm⟩
    apply (projectiveLine.polynomialChartι_mem_range_iff R 0 (z a)).mp hm
    change ψ Polynomial.X ∈ a.asIdeal
    simp [ψ]

end

end DKInequality