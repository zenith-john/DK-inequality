module

public import DKInequality.FourfoldProjective
public import DKInequality.FourfoldPivot
public import DKInequality.SectionZeroLocusTrivialization
public import DKInequality.SectionTensorCoefficients
import Mathlib.Tactic.FinCases

/-! From the projective coordinate sections to affine pivot equations. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

@[expose] public section
noncomputable section

namespace DKInequality.ProjectiveFourfold

universe u
variable (k : Type u) [Field k]

def projectiveHomogeneousCoordinate (m : ℕ) (i : Fin (m + 1)) :
    projectiveGrading k m 1 :=
  ⟨SymmetricAlgebra.ι k (Fin (m + 1) → k) (Pi.basisFun k (Fin (m + 1)) i),
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (m + 1) → k) _⟩

/-- A standard coordinate open of the Proj used for the incidence schemes. -/
def projectiveChartAt (m : ℕ) (c : Fin (m + 1)) : (Proj (projectiveGrading k m)).affineOpens :=
  ⟨Proj.basicOpen (projectiveGrading k m) (projectiveHomogeneousCoordinate k m c).val,
    Proj.isAffineOpen_basicOpen _ _ (projectiveHomogeneousCoordinate k m c).property one_pos⟩

/-- The chart with zeroth homogeneous coordinate as denominator. -/
def firstProjectiveChart (m : ℕ) : (Proj (projectiveGrading k m)).affineOpens :=
  projectiveChartAt k m 0

/-- The degree-zero fraction of two degree-one homogeneous coordinates. -/
def homogeneousCoordinateRatio (m : ℕ) (g r : projectiveGrading k m 1) :
    Γ(Proj (projectiveGrading k m), Proj.basicOpen (projectiveGrading k m) g.val) :=
  Proj.awayToSection (projectiveGrading k m) g.val
    (HomogeneousLocalization.Away.mk (projectiveGrading k m) g.property 1 r.val
      (by simpa only [smul_eq_mul, mul_one] using r.property))

/-- The coordinate ratio with the chosen chart coordinate as denominator. -/
def projectiveCoordinateRatioAt (m : ℕ) (c : Fin (m + 1)) (i : Fin (m + 1)) :
    Γ(Proj (projectiveGrading k m), projectiveChartAt k m c) :=
  homogeneousCoordinateRatio k m (projectiveHomogeneousCoordinate k m c)
    (projectiveHomogeneousCoordinate k m i)

/-- The coordinate ratio with the zeroth coordinate as denominator. -/
def projectiveCoordinateRatio (m : ℕ) (i : Fin (m + 1)) :
    Γ(Proj (projectiveGrading k m), firstProjectiveChart k m) :=
  projectiveCoordinateRatioAt k m 0 i

theorem homogeneousCoordinateRatio_congr (m : ℕ) {g r g' r' : projectiveGrading k m 1}
    (hg : g = g') (hr : r = r') :
    (Proj (projectiveGrading k m)).presheaf.map
        (eqToHom (congrArg (fun z : projectiveGrading k m 1 ↦
          Proj.basicOpen (projectiveGrading k m) z.val) hg)).op
        (homogeneousCoordinateRatio k m g' r') =
      homogeneousCoordinateRatio k m g r := by
  subst g'
  subst r'
  simp

@[simp] theorem projectiveCoordinateRatio_zero (m : ℕ) : projectiveCoordinateRatio k m 0 = 1 := by
  let g := projectiveHomogeneousCoordinate k m 0
  change Proj.awayToSection (projectiveGrading k m) g.val
    (HomogeneousLocalization.Away.mk (projectiveGrading k m) g.property 1 g.val
      (by simpa only [smul_eq_mul, mul_one] using g.property)) = _
  have h : HomogeneousLocalization.Away.mk (projectiveGrading k m) g.property 1 g.val
      (by simpa only [smul_eq_mul, mul_one] using g.property) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
    have hd : (⟨g.val ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers g.val) =
        ⟨g.val, Submonoid.mem_powers _⟩ := Subtype.ext (pow_one _)
    rw [hd]
    exact Localization.mk_self ⟨g.val, Submonoid.mem_powers _⟩
  rw [h, map_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In the first standard trivialization of O(1), the coordinate of the i-th
global coordinate section is the degree-zero fraction xᵢ/x₀. -/
theorem projectiveCoordinate_onChart (m : ℕ) (c : Fin (m + 1)) (i : Fin (m + 1)) :
    let U := (projectiveChartAt k m c).val
    let g := projectiveHomogeneousCoordinate k m c
    let M := (projectiveOOne k m).obj
    M.presheaf.map U.leTop.op (M.unitHomEquivTop (projectiveCoordinate k m i)) =
      projectiveCoordinateRatioAt k m c i •
        Proj.twistingSheaf.chartGenerator 1 g.val g.property U le_rfl := by
  let U := (projectiveChartAt k m c).val
  let g := projectiveHomogeneousCoordinate k m c
  let r := projectiveHomogeneousCoordinate k m i
  change (Proj.twistingSheaf (projectiveGrading k m) 1).presheaf.map U.leTop.op
      ((projectiveOOne k m).obj.unitHomEquivTop (projectiveCoordinate k m i)) = _
  rw [projectiveCoordinate, Equiv.apply_symm_apply, Proj.res_toTwistingSheaf]
  exact Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 r g.property

theorem projectiveCoordinate_firstChart (m : ℕ) (i : Fin (m + 1)) :
    let U := (firstProjectiveChart k m).val
    let g := projectiveHomogeneousCoordinate k m 0
    let M := (projectiveOOne k m).obj
    M.presheaf.map U.leTop.op (M.unitHomEquivTop (projectiveCoordinate k m i)) =
      projectiveCoordinateRatio k m i •
        Proj.twistingSheaf.chartGenerator 1 g.val g.property U le_rfl :=
  projectiveCoordinate_onChart k m 0 i

section AffineZeroCharts

variable {T : Scheme.{u}} {J : Type*}

/-- In a dual frame, the ideal of a common zero scheme on an affine chart is
the ideal spanned by the coefficients of its sections. -/
theorem sectionFamily_ideal_eq_span (K : InvertibleSheaf T) (s : J → LineSection K)
    (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U)) :
    (⨆ i, sectionZeroIdeal K (s i)).ideal U =
      Ideal.span (Set.range fun i ↦ sectionCoefficient K (s i) U frame) := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup]
  congr 1
  funext i
  exact sectionZeroIdeal_ideal_eq_span_coefficient K (s i) U frame

/-- An actual affine open of the zero scheme is the spectrum of the quotient
by the local section coefficients, written in a specified ring chart. -/
def sectionFamily_affineChartIso {S : Type u} [CommRing S]
    (K : InvertibleSheaf T) (s : J → LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U))
    (e : Γ(T, U) ≃+* S) (v : J → S)
    (hcoeff : ∀ i, e (sectionCoefficient K (s i) U frame) = v i) :
    let I := ⨆ i, sectionZeroIdeal K (s i)
    (I.subschemeι ⁻¹ᵁ U.val).toScheme ≅ Spec (CommRingCat.of (S ⧸ Ideal.span (Set.range v))) := by
  let I := ⨆ i, sectionZeroIdeal K (s i)
  let W := I.subschemeι ⁻¹ᵁ U.val
  have hmap : (I.ideal U).map (e : Γ(T, U) →+* S) = Ideal.span (Set.range v) := by
    rw [sectionFamily_ideal_eq_span K s U frame, Ideal.map_span, ← Set.range_comp]
    exact congrArg (Ideal.span ∘ Set.range) (funext hcoeff)
  let q := Ideal.quotientEquiv (I.ideal U) (Ideal.span (Set.range v)) e hmap.symm
  have : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  have hrange : W.ι.opensRange = (I.subschemeCover.f U).opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.IdealSheafData.opensRange_subschemeCover_map]
  let z :=
    IsOpenImmersion.isoOfRangeEq W.ι (I.subschemeCover.f U) (congrArg SetLike.coe hrange)
  exact z ≪≫ Scheme.Spec.mapIso q.toCommRingCatIso.symm.op

set_option backward.isDefEq.respectTransparency false in
/-- The affine zero-locus comparison commutes with the map to the ambient
scheme. The quotient map is expressed in the prescribed ring coordinates. -/
theorem sectionFamily_affineChartIso_over_ambient {S : Type u} [CommRing S]
    (K : InvertibleSheaf T) (s : J → LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U))
    (e : Γ(T, U) ≃+* S) (v : J → S)
    (hcoeff : ∀ i, e (sectionCoefficient K (s i) U frame) = v i) :
    let I := ⨆ i, sectionZeroIdeal K (s i)
    (sectionFamily_affineChartIso K s U frame e v hcoeff).hom ≫
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (Ideal.span (Set.range v))).comp e.toRingHom)) ≫ U.property.fromSpec =
      (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι := by
  let I := ⨆ i, sectionZeroIdeal K (s i)
  let W := I.subschemeι ⁻¹ᵁ U.val
  let F := sectionFamily_affineChartIso K s U frame e v hcoeff
  have hr :
      F.hom ≫ Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (Ideal.span (Set.range v))).comp e.toRingHom)) =
      (IsOpenImmersion.isoOfRangeEq W.ι (I.subschemeCover.f U)
        (by rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
          Scheme.Opens.opensRange_ι, Scheme.IdealSheafData.opensRange_subschemeCover_map])).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) := by
    change (sectionFamily_affineChartIso K s U frame e v hcoeff).hom ≫ _ = _
    unfold sectionFamily_affineChartIso
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom]
    rw [Category.assoc]
    erw [← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    have hmap : (I.ideal U).map (e : Γ(T, U) →+* S) = Ideal.span (Set.range v) := by
      rw [sectionFamily_ideal_eq_span K s U frame, Ideal.map_span, ← Set.range_comp]
      exact congrArg (Ideal.span ∘ Set.range) (funext hcoeff)
    have h := Ideal.quotientEquiv_symm_mk (I.ideal U) (Ideal.span (Set.range v)) e hmap.symm (e r)
    rw [e.symm_apply_apply] at h
    exact h
  rw [← Category.assoc, hr, Category.assoc, ← Scheme.IdealSheafData.glueDataObjι_ι,
    ← Scheme.IdealSheafData.subschemeCover_map_subschemeι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

set_option backward.isDefEq.respectTransparency false in
theorem sectionFamily_affineChartIso_over_base {B : Scheme.{u}} {S : Type u} [CommRing S]
    (K : InvertibleSheaf T) (s : J → LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U))
    (e : Γ(T, U) ≃+* S) (v : J → S)
    (hcoeff : ∀ i, e (sectionCoefficient K (s i) U frame) = v i)
    (b : T ⟶ B) (V : B.affineOpens) (hV : U.val ≤ b ⁻¹ᵁ V.val) :
    let I := ⨆ i, sectionZeroIdeal K (s i)
    (sectionFamily_affineChartIso K s U frame e v hcoeff).hom ≫
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (Ideal.span (Set.range v))).comp (e.toRingHom.comp
            (b.appLE V.val U.val hV).hom))) ≫ V.property.fromSpec =
      (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι ≫ b := by
  dsimp only
  rw [← RingHom.comp_assoc, CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]
  have h := IsAffineOpen.SpecMap_appLE_fromSpec b V.property U.property hV
  change Spec.map (CommRingCat.ofHom (b.appLE V.val U.val hV).hom) ≫
    V.property.fromSpec = U.property.fromSpec ≫ b at h
  erw [h]
  simp only [← Category.assoc]
  exact congrArg (· ≫ b) ((Category.assoc _ _ _).trans
    (sectionFamily_affineChartIso_over_ambient K s U frame e v hcoeff))

set_option backward.isDefEq.respectTransparency false in
/-- A further equivalence of the quotient as an algebra over the affine
base preserves the structure map of the zero-locus chart. -/
def sectionFamily_affineChartIsoOverBase {B : Scheme.{u}} {S D : Type u}
    [CommRing S] [CommRing D]
    (K : InvertibleSheaf T) (s : J → LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U))
    (e : Γ(T, U) ≃+* S) (v : J → S)
    (hcoeff : ∀ i, e (sectionCoefficient K (s i) U frame) = v i)
    (b : T ⟶ B) (V : B.affineOpens) (hV : U.val ≤ b ⁻¹ᵁ V.val)
    [Algebra Γ(B, V) S] [Algebra Γ(B, V) D]
    (hbase : ∀ r : Γ(B, V), e (b.appLE V.val U.val hV r) = algebraMap Γ(B, V) S r)
    (d : (S ⧸ Ideal.span (Set.range v)) ≃ₐ[Γ(B, V)] D) :
    let I := ⨆ i, sectionZeroIdeal K (s i)
    { E : (I.subschemeι ⁻¹ᵁ U.val).toScheme ≅ Spec (CommRingCat.of D) //
      E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(B, V) D)) ≫ V.property.fromSpec =
        (I.subschemeι ⁻¹ᵁ U.val).ι ≫ I.subschemeι ≫ b } := by
  intro I
  let E := sectionFamily_affineChartIso K s U frame e v hcoeff
  let F := Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.symm.op
  refine ⟨E ≪≫ F, ?_⟩
  have h : F.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(B, V) D)) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span (Set.range v))).comp
        (e.toRingHom.comp (b.appLE V.val U.val hV).hom))) := by
    change Spec.map d.toRingEquiv.toCommRingCatIso.inv ≫ _ = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change d.symm (algebraMap Γ(B, V) D r) =
      Ideal.Quotient.mk (Ideal.span (Set.range v)) (e (b.appLE V.val U.val hV r))
    rw [d.symm.commutes, hbase]
    rfl
  change (E.hom ≫ F.hom) ≫ _ = _
  simp only [Category.assoc]
  rw [← Category.assoc F.hom, h]
  exact sectionFamily_affineChartIso_over_base K s U frame e v hcoeff b V hV

end AffineZeroCharts

section TensorCoordinates

variable {A : Scheme.{u}} (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}

set_option backward.isDefEq.respectTransparency false in
/-- On the product of a base trivialization with the first projective chart, an
incidence monomial has coefficient equal to the pulled-back base coefficient
times the projective coordinate ratio. -/
theorem incidenceMonomial_app_one_onChart (m : ℕ) (c : Fin (m + 1)) (s : LineSection L)
    (i : Fin (m + 1)) (V : A.Opens) (U : (projectiveSpaceProduct a m).Opens)
    (hV : U ≤ incidenceBaseProjection a m ⁻¹ᵁ V)
    (hP : U ≤ incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m c).val)
    (v : Γ(L.obj, V)) (r : Γ(A, V))
    (hs : s.app V (1 : Γ(A, V)) = r • v) :
    let b := incidenceBaseProjection a m
    let p := incidenceProjectiveProjection a m
    let C := (projectiveChartAt k m c).val
    let g := projectiveHomogeneousCoordinate k m c
    let x := b.pullbackSectionsLE L.obj V U hV v
    let y := p.pullbackSectionsLE (projectiveOOne k m).obj C U hP
      (Proj.twistingSheaf.chartGenerator 1 g.val g.property C le_rfl)
    let E := InvertibleSheaf.tensorProductObjIso
      ((InvertibleSheaf.pullback b).obj L)
      ((InvertibleSheaf.pullback p).obj (projectiveOOne k m))
    E.hom.app U ((incidenceMonomial a m s i).app U (1 : Γ(projectiveSpaceProduct a m, U))) =
      (b.appLE V U hV r * p.appLE C U hP (projectiveCoordinateRatioAt k m c i)) •
        Scheme.Modules.tmulRight ((InvertibleSheaf.pullback b).obj L).obj y x := by
  let b := incidenceBaseProjection a m
  let p := incidenceProjectiveProjection a m
  let C := (projectiveChartAt k m c).val
  let g := projectiveHomogeneousCoordinate k m c
  let t := projectiveCoordinate k m i
  have hp : t.app C (1 : Γ(Proj (projectiveGrading k m), C)) =
      projectiveCoordinateRatioAt k m c i •
        Proj.twistingSheaf.chartGenerator 1 g.val g.property C le_rfl := by
    rw [← LineSection.restrict_app_one t C]
    have h := projectiveCoordinate_onChart k m c i
    dsimp only at h
    rw [Scheme.Modules.unitHomEquivTop_apply] at h
    exact h
  dsimp only
  erw [incidenceMonomial, tensorLineSection_app_one]
  erw [pullbackLineSection_app_one_of_le b s V U hV,
    pullbackLineSection_app_one_of_le p t C U hP, hs, hp, map_smulₛₗ, map_smulₛₗ,
    Scheme.Modules.tmulRight_smul, map_smul, smul_smul, mul_comm]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem incidenceMonomial_app_one_of_trivialization (m : ℕ) (s : LineSection L)
    (i : Fin (m + 1)) (V : A.Opens) (U : (projectiveSpaceProduct a m).Opens)
    (hV : U ≤ incidenceBaseProjection a m ⁻¹ᵁ V)
    (hP : U ≤ incidenceProjectiveProjection a m ⁻¹ᵁ (firstProjectiveChart k m).val)
    (v : Γ(L.obj, V)) (r : Γ(A, V))
    (hs : s.app V (1 : Γ(A, V)) = r • v) :
    let b := incidenceBaseProjection a m
    let p := incidenceProjectiveProjection a m
    let C := (firstProjectiveChart k m).val
    let g := projectiveHomogeneousCoordinate k m 0
    let x := b.pullbackSectionsLE L.obj V U hV v
    let y := p.pullbackSectionsLE (projectiveOOne k m).obj C U hP
      (Proj.twistingSheaf.chartGenerator 1 g.val g.property C le_rfl)
    let E := InvertibleSheaf.tensorProductObjIso
      ((InvertibleSheaf.pullback b).obj L)
      ((InvertibleSheaf.pullback p).obj (projectiveOOne k m))
    E.hom.app U ((incidenceMonomial a m s i).app U (1 : Γ(projectiveSpaceProduct a m, U))) =
      (b.appLE V U hV r * p.appLE C U hP (projectiveCoordinateRatio k m i)) •
        Scheme.Modules.tmulRight ((InvertibleSheaf.pullback b).obj L).obj y x :=
  incidenceMonomial_app_one_onChart k a m 0 s i V U hV hP v r hs

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of a section is its local evaluation paired with the dual frame. -/
theorem sectionCoefficient_eq_pairing
    {T : Scheme.{u}} (K : InvertibleSheaf T) (s : LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U)) :
    let e : (InvertibleSheaf.dual K).obj ≅ (ihom K.obj).obj (𝟙_ T.Modules) :=
      eqToIso (InvertibleSheaf.dual_obj K)
    sectionCoefficient K s U frame =
      ((ihom.ev K.obj).app (𝟙_ T.Modules)).app U
        (Scheme.Modules.tmulRight K.obj (e.hom.app U (frame 1)) (s.app U (1 : Γ(T, U)))) := by
  intro e
  unfold sectionCoefficient
  erw [Scheme.Modules.dualHomUnitEquiv_symm_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  let z := e.hom.app U (frame 1)
  let D := (ihom K.obj).obj (𝟙_ T.Modules)
  let ev := (ihom.ev K.obj).app (𝟙_ T.Modules)
  change ev.app U ((s ▷ D).app U ((λ_ D).inv.app U z)) =
    ev.app U (Scheme.Modules.tmulRight K.obj z (s.app U (1 : Γ(T, U))))
  exact congrArg (ev.app U)
    ((congrArg ((s ▷ D).app U) (leftUnitor_inv_app_tmul z)).trans
      (whiskerRight_app_tmul s z (1 : Γ(T, U))))

/-- Local coefficients are linear in the evaluated section. -/
def sectionCoefficientLinear {T : Scheme.{u}} (K : InvertibleSheaf T) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U)) :
    Γ(K.obj, U) →ₗ[Γ(T, U)] Γ(T, U) :=
  let e : (InvertibleSheaf.dual K).obj ≅ (ihom K.obj).obj (𝟙_ T.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj K)
  let ev := (ihom.ev K.obj).app (𝟙_ T.Modules)
  (ev.val.app (.op U.val)).hom.comp (Scheme.Modules.tmulRight K.obj (e.hom.app U (frame 1)))

theorem sectionCoefficient_eq_linear {T : Scheme.{u}} (K : InvertibleSheaf T)
    (s : LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U)) :
    sectionCoefficient K s U frame =
      sectionCoefficientLinear K U frame (s.app U (1 : Γ(T, U))) :=
  sectionCoefficient_eq_pairing K s U frame

/-- Evaluation against a dual frame normalized on a generator reads off the
scalar multiplying that generator. -/
theorem sectionCoefficient_eq_of_app_one {T : Scheme.{u}} (K : InvertibleSheaf T)
    (s : LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U))
    (v : Γ(K.obj, U)) (r : Γ(T, U))
    (hv : sectionCoefficientLinear K U frame v = 1)
    (hs : s.app U (1 : Γ(T, U)) = r • v) :
    sectionCoefficient K s U frame = r := by
  rw [sectionCoefficient_eq_linear, hs, map_smul, hv]
  exact mul_one r

set_option backward.isDefEq.respectTransparency false in
theorem sectionCoefficient_sub {T : Scheme.{u}} (K : InvertibleSheaf T)
    (s t : LineSection K) (U : T.affineOpens)
    (frame : Γ(T, U) ≃ₗ[Γ(T, U)] Γ((InvertibleSheaf.dual K).obj, U)) :
    sectionCoefficient K (s - t) U frame =
      sectionCoefficient K s U frame - sectionCoefficient K t U frame := by
  rw [sectionCoefficient_eq_linear, sectionCoefficient_eq_linear, sectionCoefficient_eq_linear,
    Scheme.Modules.Hom.sub_app]
  change sectionCoefficientLinear K U frame
    (s.app U (1 : Γ(T, U)) - t.app U (1 : Γ(T, U))) = _
  exact map_sub _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual incidence monomial has the expected coefficient in a frame
normalized on the tensor of the chosen base and projective generators. -/
theorem incidenceMonomial_coefficient_onChart (m : ℕ) (c : Fin (m + 1)) (s : LineSection L)
    (i : Fin (m + 1)) (V : A.Opens) (U : (projectiveSpaceProduct a m).affineOpens)
    (hV : U.val ≤ incidenceBaseProjection a m ⁻¹ᵁ V)
    (hP : U.val ≤ incidenceProjectiveProjection a m ⁻¹ᵁ (projectiveChartAt k m c).val)
    (v : Γ(L.obj, V)) (r : Γ(A, V))
    (hs : s.app V (1 : Γ(A, V)) = r • v)
    (frame : Γ(projectiveSpaceProduct a m, U) ≃ₗ[Γ(projectiveSpaceProduct a m, U)]
      Γ((InvertibleSheaf.dual (incidenceLineBundle a L m)).obj, U)) :
    let b := incidenceBaseProjection a m
    let p := incidenceProjectiveProjection a m
    let C := (projectiveChartAt k m c).val
    let g := projectiveHomogeneousCoordinate k m c
    let x := b.pullbackSectionsLE L.obj V U.val hV v
    let y := p.pullbackSectionsLE (projectiveOOne k m).obj C U.val hP
      (Proj.twistingSheaf.chartGenerator 1 g.val g.property C le_rfl)
    let E := InvertibleSheaf.tensorProductObjIso
      ((InvertibleSheaf.pullback b).obj L)
      ((InvertibleSheaf.pullback p).obj (projectiveOOne k m))
    let w := E.inv.app U (Scheme.Modules.tmulRight ((InvertibleSheaf.pullback b).obj L).obj y x)
    sectionCoefficientLinear (incidenceLineBundle a L m) U frame w = 1 →
      sectionCoefficient (incidenceLineBundle a L m) (incidenceMonomial a m s i) U frame =
        b.appLE V U.val hV r * p.appLE C U.val hP (projectiveCoordinateRatioAt k m c i) := by
  intro b p C g x y E w hw
  apply sectionCoefficient_eq_of_app_one _ _ _ _ w _ hw
  have he := incidenceMonomial_app_one_onChart k a m c s i V U.val hV hP v r hs
  have h := congrArg (E.inv.app U) he
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id, Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.app_smul] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem incidenceMonomial_coefficient_of_trivialization (m : ℕ) (s : LineSection L)
    (i : Fin (m + 1)) (V : A.Opens) (U : (projectiveSpaceProduct a m).affineOpens)
    (hV : U.val ≤ incidenceBaseProjection a m ⁻¹ᵁ V)
    (hP : U.val ≤ incidenceProjectiveProjection a m ⁻¹ᵁ (firstProjectiveChart k m).val)
    (v : Γ(L.obj, V)) (r : Γ(A, V))
    (hs : s.app V (1 : Γ(A, V)) = r • v)
    (frame : Γ(projectiveSpaceProduct a m, U) ≃ₗ[Γ(projectiveSpaceProduct a m, U)]
      Γ((InvertibleSheaf.dual (incidenceLineBundle a L m)).obj, U)) :
    let b := incidenceBaseProjection a m
    let p := incidenceProjectiveProjection a m
    let C := (firstProjectiveChart k m).val
    let g := projectiveHomogeneousCoordinate k m 0
    let x := b.pullbackSectionsLE L.obj V U.val hV v
    let y := p.pullbackSectionsLE (projectiveOOne k m).obj C U.val hP
      (Proj.twistingSheaf.chartGenerator 1 g.val g.property C le_rfl)
    let E := InvertibleSheaf.tensorProductObjIso
      ((InvertibleSheaf.pullback b).obj L)
      ((InvertibleSheaf.pullback p).obj (projectiveOOne k m))
    let w := E.inv.app U (Scheme.Modules.tmulRight ((InvertibleSheaf.pullback b).obj L).obj y x)
    sectionCoefficientLinear (incidenceLineBundle a L m) U frame w = 1 →
      sectionCoefficient (incidenceLineBundle a L m) (incidenceMonomial a m s i) U frame =
        b.appLE V U.val hV r * p.appLE C U.val hP (projectiveCoordinateRatio k m i) :=
  incidenceMonomial_coefficient_onChart k a m 0 s i V U hV hP v r hs frame

end TensorCoordinates

section ImagePivot

open MvPolynomial

variable {A : Scheme.{u}} (a : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}

def imageIncidenceEquation (f : SectionMatrix L) (j : Fin 3) :
    LineSection (incidenceLineBundle a L 1) :=
  incidenceMonomial a 1 (f 1 j) 0 - incidenceMonomial a 1 (f 0 j) 1

variable {R : Type u} [CommRing R] (M : PivotMatrix R)

def PivotMatrix.imagePivotPolynomial : Fin 3 → MvPolynomial Unit R :=
  ![C M.lowerLeft - C (M.pivot : R) * X (),
    C M.lowerMiddle - C M.upperMiddle * X (),
    C M.lowerRight - C M.upperRight * X ()]

theorem PivotMatrix.imagePivotPolynomial_span :
    Ideal.span (Set.range M.imagePivotPolynomial) = M.imageGraphIdeal := by
  have hr : Set.range M.imagePivotPolynomial =
      ({M.imagePivotPolynomial 0, M.imagePivotPolynomial 1, M.imagePivotPolynomial 2} :
        Set (MvPolynomial Unit R)) := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Set.mem_range_self 0
      · exact Set.mem_range_self 1
      · exact Set.mem_range_self 2
  rw [hr]
  rfl

/-- In an affine chart with the first image-line coordinate normalized to one,
the three actual global incidence equations cut out precisely the determinantal
pivot locus once their coefficients have the displayed normalized forms. -/
def imageIncidenceAffinePivotIso (f : SectionMatrix L)
    (U : (projectiveSpaceProduct a 1).affineOpens)
    (frame : Γ(projectiveSpaceProduct a 1, U) ≃ₗ[Γ(projectiveSpaceProduct a 1, U)]
      Γ((InvertibleSheaf.dual (incidenceLineBundle a L 1)).obj, U))
    (e : Γ(projectiveSpaceProduct a 1, U) ≃+* MvPolynomial Unit R)
    (hcoeff : ∀ j, e (sectionCoefficient (incidenceLineBundle a L 1)
            (imageIncidenceEquation k a f j) U frame) = M.imagePivotPolynomial j) :
    ((imageIncidenceIdeal a f).subschemeι ⁻¹ᵁ U.val).toScheme ≅
      Spec (CommRingCat.of M.DeterminantalRing) := by
  let e₀ := sectionFamily_affineChartIso (incidenceLineBundle a L 1)
    (imageIncidenceEquation k a f) U frame e M.imagePivotPolynomial hcoeff
  let e₁ : Spec (CommRingCat.of (MvPolynomial Unit R ⧸
      Ideal.span (Set.range M.imagePivotPolynomial))) ≅ Spec (CommRingCat.of M.ImageGraphRing) :=
    Scheme.Spec.mapIso
      (Ideal.quotientEquivAlgOfEq R M.imagePivotPolynomial_span).toRingEquiv.toCommRingCatIso.symm.op
  exact e₀ ≪≫ e₁ ≪≫ M.imageGraphSchemeIso

end ImagePivot

end DKInequality.ProjectiveFourfold
