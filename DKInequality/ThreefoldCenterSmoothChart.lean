module

public import DKInequality.ThreefoldCenterRegular
public import TauCeti.RingTheory.Smooth.Fiber.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

/-! A smooth-chart criterion for the regular pair at the exceptional section. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Algebra TensorProduct RingTheory.Sequence Polynomial TauCeti.AlgebraicGeometry

public section

noncomputable section

namespace DKInequality

private theorem formallySmooth_fiber_of_quotient {k R T : Type*}
    [Field k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (p : Ideal R) [p.IsMaximal]
    (hp : Function.Bijective (algebraMap k p.ResidueField))
    [Algebra.FormallySmooth k (T ⧸ p.map (algebraMap R T))] :
    Algebra.FormallySmooth p.ResidueField (p.Fiber T) := by
  let e : (R ⧸ p) ≃ₐ[R] p.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R (R ⧸ p) p.ResidueField)
      (p.bijective_algebraMap_quotient_residueField)
  let d := Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : T ≃ₐ[R] T)
  let E := Algebra.TensorProduct.quotientTensorEquiv (R := R) R T R p
  let z := Algebra.TensorProduct.lid R T
  have hz : (p.map (algebraMap R (R ⊗[R] T))).map z.toRingHom =
      p.map (algebraMap R T) := by
    rw [Ideal.map_map]
    exact congrArg (fun f : R →+* T ↦ p.map f) z.toAlgHom.comp_algebraMap
  let w : p.Fiber T ≃ₐ[R] (T ⧸ p.map (algebraMap R T)) :=
    (d.trans E).trans (Ideal.quotientEquivAlg _ _ z hz.symm)
  have : Algebra.FormallySmooth k (p.Fiber T) :=
    Algebra.FormallySmooth.of_equiv (w.symm.restrictScalars k)
  have : Algebra.FormallyUnramified k p.ResidueField := Algebra.FormallyUnramified.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId k p.ResidueField) hp)
  exact Algebra.FormallySmooth.of_restrictScalars k p.ResidueField (p.Fiber T)

/-- A regular pair over a rational closed point with smooth quotient gives a
smooth morphism at that point. -/
theorem isSmoothAt_of_regularPair_rationalFiber {k R T : Type*}
    [Field k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] [IsNoetherianRing R] [IsNoetherianRing T]
    [Algebra.FinitePresentation R T]
    (p : Ideal R) (q : Ideal T) [p.IsMaximal] [q.IsPrime] [q.LiesOver p]
    (a b : R) (hp : p = Ideal.span {a, b})
    (hk : Function.Bijective (algebraMap k p.ResidueField))
    (hreg : IsWeaklyRegular T ([algebraMap R T a, algebraMap R T b] : List T))
    [Algebra.FormallySmooth k (T ⧸ p.map (algebraMap R T))] :
    Algebra.IsSmoothAt R q := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    flat_atPrime_of_regularPair p q a b hp hreg
  have hf : FormallySmooth p.ResidueField (p.Fiber T) := formallySmooth_fiber_of_quotient p hk
  let P := Localization.AtPrime p
  let Q := Localization.AtPrime q
  let F := p.ResidueField
  let : Algebra T (F ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  have : FormallySmooth F ((F ⊗[R] T) ⊗[T] Q) := .comp _ (F ⊗[R] T) _
  let e : (F ⊗[R] T) ⊗[T] Q ≃ₐ[T] Q ⊗[T] (T ⊗[R] F) :=
    (Algebra.TensorProduct.comm T (F ⊗[R] T) Q).trans
      (Algebra.TensorProduct.congr (.refl (R := T))
        { __ := Algebra.TensorProduct.comm R F T, commutes' _ := rfl })
  let e' : (F ⊗[R] T) ⊗[T] Q ≃ₐ[R] F ⊗[P] Q :=
    (e.restrictScalars R).trans
      ((Algebra.TensorProduct.cancelBaseChange R T T Q F).restrictScalars R) |>.trans
      ((Algebra.TensorProduct.comm R Q F).trans (Algebra.TensorProduct.equivOfCompatibleSMul ..))
  let e'' : (F ⊗[R] T) ⊗[T] Q ≃ₐ[F] F ⊗[P] Q :=
    { __ := e'
      commutes' r := by
        have h : e'.toAlgHom.comp (IsScalarTower.toAlgHom R F _) =
            IsScalarTower.toAlgHom R F _ := by ext
        exact congr($h r) }
  have : FormallySmooth F (F ⊗[P] Q) := .of_equiv e''
  exact Algebra.IsSmoothAt.of_flat_of_formallySmooth_residueField_tensor p q

variable {k T : Type*} [Field k] [CommRing T] [Algebra k T]

/-- The polynomial map taking the coordinates of the affine plane to the
given pair of regular functions. -/
@[expose]
def planePairMap (a b : T) : k[X][X] →ₐ[k] T :=
  (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then a else b)).comp
    (planePolynomialEquiv k).symm.toAlgHom

theorem planePairMap_X (a b : T) : planePairMap (k := k) a b X = a := by
  rw [← planePolynomialEquiv_X_zero k]
  simp [planePairMap]

theorem planePairMap_C_X (a b : T) : planePairMap (k := k) a b (C X) = b := by
  rw [← planePolynomialEquiv_X_one k]
  simp [planePairMap]

private theorem planeOrigin_residue_bijective :
    let p := RingHom.ker (planeOriginEval k).toRingHom
    letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _
      (fun r ↦ ⟨algebraMap k _ r, AlgHom.commutes _ _⟩)
    Function.Bijective (algebraMap k p.ResidueField) := by
  intro p
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun r ↦ ⟨algebraMap k _ r, AlgHom.commutes _ _⟩)
  have hsurj := p.algebraMap_residueField_surjective
  refine ⟨RingHom.injective _, fun r ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj r
  refine ⟨planeOriginEval k x, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (k[X][X]) p.ResidueField]
  rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  change planeOriginEval k (algebraMap k _ (planeOriginEval k x) - x) = 0
  rw [map_sub, AlgHom.commutes]
  simp

/-- At every prime containing the two equations, the plane coordinate map is
smooth if the regular-pair quotient is smooth over the ground field. -/
theorem planePairMap_isSmoothAt [Algebra.FiniteType k T]
    (a b : T) (hreg : IsWeaklyRegular T ([a, b] : List T))
    (q : Ideal T) [q.IsPrime] (hq : Ideal.span {a, b} ≤ q)
    [Algebra.FormallySmooth k (T ⧸ Ideal.span {a, b})] :
    letI : Algebra k[X][X] T := (planePairMap (k := k) a b).toRingHom.toAlgebra
    Algebra.IsSmoothAt k[X][X] q := by
  let R := k[X][X]
  let f := planePairMap (k := k) a b
  let : Algebra R T := f.toRingHom.toAlgebra
  have hmap (x : R) : algebraMap R T x = f x := rfl
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType k R T
  have : Algebra.FinitePresentation R T := (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  let p := RingHom.ker (planeOriginEval k).toRingHom
  have hmax : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun r ↦ ⟨algebraMap k _ r, AlgHom.commutes _ _⟩)
  have heq : p = Ideal.span {(X : R), C X} := by
    rw [show p = RingHom.ker (planeOriginEval k).toRingHom from rfl, planeOriginEval_ker]
    rfl
  have hm : p.map (algebraMap R T) = Ideal.span {a, b} := by
    rw [heq, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hmap, hmap,
      planePairMap_C_X, planePairMap_X]
  have hple : p ≤ q.comap (algebraMap R T) := (Ideal.map_le_iff_le_comap).mp (hm.trans_le hq)
  have hqproper : q.comap (algebraMap R T) ≠ ⊤ := Ideal.comap_ne_top _ (Ideal.IsPrime.ne_top inferInstance)
  have : q.LiesOver p := ⟨hmax.eq_of_le hqproper hple⟩
  have : Algebra.FormallySmooth k (T ⧸ p.map (algebraMap R T)) := hm ▸ inferInstance
  have hreg' : IsWeaklyRegular T
      ([algebraMap R T X, algebraMap R T (C X)] : List T) := by
    rw [hmap, hmap, planePairMap_C_X, planePairMap_X]
    exact hreg
  exact isSmoothAt_of_regularPair_rationalFiber p q X (C X) heq
    (planeOrigin_residue_bijective (k := k)) hreg'

universe u

variable {k : Type u} [Field k]
variable {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
variable {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
variable (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)

abbrev affineStructureMap {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
    (V : Z.Opens) : CommRingCat.of k ⟶ Γ(Z, V) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ V le_top

private theorem hom_comp_eq_on_scalars {R T : CommRingCat.{u}} (r : CommRingCat.of k ⟶ R)
    (t : CommRingCat.of k ⟶ T) (f : R ⟶ T) (h : r ≫ f = t) :
    letI := r.hom.toAlgebra
    letI := t.hom.toAlgebra
    ∀ z, f.hom (algebraMap k R z) = algebraMap k T z :=
  ConcreteCategory.congr_hom h

private theorem formallySmooth_quotient_of_surjective {R T : Type u}
    [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
    [Algebra.FormallySmooth k T] (f : R →+* T) (hf : Function.Surjective f)
    {J : Ideal R} (hJ : RingHom.ker f = J)
    (hc : ∀ z, f (algebraMap k R z) = algebraMap k T z) :
    Algebra.FormallySmooth k (R ⧸ J) := by
  let d := (Ideal.quotEquivOfEq hJ.symm).trans (f.quotientKerEquivOfSurjective hf)
  let d' : (R ⧸ J) ≃ₐ[k] T :=
    { __ := d
      commutes' z := by
        change f.quotientKerEquivOfSurjective hf
          (Ideal.quotEquivOfEq hJ.symm (Ideal.Quotient.mk _ (algebraMap k R z))) = _
        rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
        exact hc z }
  exact Algebra.FormallySmooth.of_equiv d'.symm

theorem threefoldIntermediateToField_smooth [SmoothOfRelativeDimension 2 p] :
    Smooth (threefoldIntermediateToField o) := by
  let g := threefoldBaseBlowupMap o ≫ p
  have hg := threefoldBaseBlowup_smooth o
  have : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  have hp := projectiveLine.smoothOfRelativeDimension k
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hp
  have : Smooth (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) :=
    SmoothOfRelativeDimension.smooth 1 _
  change Smooth (pullback.fst g (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫ g)
  infer_instance

/-- A smooth curve cut out locally by regular pairs in a smooth threefold. -/
structure SmoothCurveCenter {U E : Scheme.{u}} (s : U ⟶ Spec (.of k)) (j : E ⟶ U) : Prop where
  smooth : SmoothOfRelativeDimension 3 s
  center : Smooth (j ≫ s)
  regular : ∀ y : E, ∃ (V : U.affineOpens), j y ∈ V.val ∧
    ∃ a b : Γ(U, V), j.ker.ideal V = Ideal.span {a, b} ∧
      IsWeaklyRegular Γ(U, V) ([a, b] : List Γ(U, V))

theorem threefoldCenter_smoothCurveCenter [SmoothOfRelativeDimension 2 p] :
    SmoothCurveCenter (threefoldIntermediateToField o) (threefoldCenterι o σ₁ σ₂ hσ) := by
  let s := threefoldIntermediateToField o
  let j := threefoldCenterι o σ₁ σ₂ hσ
  have hs₃ : SmoothOfRelativeDimension 3 s := by
    let l := threefoldBaseBlowupMap o ≫ p
    have := threefoldBaseBlowup_smooth o
    have hP := projectiveLine.smoothOfRelativeDimension k
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hP
    change SmoothOfRelativeDimension (1 + 2)
      (pullback.fst l (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫ l)
    infer_instance
  have hj : j ≫ s = threefoldExceptionalToField o := by
    change j ≫ pullback.fst _ (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫
      threefoldBaseBlowupMap o ≫ p = _
    rw [← Category.assoc, threefoldCenterι_fst]
  have hE := threefoldExceptional_smooth o
  have hjSmooth : Smooth (j ≫ s) := hj.symm ▸
    SmoothOfRelativeDimension.smooth 1 _
  refine ⟨hs₃, hjSmooth, fun y ↦ ?_⟩
  obtain ⟨V, hy, a, b, _, hab, hreg⟩ := threefoldCenterIdeal_affine_regularPair o σ₁ σ₂ hσ y
  exact ⟨V, hy, a, b, hab, hreg⟩

theorem SmoothCurveCenter.exists_smoothAffinePair
    {U₀ E₀ : Scheme.{u}} {s₀ : U₀ ⟶ Spec (.of k)} {ι₀ : E₀ ⟶ U₀}
    [IsClosedImmersion ι₀] (H : SmoothCurveCenter s₀ ι₀)
    (y : E₀) :
    ∃ (V : (U₀).affineOpens)
      (hy : ι₀ y ∈ V.val)
      (a b : Γ(U₀, V)),
      (ι₀.ker).ideal V = Ideal.span {a, b} ∧
        letI := (affineStructureMap (s₀) V.val).hom.toAlgebra
        letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
        Algebra.IsSmoothAt k[X][X]
          (V.property.primeIdealOf ⟨ι₀ y, hy⟩).asIdeal := by
  let U := U₀
  let I := ι₀.ker
  let j := ι₀
  let s := s₀
  obtain ⟨V, hy, a, b, hab, hreg⟩ := H.regular y
  let W := j ⁻¹ᵁ V.val
  have hW : IsAffineOpen W := V.property.preimage j
  let R := Γ(U, V)
  let T := Γ(E₀, W)
  let r := affineStructureMap s V.val
  let t := affineStructureMap (j ≫ s) W
  let _ : Algebra k R := r.hom.toAlgebra
  let _ : Algebra k T := t.hom.toAlgebra
  have hs₃ : SmoothOfRelativeDimension 3 s := H.smooth
  have hs : Smooth s := SmoothOfRelativeDimension.smooth 3 s
  have hr : V.property.fromSpec ≫ s = Spec.map r := V.property.fromSpec_comp_eq_SpecMap s
  have : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  have hrSmooth : Smooth (Spec.map r) := hr ▸ inferInstanceAs (Smooth (V.property.fromSpec ≫ s))
  have hrFT : LocallyOfFiniteType (Spec.map r) := inferInstance
  have : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hrFT
  have hjSmooth : Smooth (j ≫ s) := H.center
  have ht : hW.fromSpec ≫ j ≫ s = Spec.map t := hW.fromSpec_comp_eq_SpecMap (j ≫ s)
  have : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  have htSmooth : Smooth (Spec.map t) := ht ▸ inferInstanceAs (Smooth (hW.fromSpec ≫ j ≫ s))
  have htRing : t.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp htSmooth
  have : Algebra.Smooth k T := htRing
  let f := (j.app V.val).hom
  have hf : Function.Surjective f := j.app_surjective V.val V.property
  have hfker : RingHom.ker f = Ideal.span {a, b} :=
    (Scheme.Hom.ker_apply j V).symm.trans hab
  have hft : r ≫ j.app V.val = t := by
    dsimp [r, t, affineStructureMap]
    rw [Category.assoc, j.app_eq_appLE (U := V.val)]
    exact congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
      (Scheme.Hom.appLE_comp_appLE j s ⊤ V.val W le_top le_rfl)
  have hc (z : k) : f (algebraMap k R z) = algebraMap k T z :=
    hom_comp_eq_on_scalars r t (j.app V.val) hft z
  have : Algebra.FormallySmooth k (R ⧸ Ideal.span {a, b}) :=
    formallySmooth_quotient_of_surjective f hf hfker hc
  let q := V.property.primeIdealOf ⟨j y, hy⟩
  have hq : Ideal.span {a, b} ≤ q.asIdeal := by
    have hmem : j y ∈ I.support := j.range_subset_ker_support ⟨y, rfl⟩
    have hZ := (I.mem_support_iff_of_mem hy).mp hmem
    change j y ∈ (U₀).zeroLocus (U := V.val) (I.ideal V : Set Γ(U₀, V)) at hZ
    change I.ideal V = Ideal.span {a, b} at hab
    simpa [hab, Scheme.mem_zeroLocus_iff,
      V.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨j y, hy⟩, q, IsConcreteLE.le_iff] using hZ
  exact ⟨V, hy, a, b, hab, planePairMap_isSmoothAt a b hreg q.asIdeal hq⟩

/-- An affine chart of the actual center has two defining functions whose
associated map to the plane is smooth at the given center point. -/
theorem threefoldCenterIdeal_exists_smoothAffinePair [SmoothOfRelativeDimension 2 p]
    (y : threefoldExceptional o) :
    ∃ (V : (threefoldIntermediate o).affineOpens)
      (hy : threefoldCenterι o σ₁ σ₂ hσ y ∈ V.val)
      (a b : Γ(threefoldIntermediate o, V)),
      (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V = Ideal.span {a, b} ∧
        letI := (affineStructureMap (threefoldIntermediateToField o) V.val).hom.toAlgebra
        letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
        Algebra.IsSmoothAt k[X][X]
          (V.property.primeIdealOf ⟨threefoldCenterι o σ₁ σ₂ hσ y, hy⟩).asIdeal := by
  exact (threefoldCenter_smoothCurveCenter o σ₁ σ₂ hσ).exists_smoothAffinePair y

end DKInequality
