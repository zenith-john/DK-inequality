module

public import DKInequality.ThreefoldGraph
public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The two smooth plane charts on the blowup of the origin in an affine plane. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry Polynomial reesAlgebra
open scoped nonZeroDivisors

public section
namespace DKInequality

noncomputable section
universe u

variable (k : Type u) [Field k]

/-- Polynomial coordinates for the affine plane, abbreviated as an iterated polynomial ring. -/
def planePolynomialEquiv : MvPolynomial (Fin 2) k ≃ₐ[k] k[X][X] :=
  (MvPolynomial.finSuccEquiv k 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))

theorem planePolynomialEquiv_X_zero :
    planePolynomialEquiv k (MvPolynomial.X 0) = Polynomial.X := by
  rw [planePolynomialEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact Polynomial.map_X _

theorem planePolynomialEquiv_X_one :
    planePolynomialEquiv k (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change planePolynomialEquiv k (MvPolynomial.X (Fin.succ (0 : Fin 1))) = _
  rw [planePolynomialEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

/-- Evaluation at the origin of the plane. -/
def planeOriginEval : k[X][X] →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))).comp (planePolynomialEquiv k).symm.toAlgHom

theorem planeOriginEval_ker :
    RingHom.ker (planeOriginEval k).toRingHom = elementaryCenter (X : k[X]) := by
  let A := MvPolynomial (Fin 2) k
  let ev : A →ₐ[k] k := MvPolynomial.aeval (fun _ => 0)
  have hcomp : MvPolynomial.aeval (fun _ : Fin 2 => (0 : A)) =
      (Algebra.ofId k A).comp ev := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    simp [ev]
  have h : Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) =
      RingHom.ker ev.toRingHom := by
    have h' := MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := k) (Set.univ : Set (Fin 2))
    simp only [Set.image_univ, Set.compl_univ, Set.mem_empty_iff_false, ite_false] at h'
    rw [hcomp] at h'
    exact h'.trans (RingHom.ker_comp_of_injective ev.toRingHom (MvPolynomial.C_injective _ _))
  change RingHom.ker (ev.toRingHom.comp (planePolynomialEquiv k).symm.toRingEquiv.toRingHom) = _
  rw [← RingHom.comap_ker, ← h]
  change (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → A))).comap
    (planePolynomialEquiv k).toRingEquiv.symm.toRingHom = _
  refine (Ideal.comap_symm (planePolynomialEquiv k).toRingEquiv).trans ?_
  rw [elementaryCenter, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext p
  change (∃ i : Fin 2, planePolynomialEquiv k (MvPolynomial.X i) = p) ↔ _
  simp [Fin.exists_fin_two, planePolynomialEquiv_X_zero, planePolynomialEquiv_X_one, eq_comm]

/-- The origin as a rational point of the affine plane. -/
def planeOrigin : Spec (.of k) ⟶ Spec (.of k[X][X]) :=
  Spec.map (CommRingCat.ofHom (planeOriginEval k).toRingHom)

theorem planeOrigin_section :
    planeOrigin k ≫ Spec.algebraMap k k[X][X] = 𝟙 _ := by
  rw [planeOrigin, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (planeOriginEval k).toRingHom.comp (algebraMap k k[X][X]) = RingHom.id k :=
    RingHom.ext (planeOriginEval k).commutes
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

instance : IsClosedImmersion (planeOrigin k) := by
  unfold planeOrigin
  exact IsClosedImmersion.spec_of_surjective _
    (fun a => ⟨algebraMap k k[X][X] a, (planeOriginEval k).commutes a⟩)

theorem planeOrigin_ker :
    (planeOrigin k).ker = Scheme.IdealSheafData.ofIdealTop
      ((elementaryCenter (X : k[X])).map (Scheme.ΓSpecIso (.of k[X][X])).inv.hom) := by
  rw [planeOrigin, Scheme.Hom.ker_Spec_map]
  exact congrArg (fun I : Ideal k[X][X] =>
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of k[X][X])).inv.hom))
    (planeOriginEval_ker k)

/-- Every rational point of the affine plane can be translated to the origin
by an automorphism over the field. -/
theorem exists_planeOrigin_translation
    (r : Spec (.of k) ⟶ Spec (.of k[X][X]))
    (hr : r ≫ Spec.algebraMap k k[X][X] = 𝟙 _) :
    ∃ e : Spec (.of k[X][X]) ≅ Spec (.of k[X][X]),
      e.hom ≫ Spec.algebraMap k k[X][X] = Spec.algebraMap k k[X][X] ∧
      r ≫ e.hom = planeOrigin k := by
  obtain ⟨f, hf⟩ := Spec.homEquiv.symm.surjective r
  change Spec.map f = r at hf
  have hbase : CommRingCat.ofHom (algebraMap k k[X][X]) ≫ f = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf, Spec.map_id]
    exact hr
  let a : k[X][X] →ₐ[k] k :=
    { f.hom with commutes' := fun x => ConcreteCategory.congr_hom hbase x }
  let A := MvPolynomial (Fin 2) k
  let q := planePolynomialEquiv k
  let v (i : Fin 2) := a (q (MvPolynomial.X i))
  let φ : A →ₐ[k] A := MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (v i))
  let ψ : A →ₐ[k] A := MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
  have hφ (i : Fin 2) : φ (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (v i) :=
    MvPolynomial.aeval_X _ _
  have hψ (i : Fin 2) : ψ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (v i) :=
    MvPolynomial.aeval_X _ _
  let t : A ≃ₐ[k] A := AlgEquiv.ofAlgHom φ ψ
    (MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, hψ, map_add, hφ]
      change (MvPolynomial.X i - MvPolynomial.C (v i)) +
        φ (algebraMap k A (v i)) = MvPolynomial.X i
      rw [AlgHom.commutes]
      exact sub_add_cancel _ _)
    (MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, hφ, map_sub, hψ]
      change (MvPolynomial.X i + MvPolynomial.C (v i)) -
        ψ (algebraMap k A (v i)) = MvPolynomial.X i
      rw [AlgHom.commutes]
      exact add_sub_cancel_right _ _)
  let T := q.symm.trans (t.trans q)
  let e := Scheme.Spec.mapIso T.toRingEquiv.toCommRingCatIso.op
  refine ⟨e, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom T.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k[X][X])) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : k →+* k[X][X] => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext T.commutes)
  · change r ≫ Spec.map (CommRingCat.ofHom T.toRingEquiv.toRingHom) = _
    rw [← hf, ← Spec.map_comp, planeOrigin]
    congr 1
    apply CommRingCat.hom_ext
    change a.toRingHom.comp T.toRingEquiv.toRingHom = (planeOriginEval k).toRingHom
    have h : (a.comp q.toAlgHom).comp φ = MvPolynomial.aeval (fun _ : Fin 2 => (0 : k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, hφ, map_sub, MvPolynomial.aeval_X]
      change v i - (a.comp q.toAlgHom) (algebraMap k A (v i)) = 0
      rw [AlgHom.commutes]
      exact sub_self _
    apply RingHom.ext
    intro p
    change ((a.comp q.toAlgHom).comp φ) (q.symm p) =
      (MvPolynomial.aeval (fun _ : Fin 2 => (0 : k))) (q.symm p)
    rw [h]

/-- Scalars on the node presentation of the plane blowup chart. -/
@[expose, instance_reducible] def planeNodeAlgebra : Algebra k (NodeAlgebra k[X] (X : k[X])) :=
  ((algebraMap k[X] (NodeAlgebra k[X] (X : k[X]))).comp (algebraMap k k[X])).toAlgebra

attribute [local instance] planeNodeAlgebra

local instance planeNodeScalarTower : IsScalarTower k k[X] (NodeAlgebra k[X] (X : k[X])) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The node chart of the plane blowup is the polynomial ring in the two node coordinates. -/
def planeNodeEquiv : NodeAlgebra k[X] (X : k[X]) ≃ₐ[k] MvPolynomial (Fin 2) k := by
  let A := NodeAlgebra k[X] (X : k[X])
  let B := MvPolynomial (Fin 2) k
  let ψ : k[X] →ₐ[k] B := Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1)
  letI : Algebra k[X] B := ψ.toRingHom.toAlgebra
  letI : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  let f : A →ₐ[k[X]] B := NodeAlgebra.lift X (MvPolynomial.X 0) (MvPolynomial.X 1)
    (Polynomial.aeval_X _).symm
  let g₀ : B →ₐ[k] A := MvPolynomial.aeval (NodeAlgebra.coord (X : k[X]))
  have hg₀ : g₀.comp ψ = IsScalarTower.toAlgHom k k[X] A := by
    apply Polynomial.algHom_ext
    change g₀ (ψ X) = algebraMap k[X] A X
    rw [show ψ X = MvPolynomial.X 0 * MvPolynomial.X 1 from Polynomial.aeval_X _,
      map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact NodeAlgebra.coord_zero_mul_coord_one (X : k[X])
  let g : B →ₐ[k[X]] A :=
    { g₀.toRingHom with commutes' := fun p => AlgHom.congr_fun hg₀ p }
  have hfg : (f.comp g).restrictScalars k = AlgHom.id k B := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (g₀ (MvPolynomial.X i)) = MvPolynomial.X i
    rw [MvPolynomial.aeval_X]
    dsimp only [f]
    rw [NodeAlgebra.lift_coord]
    fin_cases i <;> rfl
  have hgf : g.comp f = AlgHom.id k[X] A := by
    apply NodeAlgebra.hom_ext
    · change g₀ (f (NodeAlgebra.coord (X : k[X]) 0)) = NodeAlgebra.coord (X : k[X]) 0
      dsimp only [f]
      rw [NodeAlgebra.lift_coord_zero]
      exact MvPolynomial.aeval_X _ _
    · change g₀ (f (NodeAlgebra.coord (X : k[X]) 1)) = NodeAlgebra.coord (X : k[X]) 1
      dsimp only [f]
      rw [NodeAlgebra.lift_coord_one]
      exact MvPolynomial.aeval_X _ _
  exact (AlgEquiv.ofAlgHom f g
    (AlgHom.ext fun p => AlgHom.congr_fun hfg p) hgf).restrictScalars k

@[simp]
theorem planeNodeEquiv_symm_X (i : Fin 2) :
    (planeNodeEquiv k).symm (MvPolynomial.X i) = NodeAlgebra.coord (X : k[X]) i :=
  MvPolynomial.aeval_X _ _

private theorem smoothSpec_of_polynomialEquiv {A : Type u} [CommRing A] [Algebra k A]
    (e : A ≃ₐ[k] MvPolynomial (Fin 2) k) :
    SmoothOfRelativeDimension 2 (Spec.algebraMap k A) := by
  have h := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k (Fin 2)
  rw [Nat.card_fin] at h
  have : Algebra.IsStandardSmoothOfRelativeDimension 2 k A := .of_algEquiv 2 e.symm
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr inferInstance)

/-- The exceptional point blowup over the affine plane, as a projective Rees spectrum. -/
abbrev planeOriginBlowup : Scheme.{u} :=
  Proj (grade (elementaryCenter (X : k[X])))

/-- The structure morphism of the plane origin blowup over the ground field. -/
def planeOriginBlowupToField : planeOriginBlowup k ⟶ Spec (.of k) :=
  Proj.toSpecCoeff (grade (elementaryCenter (X : k[X]))) ≫ Spec.algebraMap k k[X][X]

private theorem planeX_regular : (X : k[X]) ∈ k[X]⁰ :=
  mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero

/-- The blowup of the affine plane at the origin is a smooth surface. -/
theorem planeOriginBlowup_smooth : SmoothOfRelativeDimension 2 (planeOriginBlowupToField k) := by
  let Xι := elementaryGraphXChartι (X : k[X]) (planeX_regular k)
  let Tι := elementaryGraphTChartι (X : k[X]) (planeX_regular k)
  let 𝒰 : (planeOriginBlowup k).OpenCover :=
    .mkOfCovers Bool
      (fun b => if b then Spec (.of k[X][X]) else Spec (.of (NodeAlgebra k[X] (X : k[X]))))
      (fun | true => Tι | false => Xι)
      (fun z => by
        have hz : z ∈ Xι.opensRange ⊔ Tι.opensRange := by
          rw [elementaryGraphCharts_cover]
          trivial
        rcases TopologicalSpace.Opens.mem_sup.mp hz with hx | ht
        · exact ⟨false, hx⟩
        · exact ⟨true, ht⟩)
      (fun | true => inferInstanceAs (IsOpenImmersion Tι)
           | false => inferInstanceAs (IsOpenImmersion Xι))
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 2)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2))
  refine IsZariskiLocalAtSource.of_openCover 𝒰 ?_
  rintro (_ | _)
  · change SmoothOfRelativeDimension 2 (Xι ≫ planeOriginBlowupToField k)
    rw [planeOriginBlowupToField, elementaryGraphXChartι_toSpecCoeff_assoc, Spec.algebraMap,
      ← Spec.map_comp]
    have h : (Polynomial.aeval (NodeAlgebra.coord (X : k[X]) 0)).toRingHom.comp
        (algebraMap k k[X][X]) = algebraMap k (NodeAlgebra k[X] (X : k[X])) :=
      RingHom.ext fun a => ((Polynomial.aeval (NodeAlgebra.coord (X : k[X]) 0)).restrictScalars k).commutes a
    rw [← CommRingCat.ofHom_comp, h]
    exact smoothSpec_of_polynomialEquiv k (planeNodeEquiv k)
  · change SmoothOfRelativeDimension 2 (Tι ≫ planeOriginBlowupToField k)
    rw [planeOriginBlowupToField, elementaryGraphTChartι_toSpecCoeff_assoc, Spec.algebraMap,
      ← Spec.map_comp]
    have h : (Polynomial.aeval (C (X : k[X]) * X)).toRingHom.comp
        (algebraMap k k[X][X]) = algebraMap k k[X][X] :=
      RingHom.ext fun a =>
        ((Polynomial.aeval (C (X : k[X]) * X)).restrictScalars k).commutes a
    rw [← CommRingCat.ofHom_comp, h]
    exact smoothSpec_of_polynomialEquiv k (planePolynomialEquiv k).symm

/-- The projective Rees construction agrees with the ideal-sheaf blowup
of an affine scheme. Both directions come from the blowup universal property. -/
theorem exists_affineReesBlowupIso {R : Type u} [CommRing R] (I : Ideal R) :
    let J := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)
    ∃ e : Proj (grade I) ≅ J.blowup,
      e.hom ≫ J.blowupToBase = Proj.toSpecCoeff (grade I) := by
  dsimp only
  let J := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  let p := Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom
  have hp : (J.comap p).IsEffectiveCartier := isEffectiveCartier_comap_toSpecZero_reesAlgebra I
  have hq : (J.comap J.blowupToBase).IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase
  let a := J.blowupLift p hp
  let b := projReesAlgebraLift I J.blowupToBase hq
  have ha : a ≫ J.blowupToBase = p := J.blowupLift_blowupToBase p hp
  have hb : b ≫ p = J.blowupToBase := projReesAlgebraLift_toSpecZero _ hq
  have hab : (a ≫ b) ≫ p = p := by rw [Category.assoc, hb, ha]
  have hba : (b ≫ a) ≫ J.blowupToBase = J.blowupToBase := by rw [Category.assoc, ha, hb]
  have hab' : a ≫ b = 𝟙 _ := by
    apply projReesAlgebra_hom_ext
    · rw [Category.assoc]
      change (a ≫ b) ≫ p = 𝟙 _ ≫ p
      rw [hab, Category.id_comp]
    · change (J.comap ((a ≫ b) ≫ p)).IsEffectiveCartier
      rwa [hab]
  have hba' : b ≫ a = 𝟙 _ :=
    J.blowup_hom_ext (hba.trans (Category.id_comp _).symm) (hba.symm ▸ hq)
  exact ⟨⟨a, b, hab', hba'⟩, ha.trans (toSpecCoeff_reesAlgebra I).symm⟩

/-- Blowing up the actual ideal sheaf of the origin gives a smooth surface over the field. -/
theorem planeOriginIdealBlowup_smooth :
    SmoothOfRelativeDimension 2 ((planeOrigin k).ker.blowupToBase ≫ Spec.algebraMap k k[X][X]) := by
  rw [planeOrigin_ker]
  let J := Scheme.IdealSheafData.ofIdealTop
    ((elementaryCenter (X : k[X])).map (Scheme.ΓSpecIso (.of k[X][X])).inv.hom)
  obtain ⟨e, he⟩ := exists_affineReesBlowupIso (elementaryCenter (X : k[X]))
  have h : e.inv ≫ planeOriginBlowupToField k = J.blowupToBase ≫ Spec.algebraMap k k[X][X] := by
    rw [planeOriginBlowupToField, ← he, Category.assoc e.hom, Iso.inv_hom_id_assoc]
  change SmoothOfRelativeDimension 2 (J.blowupToBase ≫ Spec.algebraMap k k[X][X])
  rw [← h]
  have := planeOriginBlowup_smooth k
  change SmoothOfRelativeDimension (0 + 2) _
  infer_instance

/-- A smooth pullback of the plane origin ideal has smooth blowup. This gives the
local model both for a surface point and for a curve of codimension two. -/
theorem planeOriginIdealBlowup_baseChange_smooth {X : Scheme.{u}}
    (g : X ⟶ Spec (.of k[X][X])) (d : ℕ) [SmoothOfRelativeDimension d g] :
    SmoothOfRelativeDimension (d + 2)
      (((planeOrigin k).ker.comap g).blowupToBase ≫ g ≫ Spec.algebraMap k k[X][X]) := by
  have : Smooth g := SmoothOfRelativeDimension.smooth d g
  let P := (planeOrigin k).ker
  let c := P.blowupMap g
  have : SmoothOfRelativeDimension d c :=
    MorphismProperty.of_isPullback (P.isPullback_blowupMap_of_flat g) inferInstance
  have := planeOriginIdealBlowup_smooth k
  have hc : SmoothOfRelativeDimension (d + 2)
      (c ≫ P.blowupToBase ≫ Spec.algebraMap k k[X][X]) := inferInstance
  rw [← Category.assoc, P.blowupMap_blowupToBase g, Category.assoc] at hc
  exact hc

/-- In the local model `(x,t)` of the elementary transform, a smooth coordinate map
to the plane sends the origin ideal to the actual blowup ideal. -/
theorem elementaryCenter_blowup_smooth_of_chart {R : Type u} [CommRing R]
    (φ : k[X][X] →+* R[X]) (t : R) (hX : φ X = X) (ht : φ (C X) = C t) (d : ℕ)
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom φ))] :
    SmoothOfRelativeDimension (d + 2)
      ((Scheme.IdealSheafData.ofIdealTop ((elementaryCenter t).map
        (Scheme.ΓSpecIso (.of R[X])).inv.hom)).blowupToBase ≫
        Spec.map (CommRingCat.ofHom φ) ≫ Spec.algebraMap k k[X][X]) := by
  have h := planeOriginIdealBlowup_baseChange_smooth k (Spec.map (CommRingCat.ofHom φ)) d
  rw [planeOrigin_ker, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv] at h
  have hmap : (elementaryCenter (X : k[X])).map (CommRingCat.ofHom φ).hom = elementaryCenter t := by
    change (elementaryCenter (X : k[X])).map φ = elementaryCenter t
    rw [elementaryCenter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hX, ht,
      elementaryCenter]
  rwa [hmap] at h

end
end DKInequality
