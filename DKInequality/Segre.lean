module

public import DKInequality.ProjectiveCoordinateCharts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The Segre embedding of polynomial projective spaces over a ring. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open MvPolynomial
open scoped TensorProduct

public section
namespace DKInequality.Segre

noncomputable section
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {ι κ : Type u}

local notation "A[" i "]" => polynomialProjectiveChartRing R i

/-- The coordinate ring of the rectangle given by the two coordinate charts. -/
abbrev chartRing (i : ι) (j : κ) := A[i] ⊗[R] A[j]

/-- The coefficient of the Segre coordinate `(x,y)` on the rectangle `(i,j)`. -/
def chartCoordinate (i : ι) (j : κ) (z : ι × κ) : chartRing R i j :=
  polynomialProjectiveRatio R i z.1 ⊗ₜ[R] polynomialProjectiveRatio R j z.2

@[simp]
theorem chartCoordinate_pivot (i : ι) (j : κ) : chartCoordinate R i j (i, j) = 1 := by
  simp only [chartCoordinate, polynomialProjectiveRatio_self]
  rfl

/-- Evaluate the homogeneous polynomial coordinates of the ambient projective
space at the normalized Segre coordinates. -/
def chartCoordinateMap (i : ι) (j : κ) : MvPolynomial (ι × κ) R →ₐ[R] chartRing R i j :=
  aeval (chartCoordinate R i j)

/-- The Segre coordinates contain the generators from each factor's chart, and
therefore generate the tensor product of the two chart rings. -/
theorem chartCoordinateMap_surjective (i : ι) (j : κ) :
    Function.Surjective (chartCoordinateMap R i j) := by
  let e := chartCoordinateMap R i j
  have hl (p : MvPolynomial ι R) :
      e (rename (fun z => (z, j)) p) =
        aeval (polynomialProjectiveRatio R i) p ⊗ₜ[R] (1 : A[j]) := by
    change (e.comp (rename (fun z => (z, j)))) p =
      (Algebra.TensorProduct.includeLeft.comp (aeval (polynomialProjectiveRatio R i))) p
    congr 1
    apply MvPolynomial.algHom_ext
    intro z
    simp [e, chartCoordinateMap, chartCoordinate]
  have hr (p : MvPolynomial κ R) :
      e (rename (fun z => (i, z)) p) =
        (1 : A[i]) ⊗ₜ[R] aeval (polynomialProjectiveRatio R j) p := by
    change (e.comp (rename (fun z => (i, z)))) p =
      (Algebra.TensorProduct.includeRight.comp (aeval (polynomialProjectiveRatio R j))) p
    congr 1
    apply MvPolynomial.algHom_ext
    intro z
    simp [e, chartCoordinateMap, chartCoordinate]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨p, hp⟩ := polynomialProjectiveRatio_surjective R i a
    obtain ⟨q, hq⟩ := polynomialProjectiveRatio_surjective R j b
    refine ⟨rename (fun z => (z, j)) p * rename (fun z => (i, z)) q, ?_⟩
    change e (_ * _) = _
    rw [map_mul, hl, hr, hp, hq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨p, rfl⟩ := h₁
    obtain ⟨q, rfl⟩ := h₂
    exact ⟨p + q, map_add e _ _⟩

local notation "𝒫[" α "]" => MvPolynomial.homogeneousSubmodule α R

theorem chartCoordinateMap_pivot_isUnit (i : ι) (j : κ) :
    IsUnit (chartCoordinateMap R i j (MvPolynomial.X (i, j))) := by
  simp [chartCoordinateMap]

private theorem chartCoordinateMap_irrelevant (i : ι) (j : κ) :
    (HomogeneousIdeal.irrelevant 𝒫[ι × κ]).toIdeal.map (chartCoordinateMap R i j).toRingHom = ⊤ :=
  map_irrelevant_eq_top_of_unit_coordinate R _ (i, j) (chartCoordinateMap_pivot_isUnit R i j)

/-- The localized coordinate map of the Segre morphism on a rectangle. -/
def chartAwayMap (i : ι) (j : κ) :
    polynomialProjectiveChartRing R (i, j) →+* chartRing R i j :=
  Away.lift 𝒫[ι × κ] (chartCoordinateMap R i j).toRingHom (chartCoordinateMap_pivot_isUnit R i j)

theorem chartAwayMap_surjective (i : ι) (j : κ) : Function.Surjective (chartAwayMap R i j) := by
  let h := chartAwayMap R i j
  let q := aeval (R := R) (polynomialProjectiveRatio R (i, j))
  have ha : chartCoordinateMap R i j (MvPolynomial.X (i, j)) = 1 := by
    simp [chartCoordinateMap]
  have hunit : (chartCoordinateMap_pivot_isUnit R i j).unit = 1 :=
    Units.ext ((chartCoordinateMap_pivot_isUnit R i j).unit_spec.trans ha)
  have hcomp : h.comp q.toRingHom = (chartCoordinateMap R i j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      let a : 𝒫[ι × κ] 0 := (algebraMap R (𝒫[ι × κ] 0)) r
      change h (q (C r)) =
        chartCoordinateMap R i j (C r)
      rw [aeval_C]
      rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
      exact Away.lift_algebraMap _ _ a
    · intro z
      change h (q (MvPolynomial.X z)) = chartCoordinateMap R i j (MvPolynomial.X z)
      rw [show q (MvPolynomial.X z) = polynomialProjectiveRatio R (i, j) z from aeval_X _ _]
      dsimp only [h, chartAwayMap, polynomialProjectiveRatio]
      rw [Away.lift_mk, hunit]
      simp
  have hh : Function.Surjective (h.comp q.toRingHom) := by
    rw [hcomp]
    exact chartCoordinateMap_surjective R i j
  exact Function.Surjective.of_comp hh

/-- The Segre map on the rectangle, into the affine chart of its pivot. -/
def chartMap (i : ι) (j : κ) :
    Spec (.of (chartRing R i j)) ⟶ Spec (.of (polynomialProjectiveChartRing R (i, j))) :=
  Spec.map (CommRingCat.ofHom (chartAwayMap R i j))

instance (i : ι) (j : κ) : IsClosedImmersion (chartMap R i j) :=
  IsClosedImmersion.spec_of_surjective _ (chartAwayMap_surjective R i j)

/-- The local Segre map, written as homogeneous coordinates. -/
theorem chartMap_fromCoordinates (i : ι) (j : κ) :
    Proj.fromOfGlobalSections 𝒫[ι × κ]
      ((Scheme.ΓSpecIso (.of (chartRing R i j))).inv.hom.comp (chartCoordinateMap R i j).toRingHom)
      (by rw [← Ideal.map_map, chartCoordinateMap_irrelevant, Ideal.map_top]) =
      chartMap R i j ≫ polynomialProjectiveChartι R (i, j) :=
  Proj.fromOfGlobalSections_Spec_eq_awayLift _ (chartCoordinateMap_irrelevant R i j) one_pos
    (projectiveCoordinate_mem_one R (i, j)) (chartCoordinateMap_pivot_isUnit R i j)

variable (ι κ)

/-- The product of polynomial projective spaces over the common coefficient ring. -/
abbrev product : Scheme.{u} :=
  pullback (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ])

variable {ι κ}

def rectangle (i : ι) (j : κ) :
    pullback (Spec.algebraMap R A[i]) (Spec.algebraMap R A[j]) ⟶ product R ι κ :=
  pullback.map _ _ _ _ (polynomialProjectiveChartι R i) (polynomialProjectiveChartι R j)
    (𝟙 _) (by rw [Category.comp_id, polynomialProjectiveChartι_over])
    (by rw [Category.comp_id, polynomialProjectiveChartι_over])

instance (i : ι) (j : κ) : IsOpenImmersion (rectangle R i j) := by
  unfold rectangle
  infer_instance

/-- The rectangle with coordinate pivots `(i,j)` is an open subscheme of the product. -/
def chartIntoProduct (i : ι) (j : κ) :
    Spec (.of (chartRing R i j)) ⟶ product R ι κ :=
  (pullbackSpecIso R A[i] A[j]).inv ≫ rectangle R i j

instance (i : ι) (j : κ) : IsOpenImmersion (chartIntoProduct R i j) := by
  unfold chartIntoProduct
  infer_instance

@[reassoc]
theorem chartIntoProduct_fst (i : ι) (j : κ) :
    chartIntoProduct R i j ≫ pullback.fst (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ]) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        polynomialProjectiveChartι R i := by
  rw [chartIntoProduct, Category.assoc, rectangle, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]

@[reassoc]
theorem chartIntoProduct_snd (i : ι) (j : κ) :
    chartIntoProduct R i j ≫ pullback.snd (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ]) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)).toRingHom) ≫
        polynomialProjectiveChartι R j := by
  rw [chartIntoProduct, Category.assoc, rectangle, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

theorem chartIntoProduct_range (i : ι) (j : κ) :
    (chartIntoProduct R i j).opensRange =
      pullback.fst (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ]) ⁻¹ᵁ
        Proj.basicOpen 𝒫[ι] (MvPolynomial.X i) ⊓
      pullback.snd (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ]) ⁻¹ᵁ
        Proj.basicOpen 𝒫[κ] (MvPolynomial.X j) := by
  change ((pullbackSpecIso R A[i] A[j]).inv ≫ rectangle R i j).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, rectangle, Scheme.Pullback.range_map]
  simp only [← Scheme.Hom.coe_opensRange, polynomialProjectiveChartι, Proj.opensRange_awayι]
  rfl

/-- The coordinate rectangles cover the product. -/
def productCover : (product R ι κ).OpenCover :=
  .mkOfCovers (ι × κ) (fun z => Spec (.of (chartRing R z.1 z.2)))
    (fun z => chartIntoProduct R z.1 z.2) (fun x => by
      obtain ⟨i, hi⟩ : ∃ i : ι, pullback.fst (Proj.toSpecCoeff 𝒫[ι])
          (Proj.toSpecCoeff 𝒫[κ]) x ∈ Proj.basicOpen 𝒫[ι] (MvPolynomial.X i) :=
        TopologicalSpace.Opens.mem_iSup.mp
          ((polynomialProjectiveChart_cover R).ge (TopologicalSpace.Opens.mem_top _))
      obtain ⟨j, hj⟩ : ∃ j : κ, pullback.snd (Proj.toSpecCoeff 𝒫[ι])
          (Proj.toSpecCoeff 𝒫[κ]) x ∈ Proj.basicOpen 𝒫[κ] (MvPolynomial.X j) :=
        TopologicalSpace.Opens.mem_iSup.mp
          ((polynomialProjectiveChart_cover R).ge (TopologicalSpace.Opens.mem_top _))
      have hx : x ∈ (chartIntoProduct R i j).opensRange := by
        rw [chartIntoProduct_range]
        exact ⟨hi, hj⟩
      exact ⟨(i, j), hx⟩) inferInstance

private def leftChartMap (i : ι) (j : κ) :
    Spec (.of (chartRing R i j)) ⟶ Spec (.of A[i]) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

private def rightChartMap (i : ι) (j : κ) :
    Spec (.of (chartRing R i j)) ⟶ Spec (.of A[j]) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)).toRingHom)

private def pulledCoordinates {W : Scheme.{u}} {i : ι} {j : κ}
    (a : W ⟶ Spec (.of (chartRing R i j))) :
    MvPolynomial (ι × κ) R →+* Γ(W, ⊤) :=
  a.appTop.hom.comp ((Scheme.ΓSpecIso _).inv.hom.comp (chartCoordinateMap R i j).toRingHom)

private theorem specMap_appTop_ofRingElement {A B : CommRingCat.{u}} (f : A ⟶ B) (x : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x) = (Scheme.ΓSpecIso B).inv (f x) := by
  simpa only [CommRingCat.comp_apply] using
    congrArg (fun e : A ⟶ Γ(Spec B, ⊤) => e x) (Scheme.ΓSpecIso_inv_naturality f).symm

private theorem pulledCoordinates_X {W : Scheme.{u}} {i : ι} {j : κ}
    (a : W ⟶ Spec (.of (chartRing R i j))) (z : ι × κ) :
    pulledCoordinates R a (MvPolynomial.X z) =
      (a ≫ leftChartMap R i j).appTop
          (polynomialProjectiveChartCoordinates R i (MvPolynomial.X z.1)) *
        (a ≫ rightChartMap R i j).appTop
          (polynomialProjectiveChartCoordinates R j (MvPolynomial.X z.2)) := by
  simp only [pulledCoordinates, polynomialProjectiveChartCoordinates_X, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, chartCoordinateMap, aeval_X,
    chartCoordinate, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, leftChartMap, rightChartMap]
  rw [specMap_appTop_ofRingElement (B := .of (chartRing R i j))
      (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)]
  erw [specMap_appTop_ofRingElement (A := .of A[j]) (B := .of (chartRing R i j))
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := R) (A := A[i]) (B := A[j])).toRingHom) (polynomialProjectiveRatio R j z.2)]
  rw [← map_mul (Scheme.Hom.appTop a).hom, ← map_mul (Scheme.ΓSpecIso _).inv.hom]
  congr 2
  simp [Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.tmul_mul_tmul]

private theorem pulledCoordinates_C {W : Scheme.{u}} {i : ι} {j : κ}
    (a : W ⟶ Spec (.of (chartRing R i j))) (r : R) :
    pulledCoordinates R a (MvPolynomial.C r) =
      (a ≫ chartIntoProduct R i j ≫ pullback.fst (Proj.toSpecCoeff 𝒫[ι])
        (Proj.toSpecCoeff 𝒫[κ]) ≫ Proj.toSpecCoeff 𝒫[ι]).appTop
          ((Scheme.ΓSpecIso (.of R)).inv r) := by
  rw [chartIntoProduct_fst_assoc, polynomialProjectiveChartι_over]
  simp only [pulledCoordinates, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, chartCoordinateMap, aeval_C, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, Spec.algebraMap]
  rw [specMap_appTop_ofRingElement (CommRingCat.ofHom (algebraMap R A[i])),
    specMap_appTop_ofRingElement (B := .of (chartRing R i j))
      (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)]
  rfl

private theorem pulledCoordinates_irrelevant {W : Scheme.{u}} {i : ι} {j : κ}
    (a : W ⟶ Spec (.of (chartRing R i j))) :
    (HomogeneousIdeal.irrelevant 𝒫[ι × κ]).toIdeal.map (pulledCoordinates R a) = ⊤ := by
  simp only [pulledCoordinates, ← Ideal.map_map, chartCoordinateMap_irrelevant, Ideal.map_top]

private theorem pulledCoordinates_toProj {W : Scheme.{u}} {i : ι} {j : κ}
    (a : W ⟶ Spec (.of (chartRing R i j))) :
    Proj.fromOfGlobalSections 𝒫[ι × κ] (pulledCoordinates R a)
      (pulledCoordinates_irrelevant R a) =
        a ≫ chartMap R i j ≫ polynomialProjectiveChartι R (i, j) := by
  unfold pulledCoordinates
  rw [← Proj.fromOfGlobalSections_naturality 𝒫[ι × κ] _
      (by rw [← Ideal.map_map, chartCoordinateMap_irrelevant, Ideal.map_top]) a,
    chartMap_fromCoordinates]

private theorem chartMap_agrees {W : Scheme.{u}} {i i' : ι} {j j' : κ}
    (a : W ⟶ Spec (.of (chartRing R i j))) (b : W ⟶ Spec (.of (chartRing R i' j')))
    (h : a ≫ chartIntoProduct R i j = b ≫ chartIntoProduct R i' j') :
    a ≫ chartMap R i j ≫ polynomialProjectiveChartι R (i, j) =
      b ≫ chartMap R i' j' ≫ polynomialProjectiveChartι R (i', j') := by
  have hl : (a ≫ leftChartMap R i j) ≫ polynomialProjectiveChartι R i =
      (b ≫ leftChartMap R i' j') ≫ polynomialProjectiveChartι R i' := by
    simpa only [Category.assoc, chartIntoProduct_fst, leftChartMap] using
      congrArg (· ≫ pullback.fst (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ])) h
  have hr : (a ≫ rightChartMap R i j) ≫ polynomialProjectiveChartι R j =
      (b ≫ rightChartMap R i' j') ≫ polynomialProjectiveChartι R j' := by
    simpa only [Category.assoc, chartIntoProduct_snd, rightChartMap] using
      congrArg (· ≫ pullback.snd (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ])) h
  obtain ⟨cl, hcl⟩ := polynomialProjectiveChartCoordinates_rescale R _ _ hl
  obtain ⟨cr, hcr⟩ := polynomialProjectiveChartCoordinates_rescale R _ _ hr
  have hX (z : ι × κ) : pulledCoordinates R b (MvPolynomial.X z) =
      ((cl * cr : Γ(W, ⊤)ˣ) : Γ(W, ⊤)) * pulledCoordinates R a (MvPolynomial.X z) := by
    rw [pulledCoordinates_X, pulledCoordinates_X, hcl, hcr, Units.val_mul]
    ac_rfl
  have hC : (pulledCoordinates R b).comp MvPolynomial.C =
      (pulledCoordinates R a).comp MvPolynomial.C := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, pulledCoordinates_C, pulledCoordinates_C,
      ← Category.assoc b, ← Category.assoc a, h]
  rw [← pulledCoordinates_toProj, ← pulledCoordinates_toProj]
  apply (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling 𝒫[ι × κ]
    (pulledCoordinates R a) (pulledCoordinates R b) (cl * cr) ?_
    (pulledCoordinates_irrelevant R a)).symm
  intro n p hp
  calc
    pulledCoordinates R b p =
        MvPolynomial.eval₂ ((pulledCoordinates R b).comp MvPolynomial.C)
          (pulledCoordinates R b ∘ MvPolynomial.X) p := by
      rw [← MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eta]
    _ = ((cl * cr : Γ(W, ⊤)ˣ) : Γ(W, ⊤)) ^ n * pulledCoordinates R a p := by
      rw [hC, show pulledCoordinates R b ∘ MvPolynomial.X =
          fun z => ((cl * cr : Γ(W, ⊤)ˣ) : Γ(W, ⊤)) *
            (pulledCoordinates R a ∘ MvPolynomial.X) z from funext hX,
        ((mem_homogeneousSubmodule n p).mp hp).eval₂_const_mul,
        ← MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eta]

/-- The Segre morphism, obtained by gluing the rank-one coordinate maps. -/
def morphism : product R ι κ ⟶ polynomialProjective R (ι × κ) :=
  (productCover R (ι := ι) (κ := κ)).glueMorphisms
    (fun z => chartMap R z.1 z.2 ≫ polynomialProjectiveChartι R z) (fun _ _ =>
      chartMap_agrees R _ _ pullback.condition)

@[reassoc]
theorem chartIntoProduct_morphism (i : ι) (j : κ) :
    chartIntoProduct R i j ≫ morphism R =
      chartMap R i j ≫ polynomialProjectiveChartι R (i, j) :=
  (productCover R).ι_glueMorphisms _ _ (i, j)

private theorem chart_preimage (a i : ι) (b j : κ) :
    (chartIntoProduct R a b ≫ morphism R) ⁻¹ᵁ Proj.basicOpen 𝒫[ι × κ] (X (i, j)) =
      (chartIntoProduct R a b ≫ pullback.fst (Proj.toSpecCoeff 𝒫[ι])
        (Proj.toSpecCoeff 𝒫[κ])) ⁻¹ᵁ Proj.basicOpen 𝒫[ι] (X i) ⊓
      (chartIntoProduct R a b ≫ pullback.snd (Proj.toSpecCoeff 𝒫[ι])
        (Proj.toSpecCoeff 𝒫[κ])) ⁻¹ᵁ Proj.basicOpen 𝒫[κ] (X j) := by
  have hl := polynomialProjectiveChartCoordinates_irrelevant R a
  have hr := polynomialProjectiveChartCoordinates_irrelevant R b
  rw [chartIntoProduct_morphism, ← Category.id_comp (chartMap R a b ≫ _),
    ← pulledCoordinates_toProj, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
      one_pos (projectiveCoordinate_mem_one R (i, j)),
    pulledCoordinates_X, Scheme.basicOpen_mul,
    Category.id_comp, Category.id_comp, chartIntoProduct_fst, chartIntoProduct_snd,
    ← polynomialProjectiveChartι_fromCoordinates R a,
    ← polynomialProjectiveChartι_fromCoordinates R b,
    Proj.fromOfGlobalSections_naturality 𝒫[ι] _ hl,
    Proj.fromOfGlobalSections_naturality 𝒫[κ] _ hr,
    Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (projectiveCoordinate_mem_one R i),
    Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (projectiveCoordinate_mem_one R j)]
  rfl

/-- The inverse image of a Segre coordinate open is exactly its product rectangle. -/
theorem morphism_preimage_basicOpen (i : ι) (j : κ) :
    morphism R ⁻¹ᵁ Proj.basicOpen 𝒫[ι × κ] (X (i, j)) = (chartIntoProduct R i j).opensRange := by
  apply TopologicalSpace.Opens.ext
  ext x
  obtain ⟨⟨a, b⟩, y, rfl⟩ := (productCover R (ι := ι) (κ := κ)).exists_eq x
  change y ∈ chartIntoProduct R a b ⁻¹ᵁ (morphism R ⁻¹ᵁ
    Proj.basicOpen 𝒫[ι × κ] (X (i, j))) ↔
      y ∈ chartIntoProduct R a b ⁻¹ᵁ (chartIntoProduct R i j).opensRange
  rw [← Scheme.Hom.comp_preimage, chart_preimage, chartIntoProduct_range]
  rfl

/-- The Segre morphism is a closed immersion of schemes. -/
instance morphism_closedImmersion : IsClosedImmersion (morphism R (ι := ι) (κ := κ)) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ (polynomialProjectiveChart_cover R) ?_
  rintro ⟨i, j⟩
  let U := Proj.basicOpen 𝒫[ι × κ] (X (i, j))
  let V := (chartIntoProduct R i j).opensRange
  have hV : morphism R ⁻¹ᵁ U = V := morphism_preimage_basicOpen R i j
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ := hV) (P := @IsClosedImmersion)]
  let e := (chartIntoProduct R i j).isoOpensRange
  let d := Proj.basicOpenIsoSpec 𝒫[ι × κ] _ (projectiveCoordinate_mem_one R (i, j)) one_pos
  have he : e.hom ≫ (morphism R).resLE U V hV.ge ≫ d.hom = chartMap R i j := by
    rw [← cancel_mono (polynomialProjectiveChartι R (i, j))]
    change (e.hom ≫ (morphism R).resLE U V hV.ge ≫ d.hom) ≫ d.inv ≫ U.ι =
      chartMap R i j ≫ polynomialProjectiveChartι R (i, j)
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, chartIntoProduct_morphism]
  have hc : IsClosedImmersion (chartMap R i j) := inferInstance
  rw [← he, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] at hc
  exact hc

private theorem chartMap_over (i : ι) (j : κ) :
    chartMap R i j ≫ Spec.algebraMap R A[(i, j)] = Spec.algebraMap R (chartRing R i j) := by
  simp only [chartMap, Spec.algebraMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
    HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
  let a : 𝒫[ι × κ] 0 := (algebraMap R (𝒫[ι × κ] 0)) r
  have h := Away.lift_algebraMap (chartCoordinateMap R i j).toRingHom
    (chartCoordinateMap_pivot_isUnit R i j) a
  exact h.trans ((chartCoordinateMap R i j).commutes r)

/-- The Segre morphism commutes with the projections to the affine coefficient base. -/
theorem morphism_over :
    morphism R (ι := ι) (κ := κ) ≫ Proj.toSpecCoeff 𝒫[ι × κ] =
      pullback.fst (Proj.toSpecCoeff 𝒫[ι]) (Proj.toSpecCoeff 𝒫[κ]) ≫ Proj.toSpecCoeff 𝒫[ι] := by
  refine (productCover R).hom_ext _ _ fun ⟨i, j⟩ => ?_
  change chartIntoProduct R i j ≫ _ = chartIntoProduct R i j ≫ _
  rw [← Category.assoc, chartIntoProduct_morphism, Category.assoc,
    polynomialProjectiveChartι_over, chartMap_over, chartIntoProduct_fst_assoc,
    polynomialProjectiveChartι_over, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  rfl

end
end DKInequality.Segre
