module

import DKInequality
public meta import DKInequality.Checker

/-! Independent reference statements for the dimension and obstruction results.
These checks run in the default build and in `lake test`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry DKInequality

set_option autoImplicit false

section Category

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] [HasShift C ℤ] [HasShift D ℤ]

-- Check the meanings of predicates used by the type contracts.
example (Q : C) : IsExceptional k Q ↔
    Module.finrank k (Q ⟶ Q) = 1 ∧ ∀ j : ℤ, j ≠ 0 → Subsingleton (Q ⟶ Q⟦j⟧) :=
  Iff.rfl

example : HasEmbedding k C D ↔
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.CommShift ℤ),
      Nonempty F.FullyFaithful :=
  Iff.rfl

variable [HasZeroObject C] [HasZeroObject D]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [Pretriangulated C] [Pretriangulated D]

example : HasExactEmbedding k C D ↔
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.CommShift ℤ)
      (_ : F.IsTriangulated), Nonempty F.FullyFaithful :=
  Iff.rfl

end Category

#require_theorem DKInequality.threefold_canonical_difference :
  ∀ {D : Type*} [AddCommGroup D] {kx ky ku kw p₀ p f : D},
    ku = kx + p₀ → kw = ku + f → kw = ky + p → p₀ = p + f → ky - kx = f + f

#require_theorem DKInequality.fourfold_canonical_difference :
  ∀ {D : Type*} [AddCommGroup D] {kx ky kz ku e f : D},
    ku = kz + e + e → ku = kx + e → ky = kz + (e + f) → ky - kx = f

#require_theorem DKInequality.neg_square_mod_of_primitive :
  ∀ {d : ℕ} {m n a x y : ℤ},
    n * x + a * y = 1 → (d : ℤ) ∣ m * n ^ 2 + a ^ 2 →
      ∃ r : ZMod d, r ^ 2 = -(m : ZMod d)

#require_theorem DKInequality.threefold_no_embedding_mod_three :
  ∀ {m : ℤ} {Embedding : Prop},
    (m : ZMod 3) = 1 → (Embedding → ∃ r : ZMod 3, r ^ 2 = -(m : ZMod 3)) → ¬ Embedding

#require_theorem DKInequality.ThreefoldEulerData.modular_obstruction :
  ∀ {K P : Type*} [AddCommGroup K] [AddCommGroup P] {m : ℤ}
    (Y : ThreefoldEulerData K P m) {d : ℕ},
    (∀ b c, (d : ℤ) ∣ Y.intersection b c) →
    ∀ {q w v₀ : K},
      Y.rank q = 0 → Y.xiCoeff q = 0 → Y.baseClass q = 0 →
      (Y.exceptionalCoeff q = 0 → ∃ kγ x y : ℤ,
        (∀ v, Y.euler v q + Y.euler q v = -(Y.rank v) * kγ) ∧
        (∀ v, Y.rank v = 0 →
          Y.euler v q = -(Y.xiCoeff v * x + Y.exceptionalCoeff v * y))) →
      Y.euler q q = 0 → Y.euler w w = 0 → Y.euler v₀ q + Y.euler q v₀ = 2 →
      Y.euler w q + Y.euler q w = 0 → Y.euler w q = -1 →
      ∃ r : ZMod d, r ^ 2 = -(m : ZMod d)

universe u

example {Prime G : Type*} [AddCommGroup G] (S : WeilDivisor.OrderSystem Prime G)
    (kx ky : WeilDivisor Prime) : CanonicalLT S kx ky ↔
      (∃ e : WeilDivisor Prime, 0 ≤ e ∧ S.LinearlyEquivalent (kx + e) ky) ∧
      ¬ S.LinearlyEquivalent kx ky :=
  Iff.rfl

#require_theorem DKInequality.fourfold_product_strict_K :
  ∀ {k : Type u} [Field k] {W Wm : Scheme.{u}}
    [IsIntegral Wm] [IsNoetherian Wm] [IsNormalScheme Wm]
    (s : Wm ⟶ Spec (.of k)) [IsProper s]
    (pull : SchemeWeilDivisor W →+ SchemeWeilDivisor Wm)
    {kx ky f : SchemeWeilDivisor W}, ky - kx = f →
    ∀ km : SchemeWeilDivisor Wm, 0 < pull f →
      (pull ky + km) - (pull kx + km) = pull f ∧
        CanonicalLT (WeilDivisor.OrderSystem.ofScheme Wm) (pull kx + km) (pull ky + km)

#require_theorem DKInequality.fourfold_products_category :
  ∀ (k : Type*) [Field k] {C D : ℕ → Type*}
    [∀ m, Category* (C m)] [∀ m, Category* (D m)]
    [∀ m, Preadditive (C m)] [∀ m, Preadditive (D m)]
    [∀ m, Linear k (C m)] [∀ m, Linear k (D m)]
    [∀ m, HasShift (C m) ℤ] [∀ m, HasShift (D m) ℤ]
    {Fiber : Type*} {K : Fiber → Type*} [∀ b, CommRing (K b)]
    {L : ℕ → Fiber → Type*} [∀ m b, CommRing (L m b)]
    (normal : ∀ b, K b), (∀ b, FlipFiberEuler (normal b)) →
    ∀ (pull : ∀ m b, K b →+* L m b) (χ : ∀ m b, L m b →+ ℤ)
      (Supported : ∀ m, D m → Fiber → Prop),
      (∀ m (Q : D m), IsExceptional k Q → ∃ b, Supported m Q b) →
      (∀ m (Q : D m) b, Supported m Q b →
        ∃ w : L m b, homEuler k Q Q = χ m b (w * pull m b (normal b))) →
      ∀ (F : ∀ m, C 0 ⥤ C m) [∀ m, (F m).Additive] [∀ m, (F m).Linear k]
        [∀ m, (F m).CommShift ℤ], (∀ m, (F m).FullyFaithful) →
        ∀ {Q₀ : C 0}, IsExceptional k Q₀ →
        ∀ m, (∃ Q : C m, IsExceptional k Q) ∧ (∀ Q : D m, ¬ IsExceptional k Q) ∧
          ¬ HasEmbedding k (C m) (D m)

#require_theorem DKInequality.sharp_dimension_threshold :
  ∀ (P : ℕ → Prop), (∀ n ≤ 2, ¬ P n) → P 3 → (∀ m, P (4 + m)) → ∀ n, P n ↔ 3 ≤ n

#require_theorem DKInequality.paperHigherDimensional_of_product_family :
  PaperFourfoldProducts → PaperHigherDimensional

#require_theorem DKInequality.exceptional_coherentDerived_has_affine_fiber :
  ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [HasDerivedCategory X.Modules] {k : Type} [Field k]
    [IsAffine Y] (s : Y ⟶ Spec (.of k)) {Q : CoherentDerived X},
    (let _ := schemeGroundFieldLinear (f ≫ s); IsExceptional k Q) →
    ∃ y : Y, IsClosed ({y} : Set Y) ∧
      ∀ (n : ℤ) (x : X), Nontrivial
        (((DerivedCategory.homologyFunctor X.Modules n).obj Q.obj).presheaf.stalk x) → f x = y

#require_theorem DKInequality.LocalFourfold.imageChartBlowupS_modification :
  ∀ (k : Type) [Field k],
    IsModification (LocalFourfold.centerSheafS k).blowupToBase

#require_theorem DKInequality.graphClosure_of_dense_closed_factorization :
  ∀ {X S P W : Scheme.{u}} (f : X ⟶ S) (q : P ⟶ S)
    (U : X.Opens) (g : U.toScheme ⟶ P) (hg : g ≫ q = U.ι ≫ f)
    (j : W ⟶ pullback f q) [IsClosedImmersion j]
    (i : U.toScheme ⟶ W) [IsSchemeTheoreticallyDominant i],
    i ≫ j = opensGraph f q U g hg →
    ∃ e : W ≅ graphClosure f q U g hg,
      e.hom ≫ graphClosureFst f q U g hg = j ≫ pullback.fst f q ∧
      e.hom ≫ graphClosureSnd f q U g hg = j ≫ pullback.snd f q

#require_theorem DKInequality.threefoldAbelianBase_dim :
  threefoldAbelianBase.dim = 3

#require_theorem DKInequality.fourfoldAbelianBase_dim :
  fourfoldAbelianBase.dim = 6

#require_theorem DKInequality.threefoldHyperplane_ample :
  (LineBundleClass.mk threefoldHyperplane).IsAmple

#require_theorem DKInequality.fourfoldHyperplane_ample :
  (LineBundleClass.mk fourfoldHyperplane).IsAmple

#require_theorem DKInequality.threefoldElementaryKernel_rankTwo_of_noCommonZero :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (L : InvertibleSheaf (threefoldExceptional o))
    (s t : Γ(L.obj, ⊤)),
    (let _ : SheafOfModules.isInvertible (threefoldExceptional o) L.obj := L.property;
      L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t = ⊤) →
    Nonempty { E : FiniteLocallyFreeSheaf.FixedRank (threefoldBlownUpBase o) 2 //
      E.obj.obj = threefoldElementaryKernel o L s t }

#require_theorem DKInequality.threefoldSurface_cartier :
  ∀ (σ : LineSection threefoldSurfaceLine), σ ≠ 0 →
    ∃ hI : (sectionZeroIdeal threefoldSurfaceLine σ).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk threefoldHyperplane ^ 3)⁻¹

#require_theorem DKInequality.reesToAssociatedGraded_ker :
  ∀ {R : Type u} [CommRing R] (I : Ideal R),
    RingHom.ker (reesToAssociatedGraded I).toRingHom =
      I.map (algebraMap R (reesAlgebra I))

#require_theorem DKInequality.threefoldCenterPoint_exists_regularPair :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p],
    ∃ a b : S.presheaf.stalk (o.left (IsLocalRing.closedPoint k)),
      Ideal.span {a, b} = IsLocalRing.maximalIdeal _ ∧
      RingTheory.Sequence.IsRegular (S.presheaf.stalk (o.left (IsLocalRing.closedPoint k))) [a, b]

#require_theorem DKInequality.threefoldExceptional_projectiveLine :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p],
    ∃ e : projectiveLine k ≅ (threefoldExceptionalIdeal o).subscheme,
      e.hom ≫ (threefoldExceptionalFiberIso o).hom ≫
        pullback.snd (threefoldBaseBlowupMap o) o.left =
          TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)

#require_theorem DKInequality.threefoldExceptionalTwist_one_sections :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p],
    ∃ a b : Γ((threefoldExceptionalTwist o 1).obj, ⊤),
      (let L := threefoldExceptionalTwist o 1;
        let _ : SheafOfModules.isInvertible _ L.obj := L.property;
        L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)

#require_theorem DKInequality.threefoldExampleTarget_exists :
  ∀ (σ : LineSection threefoldSurfaceLine)
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] {m : ℕ}, 0 < m →
    ∃ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
      (let L := threefoldExceptionalTwist o m;
        let _ : SheafOfModules.isInvertible _ L.obj := L.property;
        L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) ∧
      IsProper (threefoldExampleTargetToComplex σ o m a b hV)

#require_theorem DKInequality.threefoldBaseBlowup_smooth :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p],
    SmoothOfRelativeDimension 2 ((threefoldPointIdeal o).blowupToBase ≫ p)

#require_theorem DKInequality.threefoldBaseBlowup_modification :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) [IsIntegral S] [SmoothOfRelativeDimension 2 p],
    IsModification ((threefoldPointIdeal o).blowupToBase)

#require_theorem DKInequality.threefoldSource_integral :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))
    [IsIntegral S] [IsLocallyNoetherian S],
    IsIntegral (pullback p (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)))

#require_theorem DKInequality.threefoldExampleTarget_smooth_proper :
  ∀ (σ : LineSection threefoldSurfaceLine)
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] {m : ℕ}, 0 < m →
    ∃ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
      (let L := threefoldExceptionalTwist o m;
        let _ : SheafOfModules.isInvertible _ L.obj := L.property;
        L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) ∧
      SmoothOfRelativeDimension 3 (threefoldExampleTargetToComplex σ o m a b hV) ∧
      IsProper (threefoldExampleTargetToComplex σ o m a b hV)

#require_theorem DKInequality.ProjectiveFourfold.PivotMatrix.imageGraphSchemeIso_over_base :
  ∀ {R : Type u} [CommRing R] (M : ProjectiveFourfold.PivotMatrix R),
    M.imageGraphSchemeIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R M.DeterminantalRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap R M.ImageGraphRing))

#require_theorem DKInequality.ProjectiveFourfold.PivotMatrix.rowGraphSchemeIso_over_base :
  ∀ {R : Type u} [CommRing R] (M : ProjectiveFourfold.PivotMatrix R),
    M.rowGraphSchemeIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R M.DeterminantalRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap R M.RowGraphRing))

#require_theorem DKInequality.Segre.morphism_closedImmersion :
  ∀ (R : Type u) [CommRing R] {ι κ : Type u},
    IsClosedImmersion (DKInequality.Segre.morphism R (ι := ι) (κ := κ))

#require_theorem DKInequality.projectiveSpaceProduct_projective :
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (m : ℕ),
    @Scheme.IsProjectiveOver k _ X ⟨p⟩ →
      @Scheme.IsProjectiveOver k _ (projectiveSpaceProduct p m)
        ⟨pullback.fst p (projectiveSpaceMap k m) ≫ p⟩

#require_theorem DKInequality.threefoldAbelianBase_projective :
  @Scheme.IsProjectiveOver ℂ _ threefoldAbelianBase.toScheme ⟨threefoldAbelianBase.toOver.hom⟩

#require_theorem DKInequality.fourfoldAbelianBase_projective :
  @Scheme.IsProjectiveOver ℂ _ fourfoldAbelianBase.toScheme ⟨fourfoldAbelianBase.toOver.hom⟩

#require_theorem DKInequality.threefoldExampleSource_projective :
  ∀ σ : LineSection threefoldSurfaceLine,
    @Scheme.IsProjectiveOver ℂ _ (threefoldExampleSource σ) ⟨threefoldExampleSourceToComplex σ⟩

#require_theorem DKInequality.ProjectiveFourfold.abelianIncidences_projective :
  ∀ f : ProjectiveFourfold.AbelianSectionMatrix,
    @Scheme.IsProjectiveOver ℂ _ (ProjectiveFourfold.abelianImageIncidence f)
      ⟨ProjectiveFourfold.imageIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫
        fourfoldAbelianBase.toOver.hom⟩ ∧
    @Scheme.IsProjectiveOver ℂ _ (ProjectiveFourfold.abelianRowIncidence f)
      ⟨ProjectiveFourfold.rowIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫
        fourfoldAbelianBase.toOver.hom⟩

#require_standard_axioms DKInequality.Segre.morphism_over
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianSimultaneousIncidence_projective
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianCenter_projective
#require_standard_axioms DKInequality.isPullback_relativeProjBaseChangeMap
#require_standard_axioms DKInequality.threefoldTarget_closedImmersion_symmetricFree
#require_standard_axioms DKInequality.blowup_closedImmersion_symmetricReesDegreeOne
#require_standard_axioms DKInequality.ProjectiveFourfold.firstImageAmbientChartRingIso
#require_standard_axioms DKInequality.ProjectiveFourfold.firstImageIncidencePivotIso_of_unit_pairing
#require_standard_axioms DKInequality.ProjectiveFourfold.firstImageIncidencePivotIso_of_base_frame
#require_standard_axioms DKInequality.gradedSymmetricAlgebraPullbackIso
#require_standard_axioms DKInequality.exists_symmetricRelativeProjPullbackIso
#require_standard_axioms DKInequality.exists_epi_free_twist_of_ample
#require_standard_axioms DKInequality.proj_map_eq_of_degree_scaling
#require_standard_axioms DKInequality.reesDegreeOne_isFiniteType
#require_standard_axioms DKInequality.exists_symmetricRelativeProj_twistIso
#require_standard_axioms DKInequality.projectiveSpaceMap_geometricallyIntegral
#require_standard_axioms DKInequality.symmetricProjectiveSpace_smoothOfRelativeDimension

#require_theorem DKInequality.projectiveProductGeometry :
  ∀ {n : ℕ} (X : SmoothProjectiveComplex n) (m : ℕ), ProjectiveProductGeometry X m

#require_theorem DKInequality.blowup_projective :
  ∀ {X : Scheme.{u}} {k : Type u} [Field k] (x : X ⟶ Spec (.of k)),
    @Scheme.IsProjectiveOver k _ X ⟨x⟩ →
      ∀ I : X.IdealSheafData, @Scheme.IsProjectiveOver k _ I.blowup ⟨I.blowupToBase ≫ x⟩

#require_theorem DKInequality.threefoldExampleTarget_projective :
  ∀ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (m : ℕ) (s₁ s₂ : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) s₁ s₂)),
    @Scheme.IsProjectiveOver ℂ _ (threefoldExampleTarget σ o m s₁ s₂ hV)
      ⟨threefoldExampleTargetToComplex σ o m s₁ s₂ hV⟩

#require_theorem DKInequality.ProjectiveFourfold.abelianBlownUpIncidence_projective :
  ∀ f : ProjectiveFourfold.AbelianSectionMatrix,
    @Scheme.IsProjectiveOver ℂ _ (ProjectiveFourfold.abelianBlownUpIncidence f)
      ⟨ProjectiveFourfold.blownUpIncidenceToBase fourfoldAbelianBase.toOver.hom f ≫
        fourfoldAbelianBase.toOver.hom⟩

#require_standard_axioms DKInequality.threefoldExampleTarget_exists_smooth_projective
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianCommonRoof_projective

#require_theorem DKInequality.freeRelativeProj_projective :
  ∀ {X : Scheme.{u}} {k : Type u} [Field k] (x : X ⟶ Spec (.of k)),
    @Scheme.IsProjectiveOver k _ X ⟨x⟩ →
      ∀ (ι : Type u) [Finite ι],
        @Scheme.IsProjectiveOver k _ (freeSymmetricAlgebra X ι).obj.relativeProj
          ⟨(freeSymmetricAlgebra X ι).obj.relativeProjToBase ≫ x⟩

#require_theorem DKInequality.exists_ample_lineBundle_of_projective :
  ∀ {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))] [X.IsProjectiveOver k],
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple

#require_standard_axioms DKInequality.projectiveSpaceProductMap_proper
#require_standard_axioms DKInequality.projectiveSpaceProduct_smoothDimension
#require_standard_axioms DKInequality.projectiveSpaceProduct_fiber
#require_standard_axioms DKInequality.projectiveSpace_structure_higher
#require_standard_axioms DKInequality.projectiveSpace_structure_h0
#require_standard_axioms DKInequality.LocalFourfold.pivot_incidence_over_cone
#require_standard_axioms DKInequality.LocalFourfold.image_chart_vertex_ideal
#require_standard_axioms DKInequality.LocalFourfold.image_chart_overlap_over_cone
#require_standard_axioms DKInequality.LocalFourfold.center_chart_vertex_cartier
#require_standard_axioms DKInequality.LocalFourfold.centerChartS_smooth
#require_standard_axioms DKInequality.LocalFourfold.centerChartT_smooth
#require_standard_axioms DKInequality.LocalFourfold.imageChartBlowupS_proper
#require_standard_axioms DKInequality.LocalFourfold.imageChartBlowupS_exceptional_cartier
#require_standard_axioms DKInequality.LocalFourfold.imageChartBlowupS_exceptional_fiber
#require_standard_axioms DKInequality.LocalFourfold.conormal_thirdFiber_transition
#require_standard_axioms DKInequality.LocalFourfold.conormal_linearEquation_transition
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianIncidences_proper
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianBlownUpIncidence_proper
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianCommonRoofToRow_proper
#require_standard_axioms DKInequality.ProjectiveFourfold.abelianIncidenceLineBundle_ample
#require_standard_axioms DKInequality.ProjectiveFourfold.imageIncidence_over_vertex
#require_standard_axioms DKInequality.ProjectiveFourfold.rowIncidence_over_vertex
#require_standard_axioms DKInequality.ProjectiveFourfold.simultaneousIncidence_over_vertex
#require_standard_axioms DKInequality.ProjectiveFourfold.center_over_vertex
#require_standard_axioms DKInequality.ProjectiveFourfold.imageIncidence_rationalVertex
#require_standard_axioms DKInequality.ProjectiveFourfold.rowIncidence_rationalVertex
#require_standard_axioms DKInequality.ProjectiveFourfold.center_rationalVertex
#require_standard_axioms DKInequality.sectionZeroIdeal_comap
#require_standard_axioms DKInequality.threefoldHyperplane_globallyGenerated
#require_standard_axioms DKInequality.fourfoldHyperplane_globallyGenerated
#require_standard_axioms DKInequality.threefoldSurfaceLine_exists_section
#require_standard_axioms DKInequality.threefoldSurfaceLineRestriction_ample
#require_standard_axioms DKInequality.threefoldElementaryKernelRankTwoOfCover
#require_standard_axioms DKInequality.threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero
#require_standard_axioms DKInequality.threefoldExceptionalTwist_sections_of_iso
#require_standard_axioms DKInequality.reesToAssociatedGraded_isBaseChange
#require_standard_axioms DKInequality.regularCenterFiberIso_over_center
#require_standard_axioms DKInequality.regularCenterFiberTwistingSheafIso
#require_standard_axioms DKInequality.threefoldCenterPoint_exists_regularPair
#require_standard_axioms DKInequality.threefoldExceptional_projectiveLine
#require_standard_axioms DKInequality.threefoldExceptionalConormal_generatingPair
#require_standard_axioms DKInequality.threefoldExceptionalTwist_one_sections
#require_standard_axioms DKInequality.threefoldExceptionalTwist_sections
#require_standard_axioms DKInequality.threefoldExampleTarget_exists
#require_standard_axioms DKInequality.planeOriginIdealBlowup_smooth
#require_standard_axioms DKInequality.threefoldPoint_exists_etale_origin
#require_standard_axioms DKInequality.threefoldBaseBlowup_smooth
#require_standard_axioms DKInequality.threefoldBaseBlowup_modification
#require_standard_axioms DKInequality.threefoldBlownUpBase_integral
#require_standard_axioms DKInequality.threefoldTargetProjection_smoothOfRelativeDimension
#require_standard_axioms DKInequality.threefoldExampleTarget_smooth_proper
#require_standard_axioms DKInequality.threefoldExampleTarget_integral
#require_standard_axioms DKInequality.threefoldSource_integral
#require_standard_axioms DKInequality.ProjectiveFourfold.projectiveCoordinate_firstChart
#require_standard_axioms DKInequality.ProjectiveFourfold.incidenceMonomial_coefficient_of_trivialization
#require_standard_axioms DKInequality.ProjectiveFourfold.imageIncidenceAffinePivotIso
#require_standard_axioms DKInequality.polynomialProjectiveSpaceIso_pullbackTwistingSheaf
#require_standard_axioms DKInequality.polynomialProjectiveSpaceCoefficientIso_pullbackTwistingSheaf
#require_standard_axioms DKInequality.ProjectiveFourfold.PivotMatrix.imageGraphSchemeIso_over_base
#require_standard_axioms DKInequality.ProjectiveFourfold.PivotMatrix.rowGraphSchemeIso_over_base
#require_standard_axioms DKInequality.ProjectiveFourfold.PivotMatrix.rowGraphIdeal_all_minors
#require_standard_axioms DKInequality.sectionZeroIdeal_ideal_eq_span_coefficient
#require_standard_axioms DKInequality.elementaryGraphCharts_cover
#require_standard_axioms DKInequality.elementaryGraph_invertibleOpen_dense
#require_standard_axioms DKInequality.elementaryGraphEmbedding_fst
#require_standard_axioms DKInequality.elementaryGraphEmbedding_snd
#require_standard_axioms DKInequality.threefoldSourceUnitPushforwardIso
#require_standard_axioms DKInequality.threefoldSource_isZero_higherDirectImage_succ
#require_standard_axioms DKInequality.threefoldExampleTarget_proper
#require_standard_axioms DKInequality.exceptional_scheme_affine_support
#require_standard_axioms DKInequality.ThreefoldEulerData.square_of_exactEmbedding

section ManuscriptContracts

noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

noncomputable local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Linear ℂ X.Modules :=
  schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

example {n : ℕ} (X Y : SmoothProjectiveComplex n) :
    HasComplexDerivedEmbedding X Y ↔
      ∃ (F : CoherentDerived X.scheme ⥤ CoherentDerived Y.scheme)
        (_ : F.Additive) (_ : F.Linear ℂ) (_ : F.CommShift ℤ),
        Nonempty F.FullyFaithful ∧ CoherentDerived.PreservesDistinguished F := Iff.rfl

example {n : ℕ} (X : SmoothProjectiveComplex n) :
    HasComplexExceptional X ↔ ∃ Q : CoherentDerived X.scheme, IsExceptional ℂ Q := Iff.rfl

example {n : ℕ} (X : SmoothProjectiveComplex n) :
    X.canonicalSheaf = (SheafOfModules.exteriorPower X.scheme.sheaf n).obj
      (X.scheme.relativeDifferentials ℂ) := rfl

example {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) (r : ℕ)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective) :
    CanonicalDifferenceAlong X Y W p q r F hF ↔
      IsModification p ∧ IsModification q ∧
      p ≫ X.toBase = W.toBase ∧ q ≫ Y.toBase = W.toBase ∧
      IsIntegral hF.sectionsIdealSheaf.subscheme ∧
      Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
        (Scheme.Modules.pullback p).obj X.canonicalSheaf ⊗ (r • F).sheaf) ∧
      ¬ Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
        (Scheme.Modules.pullback p).obj X.canonicalSheaf) := Iff.rfl

example {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) (r : ℕ) :
    HasPrimeCanonicalDifference X Y W p q r ↔
      ∃ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
        CanonicalDifferenceAlong X Y W p q r F hF := Iff.rfl

example : PaperThreefold ↔
    ∃ (X Y W : SmoothProjectiveComplex 3) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q 2 ∧ ¬ HasComplexDerivedEmbedding X Y := Iff.rfl

example : PaperHigherDimensional ↔ ∀ n : ℕ, 4 ≤ n →
    ∃ (X Y W : SmoothProjectiveComplex n) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q 1 ∧ HasComplexExceptional X ∧
        ¬ HasComplexExceptional Y ∧ ¬ HasComplexDerivedEmbedding X Y := Iff.rfl

example : PaperFourfoldProducts ↔
    ∃ (X Y W : SmoothProjectiveComplex 4) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
      (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
      (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      CanonicalDifferenceAlong X Y W p q 1 F hF ∧
      ∀ m : ℕ, ∃ (hx : ProjectiveProductGeometry X m) (hy : ProjectiveProductGeometry Y m)
        (hw : ProjectiveProductGeometry W m),
        let Xm := projectiveProductVariety X m hx
        let Ym := projectiveProductVariety Y m hy
        let Wm := projectiveProductVariety W m hw
        ∃ (Fm : Scheme.CartierDivisor Wm.scheme) (hFm : Fm.IsEffective),
          hFm.sectionsIdealSheaf =
            hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
          CanonicalDifferenceAlong Xm Ym Wm
            (projectiveProductVarietyMap p hp m) (projectiveProductVarietyMap q hq m) 1 Fm hFm ∧
          HasComplexExceptional Xm ∧ ¬ HasComplexExceptional Ym ∧
            ¬ HasComplexDerivedEmbedding Xm Ym := Iff.rfl

end ManuscriptContracts

#require_theorem DKInequality.projectiveProductVarietyMap_cartesian :
  ∀ {n : ℕ} {W X : SmoothProjectiveComplex n}
    (p : W.scheme ⟶ X.scheme) (hp : p ≫ X.toBase = W.toBase) (m : ℕ),
    IsPullback (projectiveProductVarietyMap p hp m)
      (pullback.fst W.toBase (projectiveSpaceMap ℂ m))
      (pullback.fst X.toBase (projectiveSpaceMap ℂ m)) p

#require_theorem DKInequality.projectiveProductVariety_primeCartier :
  ∀ {n : ℕ} (W : SmoothProjectiveComplex n) (m : ℕ) (hw : ProjectiveProductGeometry W m)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective)
    [IsIntegral hF.sectionsIdealSheaf.subscheme],
    ∃ (Fm : Scheme.CartierDivisor (projectiveProductVariety W m hw).scheme) (hFm : Fm.IsEffective),
      hFm.sectionsIdealSheaf =
        hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
      IsIntegral hFm.sectionsIdealSheaf.subscheme

#require_theorem DKInequality.canonicalDifferenceAlong_of_iso :
  ∀ {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme) [IsModification p] [IsModification q],
    p ≫ X.toBase = W.toBase → q ≫ Y.toBase = W.toBase →
    ∀ {r : ℕ}, r ≠ 0 → ∀ (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective)
      [IsIntegral hF.sectionsIdealSheaf.subscheme],
      Nonempty ((Scheme.Modules.pullback q).obj Y.canonicalSheaf ≅
        (Scheme.Modules.pullback p).obj X.canonicalSheaf ⊗ (r • F).sheaf) →
      CanonicalDifferenceAlong X Y W p q r F hF

#require_theorem DKInequality.threefoldCenterSection_fst :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
    threefoldCenterSection o a b hab ≫ pullback.fst (threefoldExceptionalToField o)
      (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) = 𝟙 (threefoldExceptional o)

#require_theorem DKInequality.threefoldSurface_has_rationalPoint :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)],
    Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ))

#require_theorem DKInequality.threefoldFirstResolutionToSource_modification :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    [IsIntegral S] [SmoothOfRelativeDimension 2 p],
    @Scheme.IsProjectiveOver k _ S ⟨p⟩ → IsModification (threefoldFirstResolutionToSource o a b hab)

#require_standard_axioms DKInequality.projectiveProductVariety_canonicalDifference
#require_standard_axioms DKInequality.threefoldCenter_smooth
#require_standard_axioms DKInequality.exists_threefoldFirstResolution_of_pos
#require_standard_axioms DKInequality.threefoldExample_one
#require_standard_axioms DKInequality.elementaryCenter_blowup_smooth_of_chart

#require_theorem DKInequality.threefoldOpenTransformMap_cartesian :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    IsPullback (threefoldTargetProjection o m a b hV ∣_ threefoldTransformOpen o)
      (threefoldOpenTransformMap o m a b hV) (threefoldTransformOpen o).ι
      (pullback.fst (threefoldBaseBlowupMap o ≫ p)
        (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)))

#require_theorem DKInequality.threefoldExampleGraph_projective_modifications :
  ∀ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤ →
    @Scheme.IsProjectiveOver ℂ _ (threefoldTransformGraph o m a b hV)
      ⟨threefoldTransformGraphToIntermediate o m a b hV ≫ threefoldIntermediateToField o⟩ ∧
    IsModification (threefoldTransformGraphToSource o m a b hV) ∧
    IsModification (threefoldTransformGraphToTarget o m a b hV)

#require_standard_axioms DKInequality.isPullback_relativeProjOpenRestrictionMap
#require_standard_axioms DKInequality.isModification_graphClosureSnd_of_cartesian_open
#require_standard_axioms DKInequality.exists_isPullback_graphClosureFst_of_openImmersion
#require_standard_axioms DKInequality.elementaryKernelSectionsEquiv_inclusion
#require_standard_axioms DKInequality.ElementaryKernelChart.normalized_inclusion
#require_standard_axioms DKInequality.affineOpenDualSectionsIso_naturality

open FiniteLocallyFreeSheaf in
#require_theorem DKInequality.ElementaryKernelChart.dual_inclusion :
  ∀ {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {M N : X.Modules} {f : M ⟶ N}
    (c : ElementaryKernelChart f U) (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (hK : Scheme.Modules.isFiniteLocallyFree X (kernel f)),
    let B : FiniteLocallyFreeSheaf X := ⟨M, hM⟩
    let K : FiniteLocallyFreeSheaf X := ⟨kernel f, hK⟩
    let m : K ⟶ B := ObjectProperty.homMk (kernel.ι f)
    ∀ s : Γ((dual B).obj, U),
      let ψ := (affineOpenDualSectionsIso hU B).inv.hom s
      let φ := (affineOpenDualSectionsIso hU K).inv.hom
        (((Scheme.Modules.sectionsFunctor U).map (dualFunctor.map m.op).hom).hom s)
      let e := elementaryKernelSectionsEquiv f U c.t c.a c.regular c.domainEquiv c.quotientEquiv c.row
      φ (e.symm (1, 0)) = ψ (c.domainEquiv.symm (1, -c.a)) ∧
        φ (e.symm (0, 1)) = c.t * ψ (c.domainEquiv.symm (0, 1))

#require_standard_axioms DKInequality.elementaryGraphTChartι_projectiveEmbedding
#require_standard_axioms DKInequality.elementaryGraphXChartι_projectiveEmbedding
#require_standard_axioms DKInequality.elementaryGraph_regularChartClosure
#require_standard_axioms DKInequality.symmetricRelativeProjClosedImmersion_chart
#require_standard_axioms DKInequality.relativeProjBaseChangeMap_chart
#require_standard_axioms DKInequality.relativeProjIsoOfGradedIso_chart
#require_standard_axioms DKInequality.freeRelativeProjPullbackIso
#require_standard_axioms DKInequality.threefoldExceptionalProduct_isEffectiveCartier
#require_standard_axioms DKInequality.threefoldExceptionalProduct_ker_le_centerIdeal

#require_theorem DKInequality.threefoldCenterSection_isRelativeEffectiveCartier :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
    (threefoldCenterSection o a b hab).ker.IsRelativeEffectiveCartier
      (pullback.fst (threefoldExceptionalToField o) (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)))

#require_theorem DKInequality.threefoldCenterIdeal_comap_exceptionalProduct :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
    (threefoldCenterIdeal o a b hab).comap (threefoldExceptionalProductι o) =
      (threefoldCenterSection o a b hab).ker

#require_theorem DKInequality.elementaryGraph_blownUpGraphClosure :
  ∀ {R : Type u} [CommRing R] (t : R), t ∈ nonZeroDivisors R →
    let f := Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))
    let q := projectiveLine R ↘ Spec (.of R)
    let U := elementaryGraphInvertibleOpen t
    let g := elementaryGraphOnInvertibleOpenOverBase t
    let h := elementaryGraphOnInvertibleOpenOverBase_over t
    ∃ e : Proj (reesAlgebra.grade (elementaryCenter t)) ≅ graphClosure f q U g h,
      e.hom ≫ graphClosureFst f q U g h = Proj.toSpecCoeff (reesAlgebra.grade (elementaryCenter t)) ∧
      e.hom ≫ graphClosureSnd f q U g h =
        elementaryGraphProjectiveEmbedding t ≫ projectiveLine.baseChangeProjection R (Polynomial R)

#require_standard_axioms DKInequality.ProjectiveFourfold.firstRowIncidencePivotIso_of_base_frame
#require_standard_axioms DKInequality.ProjectiveFourfold.rowIncidencePivotIsoAt_of_base_frame
#require_standard_axioms DKInequality.ProjectiveFourfold.imageIncidencePivotIsoAt_of_base_frame
#require_standard_axioms DKInequality.ProjectiveFourfold.imageIncidenceRankOneIso
#require_standard_axioms DKInequality.ProjectiveFourfold.rowIncidenceRankOneIso

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.imageChart_isPullback :
  ∀ {K R : Type} [CommRing K] [CommRing R] (α : K →+* R) (r : Fin 2 → Fin 3 → R),
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (ImageChartQuotient r))))
      (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (UniversalMatrixRing K) (ImageChartQuotient (universalMatrix K)))))

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.rowChart_isPullback :
  ∀ {K R : Type} [CommRing K] [CommRing R] (α : K →+* R) (r : Fin 2 → Fin 3 → R),
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (RowChartQuotient r))))
      (Spec.map (CommRingCat.ofHom (rowChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (matrixCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (UniversalMatrixRing K) (RowChartQuotient (universalMatrix K)))))

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.centerImageChart_isPullback :
  ∀ {K R : Type} [CommRing K] [CommRing R] (α : K →+* R) (r : Fin 2 → Fin 3 → R),
    IsPullback
      (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient r ⧸ centerImageChartIdeal r)
        (Ideal.Quotient.mk (centerImageChartIdeal r))))
      (Spec.map (CommRingCat.ofHom (S := ImageChartQuotient r ⧸ centerImageChartIdeal r)
        (centerImageChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom (imageChartCoefficientMap α r)))
      (Spec.map (CommRingCat.ofHom
        (S := ImageChartQuotient (universalMatrix K) ⧸ centerImageChartIdeal (universalMatrix K))
        (Ideal.Quotient.mk (centerImageChartIdeal (universalMatrix K)))))

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.universalCenterImageChartIdeal_map_local :
  ∀ (k : Type) [CommRing k],
    (centerImageChartIdeal (universalMatrix k)).map (universalImageChartEquivLocal k).toRingHom =
      LocalFourfold.centerIdealS k

#require_standard_axioms DKInequality.ProjectiveFourfold.firstImageChartUniversalIso_projections
#require_standard_axioms DKInequality.ProjectiveFourfold.firstImageCenterIdeal_on_chart
#require_standard_axioms DKInequality.ProjectiveFourfold.firstRowChartUniversalIso

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.firstImageBlowupOpenUniversalIso_over_incidence :
  ∀ (k : Type) [Field k] {A : Scheme} (p : A ⟶ Spec (.of k)) {L : InvertibleSheaf A}
    (f : SectionMatrix L) (V : A.affineOpens) (v : Γ(L.obj, V)) (hv : L.obj.nonvanishingLocus v = V.val)
    (r : Fin 2 → Fin 3 → Γ(A, V))
    (hr : ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v),
    ∀ [Flat (Spec.map (CommRingCat.ofHom (matrixCoefficientMap (incidenceBaseAlgebraMap k p V) r)))],
      (firstImageBlowupOpenUniversalIso k p f V v hv r hr).hom ≫ pullback.fst _ _ ≫
        (firstImageIncidenceOpen k p f V).ι =
        (firstImageBlowupOpen k p f V).ι ≫ (centerIdeal p f).blowupToBase

#require_standard_axioms DKInequality.ProjectiveFourfold.etale_firstImageBlowupOpen_toLocalModel

set_option backward.isDefEq.respectTransparency false in
open DKInequality.ProjectiveFourfold KaehlerDifferential in
#require_theorem DKInequality.ProjectiveFourfold.exists_etale_firstImageBlowup_on_JacobianOpen :
  ∀ (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) (V : A.affineOpens) [Smooth a]
    {L : InvertibleSheaf A} (f : SectionMatrix L) (v : Γ(L.obj, V)),
    L.obj.nonvanishingLocus v = V.val → ∀ (r : Fin 2 → Fin 3 → Γ(A, V)),
    (∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v) →
    ∀ (b : letI := affineMatrixAlgebra k a V; Module.Basis (Fin 2 × Fin 3) Γ(A, V) Ω[Γ(A, V)⁄k]),
    ∃ g : (firstImageBlowupOpen k a f (affineMatrixJacobianOpen k a V b r)).toScheme ⟶
        LocalFourfold.imageChartBlowupS k, Etale g

open DKInequality.ProjectiveFourfold KaehlerDifferential in
#require_theorem DKInequality.ProjectiveFourfold.mem_affineMatrixJacobianOpen_iff :
  ∀ (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) (V : A.affineOpens)
    (b : letI := affineMatrixAlgebra k a V; Module.Basis (Fin 2 × Fin 3) Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) (x : A) (hx : x ∈ V.val),
    letI := affineMatrixAlgebra k a V
    let φ := (IsLocalRing.residue (A.presheaf.stalk x)).comp (A.presheaf.germ V.val x hx).hom
    x ∈ (affineMatrixJacobianOpen k a V b r).val ↔
      Matrix.det (φ.mapMatrix (b.toMatrix fun p ↦ D k Γ(A, V) (r p.1 p.2))) ≠ 0

open DKInequality.ProjectiveFourfold KaehlerDifferential in
#require_theorem DKInequality.ProjectiveFourfold.mem_affineMatrixJacobianOpen_of_rational_zero :
  ∀ (k : Type) [Field k] {A : Scheme} (a : A ⟶ Spec (.of k)) (V : A.affineOpens)
    (b : letI := affineMatrixAlgebra k a V; Module.Basis (Fin 2 × Fin 3) Γ(A, V) Ω[Γ(A, V)⁄k])
    (r : Fin 2 → Fin 3 → Γ(A, V)) (x : PrimeSpectrum Γ(A, V)),
    x.asIdeal = Ideal.span (Set.range fun p : Fin 2 × Fin 3 ↦ r p.1 p.2) →
    x.asIdeal.IsMaximal →
    (letI := affineMatrixAlgebra k a V
     Function.Surjective (algebraMap k (Γ(A, V) ⧸ x.asIdeal))) →
    V.property.fromSpec x ∈ (affineMatrixJacobianOpen k a V b r).val

set_option backward.isDefEq.respectTransparency false in
open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_etale_firstImageBlowup_near_reduced_vertex :
  ∀ {k : Type} [Field k] {A : Scheme} [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] {L : InvertibleSheaf A}
    (f : SectionMatrix L) [IsReduced (vertexIdeal f).subscheme]
    [IsFinite ((vertexIdeal f).subschemeι ≫ a)] (z : (vertexIdeal f).subscheme),
    ∃ V : A.affineOpens, (vertexIdeal f).subschemeι z ∈ V.val ∧
      ∃ g : (firstImageBlowupOpen k a f V).toScheme ⟶ LocalFourfold.imageChartBlowupS k, Etale g

set_option backward.isDefEq.respectTransparency false in
open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_matrix_with_isolated_vertex :
  ∀ (s : Γ(fourfoldHyperplane.obj, ⊤)) (V : fourfoldAbelianBase.toScheme.affineOpens),
    fourfoldHyperplane.obj.nonvanishingLocus s = V.val →
    ∀ (x : PrimeSpectrum Γ(fourfoldAbelianBase.toScheme, V)), x.asIdeal.IsMaximal →
    ∀ (r : Fin 2 → Fin 3 → Γ(fourfoldAbelianBase.toScheme, V)),
    Ideal.span (Set.range fun p : Fin 2 × Fin 3 ↦ r p.1 p.2) = x.asIdeal →
    ∃ (N : ℕ) (f : SectionMatrix (rightPow fourfoldHyperplane N)), 0 < N ∧
      (vertexIdeal f).ideal V = x.asIdeal ∧
      PrimeSpectrum.zeroLocus
        ((vertexIdeal f).ideal V : Set Γ(fourfoldAbelianBase.toScheme, V)) = {x}

set_option backward.isDefEq.respectTransparency false in
open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_matrix_with_isolated_identity_vertex :
  ∃ (m n : ℕ) (f : SectionMatrix (rightPow (rightPow fourfoldHyperplane m) n))
    (W : fourfoldAbelianBase.toScheme.affineOpens) (hy : fourfoldAbelianBase.zeroPoint ∈ W.val),
    0 < m ∧ 0 < n ∧ (vertexIdeal f).ideal W =
      (W.property.primeIdealOf ⟨fourfoldAbelianBase.zeroPoint, hy⟩).asIdeal

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.matrixNonzeroOpen_eq_vertex_support_compl :
  ∀ {A : Scheme} {L : InvertibleSheaf A} (f : SectionMatrix L),
    (⨆ j : Fin 2 × Fin 3, lineSectionOpen (f j.1 j.2)) = (vertexIdeal f).support.compl

open DKInequality.ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.incidenceRankOneIso_over_base :
  ∀ {A : Scheme} {L : InvertibleSheaf A} (k : Type) [Field k] (p : A ⟶ Spec (.of k))
    (f : SectionMatrix L),
    let O : A.Opens := ⨆ j : Fin 2 × Fin 3, lineSectionOpen (f j.1 j.2)
    (incidenceRankOneIso k p f).hom ≫ (rowIncidenceToBase p f ⁻¹ᵁ O).ι ≫ rowIncidenceToBase p f =
      (imageIncidenceToBase p f ⁻¹ᵁ O).ι ≫ imageIncidenceToBase p f

open DKInequality.ProjectiveFourfold in
example {k : Type} [Field k] (c : Fin 3) {A : Scheme} (p : A ⟶ Spec (.of k))
    {L : InvertibleSheaf A} (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val) (ρ : Fin 2 ≃ Fin 2)
    (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j, (f (ρ i) (rowPivotColumn c j)).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    Nonempty (((rowIncidenceIdeal p f).subschemeι ⁻¹ᵁ (rowAmbientChartAt k c p V).val).toScheme ≅
      Spec (.of M.DeterminantalRing)) :=
  ⟨rowIncidencePivotIsoAt_of_base_frame k c p V v hv ρ f M hentries⟩

open DKInequality.ProjectiveFourfold in
example {k : Type} [Field k] (c : Fin 2) {A : Scheme} (p : A ⟶ Spec (.of k))
    {L : InvertibleSheaf A} (V : A.affineOpens) (v : Γ(L.obj, V))
    (hv : L.obj.nonvanishingLocus v = V.val) (σ : Fin 3 ≃ Fin 3)
    (f : SectionMatrix L) (M : PivotMatrix Γ(A, V))
    (hentries : ∀ i j,
      (f (projectivePivotIndex c i) (σ j)).app V (1 : Γ(A, V)) = M.baseEntry i j • v) :
    Nonempty (((imageIncidenceIdeal p f).subschemeι ⁻¹ᵁ
      (incidenceAmbientChartAt k 1 c p V).val).toScheme ≅ Spec (.of M.DeterminantalRing)) :=
  ⟨imageIncidencePivotIsoAt_of_base_frame k c p V v hv σ f M hentries⟩

open RingTheory.Sequence in
#require_theorem DKInequality.threefoldCenterIdeal_stalk_regularPair :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    (y : threefoldExceptional o),
    let x := threefoldCenterι o a b hab y
    ∃ t z : (threefoldIntermediate o).presheaf.stalk x,
      (threefoldExceptionalProductι o).ker.stalkIdeal x = Ideal.span {t} ∧
      (threefoldCenterIdeal o a b hab).stalkIdeal x = Ideal.span {t, z} ∧
      IsWeaklyRegular ((threefoldIntermediate o).presheaf.stalk x) [t, z]

open RingTheory.Sequence in
#require_theorem DKInequality.threefoldCenterIdeal_affine_regularPair :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    (y : threefoldExceptional o),
    ∃ U : (threefoldIntermediate o).affineOpens, threefoldCenterι o a b hab y ∈ U.val ∧
      ∃ t z : Γ(threefoldIntermediate o, U),
        (threefoldExceptionalProductι o).ker.ideal U = Ideal.span {t} ∧
        (threefoldCenterIdeal o a b hab).ideal U = Ideal.span {t, z} ∧
        IsWeaklyRegular Γ(threefoldIntermediate o, U) [t, z]

#require_theorem DKInequality.threefoldCenterIdeal_exists_smoothAffinePair :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    [SmoothOfRelativeDimension 2 p] (y : threefoldExceptional o),
    ∃ (V : (threefoldIntermediate o).affineOpens) (hy : threefoldCenterι o a b hab y ∈ V.val)
      (t z : Γ(threefoldIntermediate o, V)),
      (threefoldCenterIdeal o a b hab).ideal V = Ideal.span {t, z} ∧
        letI := (((Scheme.ΓSpecIso (.of k)).inv ≫
          (threefoldIntermediateToField o).appLE ⊤ V.val le_top).hom).toAlgebra
        letI := (planePairMap (k := k) t z).toRingHom.toAlgebra
        Algebra.IsSmoothAt (Polynomial (Polynomial k))
          (V.property.primeIdealOf ⟨threefoldCenterι o a b hab y, hy⟩).asIdeal

#require_theorem DKInequality.threefoldFirstResolution_smooth :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    [SmoothOfRelativeDimension 2 p],
    Smooth (threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o)

#require_theorem DKInequality.threefoldFirstResolution_smoothOfRelativeDimension :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    [IsIntegral S] [SmoothOfRelativeDimension 2 p],
    @Scheme.IsProjectiveOver k _ S ⟨p⟩ →
      SmoothOfRelativeDimension 3
        (threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o)

#require_standard_axioms DKInequality.threefoldExampleFirstResolutionVariety
#require_standard_axioms DKInequality.planeBlowup_xChart_discrepancy
#require_standard_axioms DKInequality.planeBlowup_tChart_discrepancy
#require_standard_axioms DKInequality.exists_planeBlowup_xChart_differentialBasis
#require_standard_axioms DKInequality.exists_planeBlowup_tChart_differentialBasis

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldFirstResolutionCanonicalChart_pullback_wedge :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (σ₁ σ₂ : Γ(L.obj, ⊤)) (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)
    (V : (threefoldIntermediate o).affineOpens) (a b z : Γ(threefoldIntermediate o, V))
    (ha : a ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V)
    (hb : b ∈ (threefoldCenterIdeal o σ₁ σ₂ hσ).ideal V),
    let U := threefoldIntermediate o
    let W := threefoldFirstResolution o σ₁ σ₂ hσ
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let q := threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ
    letI : U.Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldIntermediateToField o⟩
    let O := blowupCanonicalChart J V.property hb ''ᵁ ⊤
    let e := blowupCanonicalChart_image_le J V.property hb
    let dW := (W.universalDerivation k).d
    let dU := (U.universalDerivation k).d
    ((SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)).val.map
        (homOfLE e).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _)
          (threefoldFirstResolutionCanonicalMap o σ₁ σ₂ hσ)).app V.val
          (wedgeSection (U.relativeDifferentials k) V.val ![dU b, dU a, dU z])) =
      q.appLE V.val O e b • wedgeSection (W.relativeDifferentials k) O
        ![dW (q.appLE V.val O e b), dW (blowupCanonicalChartSlope J V.property ha hb),
          dW (q.appLE V.val O e z)]

#require_standard_axioms DKInequality.blowupCanonicalChart_exceptionalIdeal
#require_standard_axioms DKInequality.threefoldCenterIdeal_exists_local_differentialFrame
#require_standard_axioms DKInequality.gradedSymmetricAlgebraPullbackIso_pullbackSections_degreeOne
#require_standard_axioms DKInequality.threefoldCenterIdeal_exists_local_blowupDifferentialFrames

open Polynomial KaehlerDifferential in
open scoped Pointwise in
#require_theorem DKInequality.smoothPlaneBlowup_affineTopDifferentialMap_range :
    ∀ {F T : Type u} [Field F] [CommRing T] [Algebra F T] [Algebra F[X][X] T],
      SmoothPlaneBlowupDifferentialFrames F T →
      let R₀ := F[X][X]
      let t : F[X] := X
      let J := (elementaryCenter t).map (algebraMap R₀ T)
      let a := algebraMap R₀ T X
      let b := algebraMap R₀ T (C t)
      let Xa := J.affineBlowup a (Localization.Away a)
      let Xb := J.affineBlowup b (Localization.Away b)
      letI : Algebra F Xa := ((algebraMap T Xa).comp (algebraMap F T)).toAlgebra
      letI : Algebra F Xb := ((algebraMap T Xb).comp (algebraMap F T)).toAlgebra
      letI : IsScalarTower F T Xa := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      letI : IsScalarTower F T Xb := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      LinearMap.range (affineTopDifferentialMap (k := F) (R := T) (A := Xa) 3) =
          J.map (algebraMap T Xa) • (⊤ : Submodule Xa (⋀[Xa]^3 Ω[Xa⁄F])) ∧
        LinearMap.range (affineTopDifferentialMap (k := F) (R := T) (A := Xb) 3) =
          J.map (algebraMap T Xb) • (⊤ : Submodule Xb (⋀[Xb]^3 Ω[Xb⁄F]))

#require_theorem DKInequality.threefoldStrictTransformι_ker :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
    let J := threefoldCenterIdeal o a b hab
    let i := threefoldExceptionalProductι o
    let V := (pullback.fst i J.blowupToBase ≫ i) ⁻¹ᵁ J.support.compl
    (threefoldStrictTransformι o a b hab).ker = (V.ι ≫ pullback.snd i J.blowupToBase).ker

#require_theorem DKInequality.threefoldStrictTransform_totalTransform :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
    let J := threefoldCenterIdeal o a b hab
    (threefoldExceptionalProductι o).ker.comap J.blowupToBase =
      (J.comap J.blowupToBase) * (threefoldStrictTransformι o a b hab).ker

#require_theorem DKInequality.threefoldStrictTransform_isEffectiveCartier :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) {L : InvertibleSheaf (threefoldExceptional o)}
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤),
    ∀ [IsIntegral S] [SmoothOfRelativeDimension 2 p],
      @Scheme.IsProjectiveOver k _ S ⟨p⟩ →
      (threefoldStrictTransformι o a b hab).ker.IsEffectiveCartier

#require_theorem DKInequality.threefoldTargetExceptional_isPullback :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    IsPullback (threefoldTargetExceptionalι o m a b hV)
      (threefoldTargetExceptionalProjection o m a b hV)
      (threefoldTargetProjection o m a b hV) (threefoldExceptionalι o)

#require_theorem DKInequality.threefoldTargetCenterProjection_isIso :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤ →
    IsIso (threefoldTargetCenterProjection o m a b hV)

#require_theorem DKInequality.threefoldTargetCenter_smooth :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤ →
    ∀ [SmoothOfRelativeDimension 2 p],
      SmoothOfRelativeDimension 1 (threefoldTargetCenterι o m a b hV ≫
        threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o ≫ p)

#require_theorem DKInequality.threefoldTargetCenterIdeal_affine_regularPair :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤ →
    ∀ y : threefoldTargetCenter o m a b hV,
      let Y := threefoldTarget o m a b hV
      ∃ U : Y.affineOpens, threefoldTargetCenterι o m a b hV y ∈ U.val ∧
        ∃ t z : Γ(Y, U), (threefoldTargetExceptionalι o m a b hV).ker.ideal U = Ideal.span {t} ∧
          (threefoldTargetCenterIdeal o m a b hV).ideal U = Ideal.span {t, z} ∧
          RingTheory.Sequence.IsWeaklyRegular Γ(Y, U) [t, z]

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
#require_theorem DKInequality.threefoldTargetCenter_exists_exceptionalChart_equation :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤ →
    ∀ y : threefoldExceptional o,
      let B := threefoldBlownUpBase o
      let E := threefoldExceptional o
      let i := threefoldExceptionalι o
      let V : FiniteLocallyFreeSheaf B := ⟨_, hV⟩
      let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
      let F := (QuasicoherentSheaf.pullback i).obj Q
      ∃ (U : B.affineOpens) (_ : i y ∈ U.val)
        (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
          U.val),
        (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t} ∧
        let U' := affinePreimageChart i (⟨U.val, U.property⟩ : B.AffineZariskiSite)
        let T := Γ(E, U'.toOpens)
        ∃ (v : Module.Basis (Fin 2) Γ(B, U.val) Γ(Q.obj, U.val))
          (w : Module.Basis (Fin 2) T Γ(F.obj, U'.toOpens)),
          (∀ j, w j = pullbackQuasicoherentSection i Q (v j)) ∧
          (threefoldTargetCenterExceptionalι o m a b hV).ker.comap
              (threefoldTargetExceptionalPolynomialChartι o m a b hV U' w 1) =
            Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({X} : Set T[X])).map
              (Scheme.ΓSpecIso (.of T[X])).inv.hom)

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
open scoped nonZeroDivisors in
#require_theorem DKInequality.threefoldTargetCenter_exists_ambientChart_equation :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤ →
    ∀ y : threefoldTargetCenter o m a b hV,
      let B := threefoldBlownUpBase o
      let V : FiniteLocallyFreeSheaf B := ⟨_, hV⟩
      let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
      ∃ (U : B.AffineZariskiSite) (t : Γ(B, U.toOpens))
        (v : Module.Basis (Fin 2) Γ(B, U.toOpens) Γ(Q.obj, U.toOpens)),
        t ∈ Γ(B, U.toOpens)⁰ ∧ (threefoldExceptionalIdeal o).ideal ⟨U.toOpens, U.property⟩ = Ideal.span {t} ∧
        let R := Γ(B, U.toOpens)
        let θ := threefoldTargetPolynomialChartι o m a b hV U v 1
        threefoldTargetCenterι o m a b hV y ∈ θ.opensRange ∧
        (threefoldTargetCenterIdeal o m a b hV).comap θ =
          Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, X} : Set R[X])).map
            (Scheme.ΓSpecIso (.of R[X])).inv.hom)

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
open scoped nonZeroDivisors in
#require_theorem DKInequality.threefoldTargetCenterBlowup_graphChart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    {R : Type u} [CommRing R] (t : R), t ∈ R⁰ →
    ∀ (θ : Spec (.of R[X]) ⟶ threefoldTarget o m a b hV) [IsOpenImmersion θ],
      (threefoldTargetCenterIdeal o m a b hV).comap θ =
        Scheme.IdealSheafData.ofIdealTop ((Ideal.span ({C t, X} : Set R[X])).map
          (Scheme.ΓSpecIso (.of R[X])).inv.hom) →
      let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
      let q := projectiveLine R ↘ Spec (.of R)
      let U := elementaryGraphInvertibleOpen t
      let g := elementaryGraphOnInvertibleOpenOverBase t
      let h := elementaryGraphOnInvertibleOpenOverBase_over t
      ∃ ℓ : graphClosure f q U g h ⟶ (threefoldTargetCenterIdeal o m a b hV).blowup,
        IsPullback (graphClosureFst f q U g h) ℓ θ (threefoldTargetCenterIdeal o m a b hV).blowupToBase

section ScaledChart

open Polynomial
local notation "G[" R "]" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

#require_theorem DKInequality.projectiveLine_polynomialChartι_comp_scaled :
  ∀ {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (f : G[R] →+*ᵍ G[S])
    (hf : HomogeneousIdeal.irrelevant G[S] ≤ (HomogeneousIdeal.irrelevant G[R]).map f)
    (c : Fin 2 → Sˣ),
    (∀ i, f (projectiveLine.coord R i) = algebraMap S _ (c i : S) * projectiveLine.coord S i) →
    (∀ a, f (algebraMap R _ a) = algebraMap S _ (φ a)) → ∀ j : Fin 2,
    projectiveLine.polynomialChartι S j ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : S →+* S[X]).comp φ)
        (C ((c j.rev : S) * ↑(c j)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R j

#require_theorem DKInequality.projectiveLine_polynomialChartι_comp_linearIso :
  ∀ {R : Type u} [CommRing R] (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) (c : Fin 2 → Rˣ),
    (∀ i, e (Pi.single i 1) = (c i : R) • (Pi.single i 1 : Fin 2 → R)) → ∀ j : Fin 2,
    projectiveLine.polynomialChartι R j ≫ (Proj.symmetricAlgebraMapIso R e).hom =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (C : R →+* R[X])
        (C ((c j.rev : R) * ↑(c j)⁻¹) * X))) ≫ projectiveLine.polynomialChartι R j

#require_theorem DKInequality.projectiveLine_polynomialChartι_comp_baseChangeProjection :
  ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (l : Fin 2),
    projectiveLine.polynomialChartι S l ≫ projectiveLine.baseChangeProjection R S =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R S))) ≫
        projectiveLine.polynomialChartι R l

end ScaledChart

open KaehlerDifferential TauCeti in
#require_theorem DKInequality.affineCanonicalSpecMap_eq_tilde :
  ∀ (k : Type u) [CommRing k] (R : CommRingCat.{u}) [Algebra k R] (S : CommRingCat.{u}) [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] (n : ℕ),
    canonicalPullbackMap k (affineCanonicalSpecMap R S) n =
      (affineCanonicalPullbackSheafIso k R S n).hom ≫
        tilde.map ((ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S)
          ((ModuleCat.of R Ω[R⁄k]).exteriorPower n)).hom ≫
          ModuleCat.ofHom (affineTopDifferentialMap (k := k) (R := R) (A := S) n)) ≫
        (affineCanonicalSheafIso k S n).hom

open TauCeti in
#require_theorem DKInequality.canonicalPullbackMap_openAffineSquare :
  ∀ (k : Type u) [CommRing k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (q : X ⟶ Y) [q.IsOver (Spec (.of k))]
    (R S : CommRingCat.{u}) [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (i : Spec S ⟶ X) [i.IsOver (Spec (.of k))] [IsOpenImmersion i]
    (j : Spec R ⟶ Y) [j.IsOver (Spec (.of k))] [IsOpenImmersion j],
    i ≫ q = affineCanonicalSpecMap R S ≫ j → ∀ n : ℕ,
    let WY := (SheafOfModules.exteriorPower Y.sheaf n).obj (Y.relativeDifferentials k)
    let WX := (SheafOfModules.exteriorPower X.sheaf n).obj (X.relativeDifferentials k)
    let M := (ModuleCat.of R (KaehlerDifferential k R)).exteriorPower n
    ∃ e₁ : (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback q).obj WY) ≅
        tilde ((ModuleCat.extendScalars (algebraMap R S)).obj M),
      ∃ e₂ : (Scheme.Modules.pullback i).obj WX ≅
          tilde ((ModuleCat.of S (KaehlerDifferential k S)).exteriorPower n),
        (Scheme.Modules.pullback i).map (canonicalPullbackMap k q n) ≫ e₂.hom =
          e₁.hom ≫ tilde.map ((ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).hom ≫
            ModuleCat.ofHom (affineTopDifferentialMap (k := k) (R := R) (A := S) n))

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldBundleDualInclusion_pullback_comp_trivialization :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    (QuasicoherentSheaf.pullback (threefoldTransformOpen o).ι).map
        (threefoldBundleDualInclusion o m a b hV) ≫
      (pullbackThreefoldKernelDualIsoFree o (threefoldExceptionalTwist o m) a b hV).hom =
      (pullbackThreefoldAmbientDualIsoFree o).hom

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldOpenTransformMap_factor :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
    let bMap := threefoldBaseBlowupMap o ≫ p
    let B := threefoldBlownUpBase o
    let D := (threefoldTransformOpen o).toScheme
    let j := (threefoldTransformOpen o).ι
    let V : FiniteLocallyFreeSheaf B := ⟨_, hV⟩
    let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
    let A := threefoldTargetAlgebra o m a b hV
    let hr := isPullback_morphismRestrict A.obj.relativeProjToBase (threefoldTransformOpen o)
    let hs := isPullback_relativeProjOpenRestrictionMap A j
    threefoldOpenTransformMap o m a b hV =
      (hr.isoPullback ≪≫ hs.isoPullback.symm ≪≫
        relativeProjIsoOfGradedIso (gradedSymmetricAlgebraPullbackIso j Q).symm ≪≫
        threefoldProjectivizedDualInclusionOnOpen o m a b hV ≪≫
        relativeProjIsoOfGradedIso ((gradedSymmetricAlgebra D).mapIso
          (pullbackThreefoldAmbientDualIsoFree o)) ≪≫
        (freeRankTwoRelativeProjIsoThreefoldProduct (j ≫ bMap)).val).hom ≫
      projectiveSpaceProductMap bMap j 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
open Polynomial in
#require_theorem DKInequality.threefoldProjectivizedDualInclusionOnOpen_cartierChart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (U : (threefoldBlownUpBase o).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b) U.val),
    (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t} →
    let B := threefoldBlownUpBase o
    let D := (threefoldTransformOpen o).toScheme
    let j := (threefoldTransformOpen o).ι
    let V : FiniteLocallyFreeSheaf B := ⟨_, hV⟩
    let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
    let Q₀ := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o))
    ∃ (hW : IsAffineOpen (j ⁻¹ᵁ U.val)),
      let W : D.AffineZariskiSite := ⟨_, hW⟩
      let R := Γ(D, W.toOpens)
      let F₀ := (QuasicoherentSheaf.pullback j).obj Q₀
      let F := (QuasicoherentSheaf.pullback j).obj Q
      let A₀ := (gradedSymmetricAlgebra D).obj F₀
      let A := (gradedSymmetricAlgebra D).obj F
      ∃ (v₀ : Module.Basis (Fin 2) Γ(B, U.val) Γ(Q₀.obj, U.val))
        (v : Module.Basis (Fin 2) Γ(B, U.val) Γ(Q.obj, U.val))
        (w₀ : Module.Basis (Fin 2) R Γ(F₀.obj, W.toOpens))
        (w : Module.Basis (Fin 2) R Γ(F.obj, W.toOpens)) (t : Rˣ),
        (∀ l, w₀ l = pullbackQuasicoherentSection j Q₀ (v₀ l)) ∧
        (∀ l, w l = pullbackQuasicoherentSection j Q (v l)) ∧
        (t : R) = j.app U.val c.t ∧ ∀ l : Fin 2,
          let u : Fin 2 → Rˣ := fun n ↦ if n = 0 then 1 else t
          projectiveLine.polynomialChartι R l ≫ (symmetricBasisProjIso F W w).inv ≫
            A.obj.relativeProjCover.f W ≫ (threefoldProjectivizedDualInclusionOnOpen o m a b hV).hom =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C : R →+* R[X])
            (Polynomial.C ((u l.rev : R) * (((u l)⁻¹ : Rˣ) : R)) * (Polynomial.X : R[X])))) ≫
              projectiveLine.polynomialChartι R l ≫
              (symmetricBasisProjIso F₀ W w₀).inv ≫ A₀.obj.relativeProjCover.f W

#require_theorem DKInequality.localizedCanonicalBlowupChart_toBase :
  ∀ {U : Scheme.{u}} (J : U.IdealSheafData) {V : U.affineOpens} (hV : IsAffineOpen V.val)
    {b : Γ(U, V)} (hb : b ∈ J.ideal V) (t : Γ(U, V)),
    localizedCanonicalBlowupChart J hV hb t ≫ J.blowupToBase =
      Spec.algebraMap (Localization.Away t) (localizedCanonicalBlowupChartRing J b t) ≫
        localizedCanonicalBaseChart hV t

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
open Polynomial in
#require_theorem DKInequality.threefoldOpenTransformMap_cartierChart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (U : (threefoldBlownUpBase o).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b) U.val)
    (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}),
    let B := threefoldBlownUpBase o
    let D := (threefoldTransformOpen o).toScheme
    let j := (threefoldTransformOpen o).ι
    let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual
      (⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩ : FiniteLocallyFreeSheaf B))
    let F := (QuasicoherentSheaf.pullback j).obj Q
    let F₀ := (QuasicoherentSheaf.pullback j).obj ((FiniteLocallyFreeSheaf.toQuasicoherent B).obj
      (FiniteLocallyFreeSheaf.dual (threefoldAmbientBundle o)))
    let V : B.AffineZariskiSite := ⟨U.val, U.property⟩
    let W := affinePreimageChart j V
    let T := Γ(D, W.toOpens)
    ∃ (v : Module.Basis (Fin 2) Γ(B, U.val) Γ(Q.obj, U.val))
      (w : Module.Basis (Fin 2) T Γ(F.obj, W.toOpens))
      (w₀ : Module.Basis (Fin 2) T Γ(F₀.obj, W.toOpens)) (t : Tˣ),
      (t : T) = j.app U.val c.t ∧ ∀ l : Fin 2,
        IsPullback (threefoldOpenTargetPolynomialChartι o m a b hV V w l)
          (polynomialCartierComplement (threefoldExceptionalIdeal o) U c.t hI)
          (threefoldTargetTransformOpen o m a b hV).ι (threefoldTargetPolynomialChartι o m a b hV V v l) ∧
        let u : Fin 2 → Tˣ := fun n ↦ if n = 0 then 1 else t
        threefoldOpenTargetPolynomialChartι o m a b hV V w l ≫ threefoldOpenTransformMap o m a b hV =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C : T →+* T[X])
            (Polynomial.C ((u l.rev : T) * (((u l)⁻¹ : Tˣ) : T)) * (Polynomial.X : T[X])))) ≫
              projectiveLine.polynomialChartι T l ≫ (symmetricBasisProjIso F₀ W w₀).inv ≫
              ((gradedSymmetricAlgebra D).obj F₀).obj.relativeProjCover.f W ≫
              threefoldOpenAmbientProjectiveToIntermediate o

#require_theorem DKInequality.localizedCanonicalBlowupChart_exceptionalIdeal :
  ∀ {U : Scheme.{u}} (J : U.IdealSheafData) {V : U.affineOpens} (hV : IsAffineOpen V.val)
    (b t : Γ(U, V)) (hb : b ∈ J.ideal V),
    let T := Localization.Away t
    let D := localizedCanonicalBlowupChartRing J b t
    let i := localizedCanonicalBlowupChart J hV hb t
    (J.comap J.blowupToBase).comap i =
      Scheme.IdealSheafData.ofIdealTop
        ((((J.ideal V).map (algebraMap Γ(U, V) T)).map (algebraMap T D)).map
          (Scheme.ΓSpecIso (.of D)).inv.hom)

#require_theorem DKInequality.localizedCanonicalBlowupChart_exists_mem_range :
  ∀ {U : Scheme.{u}} (J : U.IdealSheafData) {V : U.affineOpens} (hV : IsAffineOpen V.val)
    {a b : Γ(U, V)}, J.ideal V = Ideal.span {a, b} →
    ∀ (t : Γ(U, V)) (x : J.blowup) (hx : J.blowupToBase x ∈ V.val),
    t ∉ (hV.primeIdealOf ⟨J.blowupToBase x, hx⟩).asIdeal →
    ∃ (d : Γ(U, V)) (hd : d ∈ J.ideal V), (d = a ∨ d = b) ∧
      x ∈ Set.range (localizedCanonicalBlowupChart J hV hd t)

#require_standard_axioms DKInequality.localizedCanonicalBlowupChart_image_of_planeFrames

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
#require_theorem DKInequality.exists_threefoldExample_resolutions :
    ∃ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
      σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧ SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      ∀ m : ℕ, 0 < m →
      ∃ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
        (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
          (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
        (hV : Scheme.Modules.isFiniteLocallyFree _
          (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
        let X := threefoldExampleSource σ
        let x := threefoldExampleSourceToComplex σ
        let W := threefoldFirstResolution o a b hab
        let u := threefoldFirstResolutionToIntermediate o a b hab
        let w := u ≫ threefoldIntermediateToField o
        let Y := threefoldExampleTarget σ o m a b hV
        let y := threefoldExampleTargetToComplex σ o m a b hV
        let J := threefoldTargetCenterIdeal o m a b hV
        let K := threefoldCenterIdeal o a b hab
        IsIntegral X ∧ SmoothOfRelativeDimension 3 x ∧ @Scheme.IsProjectiveOver ℂ _ X ⟨x⟩ ∧
        IsIntegral Y ∧ SmoothOfRelativeDimension 3 y ∧ @Scheme.IsProjectiveOver ℂ _ Y ⟨y⟩ ∧
        IsIntegral W ∧ SmoothOfRelativeDimension 3 w ∧ @Scheme.IsProjectiveOver ℂ _ W ⟨w⟩ ∧
        IsModification (threefoldFirstResolutionToSource o a b hab) ∧
        threefoldFirstResolutionToSource o a b hab ≫ x = w ∧
        ∃ (q : W ⟶ Y) (d : W ≅ J.blowup), IsModification q ∧ q ≫ y = w ∧ d.hom ≫ J.blowupToBase = q ∧
          J.comap q = (threefoldStrictTransformι o a b hab).ker ∧
          K.comap u = (J.blowupMap (threefoldTargetExceptionalι o m a b hV)).ker.comap d.hom ∧
          (threefoldExceptionalIdeal o).comap (q ≫ threefoldTargetProjection o m a b hV) =
            J.comap q * K.comap u

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_smooth_abelian_incidences :
    let a := fourfoldAbelianBase.toOver.hom
    ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f ∧
      TransverseVertices f ∧ Nonempty (vertexIdeal f).subscheme ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme ∧
      SmoothOfRelativeDimension 4 ((rankOneLocus f).ι ≫ (determinantalIdeal f).subschemeι ≫ a) ∧
      SmoothOfRelativeDimension 4 (imageIncidenceToBase a f ≫ a) ∧
      SmoothOfRelativeDimension 4 (rowIncidenceToBase a f ≫ a) ∧
      @Scheme.IsProjectiveOver ℂ _ (abelianImageIncidence f) ⟨imageIncidenceToBase a f ≫ a⟩ ∧
      @Scheme.IsProjectiveOver ℂ _ (abelianRowIncidence f) ⟨rowIncidenceToBase a f ≫ a⟩

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_simultaneous_resolution :
    let a := fourfoldAbelianBase.toOver.hom
    ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f ∧
      TransverseVertices f ∧ Nonempty (vertexIdeal f).subscheme ∧
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme ∧
      ∀ z : (vertexIdeal f).subscheme, ∃ W : fourfoldAbelianBase.toScheme.Opens,
        (vertexIdeal f).subschemeι z ∈ W ∧ IncidenceComponent a f W ∧
        let U := simultaneousComponentOpen a f W
        let s := U.ι ≫ simultaneousToImage a f ≫ imageIncidenceToBase a f ≫ a
        let p := simultaneousComponentToImage a f W
        let q := simultaneousComponentToRow a f W
        IsIntegral U.toScheme ∧ SmoothOfRelativeDimension 4 s ∧
        @Scheme.IsProjectiveOver ℂ _ U.toScheme ⟨s⟩ ∧
        IsModification p ∧ IsModification q ∧
        p ≫ (imageIncidenceToBase a f ⁻¹ᵁ W).ι ≫ imageIncidenceToBase a f ≫ a = s ∧
        q ≫ (rowIncidenceToBase a f ⁻¹ᵁ W).ι ≫ rowIncidenceToBase a f ≫ a = s ∧
        (componentVertexIdeal a f W).IsEffectiveCartier ∧
        IsModification (componentCenterIdeal a f W).blowupToBase ∧
        IsIntegral (componentCenterIdeal a f W).blowup ∧
        IsModification (componentStrictCenterIdeal a f W).blowupToBase ∧
        IsIntegral (componentCommonRoof a f W) ∧ IsModification (componentCommonRoofToRow a f W) ∧
        let I := componentCenterIdeal a f W
        let J := componentStrictCenterIdeal a f W
        ∃ r : componentCommonRoof a f W ⟶ I.blowup, IsModification r ∧
          r ≫ I.blowupToBase = J.blowupToBase ≫ p ∧
          (I.comap I.blowupToBase).comap r =
            (componentVertexIdeal a f W).comap J.blowupToBase * J.comap J.blowupToBase

#require_standard_axioms DKInequality.abelian_surface_section_connected
#require_standard_axioms DKInequality.threefoldFirstResolution_targetBlowup_divisors

#require_theorem DKInequality.exists_smooth_threefoldSurface :
  ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧
    Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
    Nonempty (threefoldSurface σ) ∧
    SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
    @Scheme.IsProjectiveOver ℂ _ (threefoldSurface σ) ⟨threefoldSurfaceToComplex σ⟩

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_matrix_both_strata_nonempty :
  let a := fourfoldAbelianBase.toOver.hom
  ∃ f : SectionMatrix fourfoldHyperplane, HasDualEntryDerivations f ∧
    TransverseVertices f ∧ Nonempty (vertexIdeal f).subscheme ∧
    IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme ∧
    SmoothOfRelativeDimension 4 ((rankOneLocus f).ι ≫ (determinantalIdeal f).subschemeι ≫ a) ∧
    ∀ z : (vertexIdeal f).subscheme, ∃ V : fourfoldAbelianBase.toScheme.affineOpens,
      (vertexIdeal f).subschemeι z ∈ V.val ∧
      ∃ g : (firstImageBlowupOpen ℂ a f V).toScheme ⟶ LocalFourfold.imageChartBlowupS ℂ,
        Etale g

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.abelian_matrix_vertex_nonempty :
  ∀ f : SectionMatrix fourfoldHyperplane, Nonempty (vertexIdeal f).subscheme

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_matrix_with_vertices :
  ∃ f : SectionMatrix fourfoldHyperplane, TransverseVertices f ∧
    Nonempty (vertexIdeal f).subscheme ∧
    IsFinite ((vertexIdeal f).subschemeι ≫ fourfoldAbelianBase.toOver.hom) ∧
    IsReduced (vertexIdeal f).subscheme

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_matrix_transverse_vertices :
  ∃ f : SectionMatrix fourfoldHyperplane, TransverseVertices f ∧
    IsFinite ((vertexIdeal f).subschemeι ≫ fourfoldAbelianBase.toOver.hom) ∧
    IsReduced (vertexIdeal f).subscheme

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_power_with_matrix_jet_interpolation :
  let A := fourfoldAbelianBase.toScheme
  ∃ N : ℕ, 0 < N ∧ ∀ x : A, IsClosed ({x} : Set A) →
    ∃ (V : A.affineOpens) (hx : x ∈ V.val) (v : Γ((rightPow fourfoldHyperplane N).obj, V)),
      (rightPow fourfoldHyperplane N).obj.nonvanishingLocus v = V.val ∧
      let P := (V.property.primeIdealOf ⟨x, hx⟩).asIdeal
      ∀ b : Fin 2 → Fin 3 → Γ(A, V) ⧸ P ^ 2,
      ∃ (f : SectionMatrix (rightPow fourfoldHyperplane N)) (r : Fin 2 → Fin 3 → Γ(A, V)),
        ∀ i j, (f i j).app V (1 : Γ(A, V)) = r i j • v ∧
          Ideal.Quotient.mk (P ^ 2) (r i j) = b i j

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_power_with_prescribed_transverse_vertex :
  let A := fourfoldAbelianBase.toScheme
  ∃ N : ℕ, 0 < N ∧ ∀ x : A, IsClosed ({x} : Set A) →
    ∃ (f : SectionMatrix (rightPow fourfoldHyperplane N))
      (W : A.affineOpens) (hx : x ∈ W.val),
      (vertexIdeal f).ideal W = (W.property.primeIdealOf ⟨x, hx⟩).asIdeal

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.transverseVertices_iff_finite_reduced :
  ∀ {A : Scheme} {k : Type} [Field k] (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] {L : InvertibleSheaf A} (f : SectionMatrix L),
    TransverseVertices f ↔
      IsFinite ((vertexIdeal f).subschemeι ≫ a) ∧ IsReduced (vertexIdeal f).subscheme

#require_standard_axioms DKInequality.ProjectiveFourfold.TransverseVertices.exists_etale_firstImageBlowup
#require_standard_axioms DKInequality.threefoldAmbientTransformGraph_iso_blowup_of_inverse_charts
open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.mem_support_abelianHorizontalProductVertex_iff :
  ∀ x : fourfoldAbelianBase.toScheme,
    x ∈ (vertexIdeal abelianHorizontalProductMatrix).support ↔
      ∃ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3),
        ∀ j, abelianProductFactor (e j) x ∈
          (sectionZeroIdeal _ (ellipticHorizontalMatrix j.1 j.2)).support

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.ellipticHorizontalZeroScheme_finite :
  ∀ c : ℂ, IsFinite ((sectionZeroIdeal _ (ellipticHorizontalSection c)).subschemeι ≫
    baseEllipticCurve.toOver.hom)

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.ellipticHorizontalZeroScheme_reduced :
  ∀ i : Fin 6, IsReduced (sectionZeroIdeal _ (ellipticHorizontalSection (i.val : ℂ))).subscheme

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.abelianHorizontalProductVertex_finite :
  IsFinite ((vertexIdeal abelianHorizontalProductMatrix).subschemeι ≫ fourfoldAbelianBase.toOver.hom)

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.abelianHorizontalProductVertex_reduced :
  IsReduced (vertexIdeal abelianHorizontalProductMatrix).subscheme

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.abelianHorizontalProductVertex_nonempty :
  Nonempty (vertexIdeal abelianHorizontalProductMatrix).subscheme

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.abelianHorizontalProductVertex_exists_etale_firstImageBlowup :
  ∀ z : (vertexIdeal abelianHorizontalProductMatrix).subscheme,
    ∃ V : fourfoldAbelianBase.toScheme.affineOpens,
      (vertexIdeal abelianHorizontalProductMatrix).subschemeι z ∈ V.val ∧
      ∃ g : (firstImageBlowupOpen ℂ fourfoldAbelianBase.toOver.hom abelianHorizontalProductMatrix V).toScheme ⟶
        LocalFourfold.imageChartBlowupS ℂ,
        Etale g

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.vertexIdeal_abelianHorizontalProductMatrix_eq_iInf :
  vertexIdeal abelianHorizontalProductMatrix =
    ⨅ e : (Fin 2 × Fin 3) ≃ (Fin 2 × Fin 3), ⨆ j,
      (sectionZeroIdeal _ (ellipticHorizontalMatrix j.1 j.2)).comap (abelianProductFactor (e j))

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
#require_theorem DKInequality.threefoldAmbientTransformGraph_targetCenterBlowup_chart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (U : (threefoldBlownUpBase o).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (_ : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}),
    let R := Γ(threefoldBlownUpBase o, U.val)
    let f := Spec.algebraMap R R[X]
    let q := projectiveLine R ↘ Spec (.of R)
    let U' := elementaryGraphInvertibleOpen c.t
    let g := elementaryGraphOnInvertibleOpenOverBase c.t
    let hg := elementaryGraphOnInvertibleOpenOverBase_over c.t
    let J := threefoldTargetCenterIdeal o m a b hV
    let G := threefoldAmbientTransformGraph o m a b hV
    let pG := graphClosureFst (threefoldTargetAlgebra o m a b hV).obj.relativeProjToBase
      (threefoldAmbientProjectiveToBase o) (threefoldTargetTransformOpen o m a b hV)
      (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV)
    ∃ (θ : Spec (.of R[X]) ⟶ threefoldTarget o m a b hV) (_ : IsOpenImmersion θ),
      (∀ y : threefoldTargetCenter o m a b hV,
        threefoldExceptionalι o (threefoldTargetCenterProjection o m a b hV y) ∈ U.val →
        threefoldTargetCenterι o m a b hV y ∈ Set.range θ) ∧
      ∃ (ℓG : graphClosure f q U' g hg ⟶ G) (ℓJ : graphClosure f q U' g hg ⟶ J.blowup),
        IsPullback ℓG (graphClosureFst f q U' g hg) pG θ ∧
        IsPullback ℓJ (graphClosureFst f q U' g hg) J.blowupToBase θ

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
set_option maxHeartbeats 1200000 in
#require_theorem DKInequality.threefoldAmbientTransformGraph_inverse_models :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (U : (threefoldBlownUpBase o).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (_ : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}),
    let B := threefoldBlownUpBase o
    let Q₀ := threefoldAmbientDual o
    let V : FiniteLocallyFreeSheaf B :=
      ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩
    let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
    let Yopen := threefoldTargetTransformOpen o m a b hV
    let C₀ : B.AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let f := Spec.algebraMap R R[X]
    let q := projectiveLine R ↘ Spec (.of R)
    let U' := elementaryGraphInvertibleOpen c.t
    let g := elementaryGraphOnInvertibleOpenOverBase c.t
    let hg := elementaryGraphOnInvertibleOpenOverBase_over c.t
    let G := threefoldAmbientTransformGraph o m a b hV
    let F := graphClosureSnd (threefoldTargetAlgebra o m a b hV).obj.relativeProjToBase
      (threefoldAmbientProjectiveToBase o) Yopen (threefoldOpenTransformToAmbient o m a b hV)
      (threefoldOpenTransformToAmbient_over o m a b hV)
    ∃ (v₀ : Module.Basis (Fin 2) R Γ(Q₀.obj, U.val))
      (v : Module.Basis (Fin 2) R Γ(Q.obj, U.val))
      (ℓ : graphClosure f q U' g hg ⟶ G) (r : Spec (.of R[X]) ⟶ G),
      let θ := fun l ↦ projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀
      let ρ := threefoldReversedTargetChart o m a b hV C₀ v
      Scheme.Modules.Hom.app (threefoldBundleDualInclusion o m a b hV).hom U.val (v₀ 1) = c.t • v 1 ∧
      IsPullback ℓ (graphClosureFst f q U' g hg) F (θ 0) ∧
      ℓ ≫ threefoldAmbientTransformGraphToTarget o m a b hV = graphClosureSnd f q U' g hg ≫ ρ ∧
      IsPullback r (𝟙 _) F (θ 1) ∧
      r ≫ threefoldAmbientTransformGraphToTarget o m a b hV = elementaryGraphRegularChartMap c.t ≫ ρ

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
set_option maxHeartbeats 1200000 in
#require_theorem DKInequality.threefoldOpenTransformToAmbient_inverse_cartierChart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (U : (threefoldBlownUpBase o).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (hI : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}),
    let B := threefoldBlownUpBase o
    let D := (threefoldTransformOpen o).toScheme
    let j₀ := (threefoldTransformOpen o).ι
    let Q₀ := threefoldAmbientDual o
    let V : FiniteLocallyFreeSheaf B :=
      ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩
    let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
    let Yopen := threefoldTargetTransformOpen o m a b hV
    let C₀ : (B).AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let T := Γ(D, j₀ ⁻¹ᵁ U.val)
    let φ := ((j₀).app U.val).hom
    let i := polynomialCartierComplement (threefoldExceptionalIdeal o) U c.t hI
    ∃ (v₀ : Module.Basis (Fin 2) R Γ((Q₀).obj, U.val))
      (v : Module.Basis (Fin 2) R Γ((Q).obj, U.val)) (t : Tˣ),
      (t : T) = φ c.t ∧ ∀ l : Fin 2,
      ∃ d : Spec (.of T[X]) ⟶ (Yopen).toScheme,
        IsPullback d i (threefoldOpenTransformToAmbient o m a b hV)
          (projectiveLine.polynomialChartι R l ≫ threefoldAmbientProjectiveChart o C₀ v₀) ∧
        d ≫ (Yopen).ι =
          Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp φ)
            (C (if l = 0 then (↑t⁻¹ : T) else (t : T)) * X))) ≫
          threefoldTargetPolynomialChartι o m a b hV C₀ v l

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
#require_theorem DKInequality.threefoldAmbientTransformGraph_regularChart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (U : (threefoldBlownUpBase o).affineOpens)
    (c : ElementaryKernelChart (threefoldExceptionalSectionRow o (threefoldExceptionalTwist o m) a b)
      U.val) (_ : (threefoldExceptionalIdeal o).ideal U = Ideal.span {c.t}),
    let B := threefoldBlownUpBase o
    let C₀ : B.AffineZariskiSite := ⟨U.val, U.property⟩
    let R := Γ(B, U.val)
    let V : FiniteLocallyFreeSheaf B :=
      ⟨threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b, hV⟩
    let Q := (FiniteLocallyFreeSheaf.toQuasicoherent B).obj (FiniteLocallyFreeSheaf.dual V)
    ∃ (v : Module.Basis (Fin 2) R Γ(Q.obj, U.val))
      (v₀ : Module.Basis (Fin 2) R Γ((threefoldAmbientDual o).obj, U.val))
      (ℓ : Spec (.of R[X]) ⟶ threefoldAmbientTransformGraph o m a b hV),
      let θ := threefoldTargetPolynomialChartι o m a b hV C₀ v 0
      IsPullback ℓ (𝟙 _) (threefoldAmbientTransformGraphToTarget o m a b hV) θ ∧
      ℓ ≫ graphClosureSnd (threefoldTargetAlgebra o m a b hV).obj.relativeProjToBase
        (threefoldAmbientProjectiveToBase o) (threefoldTargetTransformOpen o m a b hV)
        (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) =
        elementaryGraphRegularChartMap c.t ≫ threefoldAmbientProjectiveChart o C₀ v₀

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
#require_theorem DKInequality.threefoldAmbientTransformGraph_targetCenterBlowup_local :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (_ : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    (y : threefoldTargetCenter o m a b hV),
    let J := threefoldTargetCenterIdeal o m a b hV
    ∃ (U : (threefoldBlownUpBase o).affineOpens)
      (θ : Spec (.of (Γ(threefoldBlownUpBase o, U.val))[X]) ⟶ threefoldTarget o m a b hV)
      (_ : IsOpenImmersion θ),
      threefoldTargetCenterι o m a b hV y ∈ Set.range θ ∧
      Nonempty (pullback (threefoldAmbientTransformGraphToTarget o m a b hV) θ ≅
        pullback J.blowupToBase θ)

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldAmbientTransformGraph_iso_targetCenterBlowup :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (_ : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    let J := threefoldTargetCenterIdeal o m a b hV
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ J.blowup,
      e.hom ≫ J.blowupToBase = threefoldAmbientTransformGraphToTarget o m a b hV

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldAmbientTransformGraph_modifications :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    [SmoothOfRelativeDimension 2 p]
    (_ : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    IsModification (threefoldAmbientTransformGraphToTarget o m a b hV) ∧
      IsModification (threefoldAmbientTransformGraphToIntermediate o m a b hV)

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldAmbientTransformGraph_doubleBlowup :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    let G := threefoldAmbientTransformGraph o m a b hV
    let J := threefoldAmbientSourceCenterIdeal o a b hab
    let I := threefoldTargetCenterIdeal o m a b hV
    ∃ (u : G ≅ J.blowup) (q : G ≅ I.blowup),
      u.hom ≫ J.blowupToBase =
        graphClosureSnd (threefoldTargetAlgebra o m a b hV).obj.relativeProjToBase
          (threefoldAmbientProjectiveToBase o) (threefoldTargetTransformOpen o m a b hV)
          (threefoldOpenTransformToAmbient o m a b hV) (threefoldOpenTransformToAmbient_over o m a b hV) ∧
      q.hom ≫ I.blowupToBase = threefoldAmbientTransformGraphToTarget o m a b hV

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldAmbientTransformGraph_iso_firstResolution :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    ∃ e : threefoldAmbientTransformGraph o m a b hV ≅ threefoldFirstResolution o a b hab,
      e.hom ≫ threefoldFirstResolutionToIntermediate o a b hab =
        threefoldAmbientTransformGraphToIntermediate o m a b hV

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldExample_commonResolution :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] {m : ℕ} (_ : 0 < m),
    ∃ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
      (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
        (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
      let X := threefoldExampleSource σ
      let x := threefoldExampleSourceToComplex σ
      let W := threefoldFirstResolution o a b hab
      let w := threefoldFirstResolutionToIntermediate o a b hab ≫ threefoldIntermediateToField o
      let Y := threefoldExampleTarget σ o m a b hV
      let y := threefoldExampleTargetToComplex σ o m a b hV
      let J := threefoldTargetCenterIdeal o m a b hV
      IsIntegral X ∧ SmoothOfRelativeDimension 3 x ∧ @Scheme.IsProjectiveOver ℂ _ X ⟨x⟩ ∧
      IsIntegral Y ∧ SmoothOfRelativeDimension 3 y ∧ @Scheme.IsProjectiveOver ℂ _ Y ⟨y⟩ ∧
      IsIntegral W ∧ SmoothOfRelativeDimension 3 w ∧ @Scheme.IsProjectiveOver ℂ _ W ⟨w⟩ ∧
      IsModification (threefoldFirstResolutionToSource o a b hab) ∧
      threefoldFirstResolutionToSource o a b hab ≫ x = w ∧
      ∃ (q : W ⟶ Y) (d : W ≅ J.blowup), IsModification q ∧ q ≫ y = w ∧ d.hom ≫ J.blowupToBase = q

set_option backward.isDefEq.respectTransparency false in
#require_theorem DKInequality.threefoldExampleAmbientGraph_projective_modifications :
  ∀ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)] (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (_ : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    let G := threefoldAmbientTransformGraph o m a b hV
    let q := threefoldAmbientTransformGraphToTarget o m a b hV
    let y := threefoldExampleTargetToComplex σ o m a b hV
    let J := threefoldTargetCenterIdeal o m a b hV
    @Scheme.IsProjectiveOver ℂ _ G ⟨q ≫ y⟩ ∧
      IsModification (threefoldAmbientTransformGraphToIntermediate o m a b hV ≫
        threefoldIntermediateToSource o) ∧ IsModification q ∧
      ∃ e : G ≅ J.blowup, e.hom ≫ J.blowupToBase = q

set_option backward.isDefEq.respectTransparency false in
open TauCeti in
#require_theorem DKInequality.threefoldProductBlowupCanonicalMap_image_eq_exceptional :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
    [SmoothOfRelativeDimension 2 p],
    let U := threefoldProduct p
    let J := (threefoldPointIdeal o).comap (pullback.fst p (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)))
    let W := J.blowup
    let q := J.blowupToBase
    letI : U.Over (Spec (.of k)) := ⟨pullback.fst p (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫ p⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ pullback.fst p (TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k)) ≫ p⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let f : _ ⟶ N := canonicalPullbackMap k q 3
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g)

set_option backward.isDefEq.respectTransparency false in
open TauCeti in
#require_theorem DKInequality.threefoldTargetBlowupCanonicalMap_image_eq_exceptional :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
    (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (_hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
    [SmoothOfRelativeDimension 2 p],
    let U := threefoldTarget o m a b hV
    let J := threefoldTargetCenterIdeal o m a b hV
    let W := J.blowup
    let q := J.blowupToBase
    letI : U.Over (Spec (.of k)) := ⟨threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o ≫ p⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldTargetProjection o m a b hV ≫ threefoldBaseBlowupMap o ≫ p⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    let f : _ ⟶ N := canonicalPullbackMap k q 3
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g)

open TauCeti in
#require_theorem DKInequality.exists_threefoldExample_canonicalDifferences :
    ∃ (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
      σ ≠ 0 ∧ ∃ (_ : IsIntegral (threefoldSurface σ))
        (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      ∀ m : ℕ, 0 < m →
        ∃ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤)
          (hV : Scheme.Modules.isFiniteLocallyFree _
            (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b)),
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          let p := threefoldFirstResolutionToSource o a b hab
          let u := threefoldFirstResolutionToIntermediate o a b hab
          let K := threefoldCenterIdeal o a b hab
          let J := threefoldTargetCenterIdeal o m a b hV
          ∃ (q : W.scheme ⟶ Y.scheme) (d : W.scheme ≅ J.blowup)
            (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
            d.hom ≫ J.blowupToBase = q ∧ hF.sectionsIdealSheaf = K.comap u ∧
            CanonicalDifferenceAlong X Y W p q 2 F hF

open TauCeti in
#require_theorem DKInequality.exists_threefold_primeCanonicalDifference :
    ∃ (X Y W : SmoothProjectiveComplex 3) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q 2

set_option backward.isDefEq.respectTransparency false in
open TauCeti in
#require_theorem DKInequality.threefoldFirstResolutionCanonicalMap_image_eq_exceptional :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
    {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
    (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤) [SmoothOfRelativeDimension 2 p],
    let U := threefoldIntermediate o
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    let W := threefoldFirstResolution o σ₁ σ₂ hσ
    let q := threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ
    letI : U.Over (Spec (.of k)) := ⟨threefoldIntermediateToField o⟩
    letI : W.Over (Spec (.of k)) := ⟨q ≫ threefoldIntermediateToField o⟩
    let N : W.Modules := (SheafOfModules.exteriorPower W.sheaf 3).obj (W.relativeDifferentials k)
    let f : _ ⟶ N := threefoldFirstResolutionCanonicalMap o σ₁ σ₂ hσ
    let g : _ ⟶ N := idealAction (J.comap q) N
    @imageSubobject W.Modules _ _ N f (HasImages.has_image f) =
      @imageSubobject W.Modules _ _ N g (HasImages.has_image g)

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
#require_theorem DKInequality.threefoldFirstResolution_exists_canonicalFrameChart :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
    {L : InvertibleSheaf (threefoldExceptional o)} (σ₁ σ₂ : Γ(L.obj, ⊤))
    (hσ : L.obj.nonvanishingLocus σ₁ ⊔ L.obj.nonvanishingLocus σ₂ = ⊤)
    [SmoothOfRelativeDimension 2 p] (x : threefoldFirstResolution o σ₁ σ₂ hσ),
    threefoldFirstResolutionToIntermediate o σ₁ σ₂ hσ x ∈ Set.range (threefoldCenterι o σ₁ σ₂ hσ) →
    let U := threefoldIntermediate o
    let J := threefoldCenterIdeal o σ₁ σ₂ hσ
    ∃ (V : U.affineOpens) (a b t d : Γ(U, V)) (hd : d ∈ J.ideal V),
      (d = a ∨ d = b) ∧
      (let R := Γ(U, V)
       let T := Localization.Away t
       letI := (affineStructureMap (threefoldIntermediateToField o) V.val).hom.toAlgebra
       letI := (planePairMap (k := k) a b).toRingHom.toAlgebra
       (J.ideal V).map (algebraMap R T) =
         (elementaryCenter (X : k[X])).map (algebraMap k[X][X] T) ∧
         SmoothPlaneBlowupDifferentialFrames k T) ∧
      x ∈ Set.range (localizedCanonicalBlowupChart J V.property hd t)

#require_theorem DKInequality.isIso_canonicalPullbackMap_blowup_offCenter :
  ∀ {Y : Scheme.{u}} (J : Y.IdealSheafData) (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] (n : ℕ),
    let q := J.blowupToBase
    letI : J.blowup.Over (Spec (.of k)) := ⟨q ≫ (Y ↘ Spec (.of k))⟩
    letI : q.IsOver (Spec (.of k)) := ⟨rfl⟩
    IsIso ((Scheme.Modules.pullback (q ⁻¹ᵁ J.support.compl).ι).map (canonicalPullbackMap k q n))

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
#require_theorem DKInequality.threefoldOpenChartGraphDomainIso_comp :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)} (o : ThreefoldRationalPoint p)
    (U : (threefoldBlownUpBase o).affineOpens) (t : Γ(threefoldBlownUpBase o, U.val))
    (ht : (threefoldExceptionalIdeal o).ideal U = Ideal.span {t}),
    let j := (threefoldTransformOpen o).ι
    let R := Γ(threefoldBlownUpBase o, U.val)
    let T := Γ((threefoldTransformOpen o).toScheme, j ⁻¹ᵁ U.val)
    ∀ (c : Tˣ), (c : T) = j.app U.val t →
    (threefoldOpenChartGraphDomainIso o U t ht).hom ≫ elementaryGraphOnInvertibleOpenOverBase t =
      Spec.map (CommRingCat.ofHom (eval₂RingHom ((C : T →+* T[X]).comp (j.app U.val).hom)
        (C (((c)⁻¹ : Tˣ) : T) * (Polynomial.X : T[X])))) ≫ projectiveLine.polynomialChartι R 1

example (σ : LineSection threefoldSurfaceLine) (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    {L : InvertibleSheaf (threefoldExceptional o)} (a b : Γ(L.obj, ⊤))
    (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤) :
    (threefoldExampleFirstResolutionVariety σ o a b hab).scheme = threefoldFirstResolution o a b hab :=
  rfl

#require_theorem DKInequality.no_complex_embedding_of_exceptional :
  ∀ {n : ℕ} {X Y : SmoothProjectiveComplex n},
    HasComplexExceptional X → ¬ HasComplexExceptional Y → ¬ HasComplexDerivedEmbedding X Y

#require_theorem DKInequality.ThreefoldEulerComparison.square :
  ∀ {K P : Type*} [AddCommGroup K] [AddCommGroup P] {m : ℤ}
    {X Y : SmoothProjectiveComplex 3} {D : ThreefoldEulerData K P m},
    ThreefoldEulerComparison X Y D → ∀ {d : ℕ}, (∀ b c, (d : ℤ) ∣ D.intersection b c) →
    HasComplexDerivedEmbedding X Y → ∃ r : ZMod d, r ^ 2 = -(m : ZMod d)

#require_theorem DKInequality.threefold_primeDifference_for_sections :
  ∀ (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (t : ℕ)
    (a b : Γ((threefoldExceptionalTwist o t).obj, ⊤))
    (hab : (threefoldExceptionalTwist o t).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o t).obj.nonvanishingLocus b = ⊤),
    let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
    let X := threefoldSourceVariety σ
    let Y := threefoldTargetVariety σ o t a b hV hab
    let W := threefoldResolutionVariety σ o t a b hab
    let p := threefoldFirstResolutionToSource o a b hab
    let u := threefoldFirstResolutionToIntermediate o a b hab
    let K := threefoldCenterIdeal o a b hab
    let J := threefoldTargetCenterIdeal o t a b hV
    ∃ (q : W.scheme ⟶ Y.scheme) (d : W.scheme ≅ J.blowup)
      (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
      d.hom ≫ J.blowupToBase = q ∧ hF.sectionsIdealSheaf = K.comap u ∧
      CanonicalDifferenceAlong X Y W p q 2 F hF

#require_theorem DKInequality.paperThreefold_of_picard_and_euler :
  ∀ {K : Type*} [AddCommGroup K] (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (t : ℕ)
    (_ht : (t : ZMod 3) = 1)
    (a b : Γ((threefoldExceptionalTwist o t).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o t) a b))
    (hab : (threefoldExceptionalTwist o t).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o t).obj.nonvanishingLocus b = ⊤)
    (D : ThreefoldEulerData K (Additive (LineBundleClass (threefoldSurface σ))) (t : ℤ))
    (_C : ThreefoldEulerComparison (threefoldSourceVariety σ)
      (threefoldTargetVariety σ o t a b hV hab) D)
    (_hs : Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)))
    (ambient : LineBundleClass threefoldAbelianBase.toScheme →
      LineBundleClass threefoldAbelianBase.toScheme → ℤ)
    (_hres : ∀ x y, D.intersection
      (Additive.ofMul (LineBundleClass.pullback (threefoldSurfaceInclusion σ) x))
      (Additive.ofMul (LineBundleClass.pullback (threefoldSurfaceInclusion σ) y)) =
        3 * ambient x y), PaperThreefold

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.global_flag_identity :
  ∀ {k : Type} [Field k] {A : Scheme} {L : InvertibleSheaf A} [IsAlgClosed k]
    (a : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 6 a] [QuasiCompact a]
    (f : SectionMatrix L) [IsReduced (vertexIdeal f).subscheme]
    [IsFinite ((vertexIdeal f).subschemeι ≫ a)],
    (centerIdeal a f).comap (simultaneousToImage a f) =
      simultaneousVertexIdeal a f * strictCenterIdeal a f

#require_theorem DKInequality.projectiveProduct_canonicalClass :
  ∀ {n : ℕ} (X : SmoothProjectiveComplex n) (m : ℕ) (hx : ProjectiveProductGeometry X m),
    LineBundleClass.mk (projectiveProductVariety X m hx).canonicalLineBundle =
      LineBundleClass.pullback (pullback.fst X.toBase (projectiveSpaceMap ℂ m))
        (LineBundleClass.mk X.canonicalLineBundle) *
      LineBundleClass.pullback (pullback.snd X.toBase (projectiveSpaceMap ℂ m))
        (projectiveCanonicalClass m)

#require_theorem DKInequality.primeDifference_projectiveProduct :
  ∀ {n : ℕ} (X Y W : SmoothProjectiveComplex n)
    (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme)
    (hp : p ≫ X.toBase = W.toBase) (hq : q ≫ Y.toBase = W.toBase)
    (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
    CanonicalDifferenceAlong X Y W p q 1 F hF → ∀ m : ℕ,
    let Xm := projectiveProductVariety X m (projectiveProductGeometry X m)
    let Ym := projectiveProductVariety Y m (projectiveProductGeometry Y m)
    let Wm := projectiveProductVariety W m (projectiveProductGeometry W m)
    ∃ (Fm : Scheme.CartierDivisor Wm.scheme) (hFm : Fm.IsEffective),
      hFm.sectionsIdealSheaf =
        hF.sectionsIdealSheaf.comap (pullback.fst W.toBase (projectiveSpaceMap ℂ m)) ∧
      CanonicalDifferenceAlong Xm Ym Wm (projectiveProductVarietyMap p hp m)
        (projectiveProductVarietyMap q hq m) 1 Fm hFm

#require_theorem DKInequality.paperFourfoldProducts_of_exceptional_products :
  ∀ (X Y W : SmoothProjectiveComplex 4) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
    HasPrimeCanonicalDifference X Y W p q 1 →
    (∀ m, HasComplexExceptional (projectiveProductVariety X m (projectiveProductGeometry X m))) →
    (∀ m, ¬ HasComplexExceptional (projectiveProductVariety Y m (projectiveProductGeometry Y m))) →
    PaperFourfoldProducts

section
noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

open ThreefoldDerived in
#require_theorem DKInequality.ThreefoldDerived.structure_fiber_euler :
  ∀ (σ : LineSection threefoldSurfaceLine)
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    homEuler ℂ (structureObj σ) (fiber σ b) = 1

local instance (X : Scheme.{0}) : HasExt.{1} X.Modules := HasExt.standard X.Modules

open ThreefoldDerived in
#require_theorem DKInequality.ThreefoldDerived.section_self_ranks :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (_b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    ∃ u v : ℕ, CoherentDerived.PositiveExtRanks ℂ (sectionModule σ) (sectionModule σ)
      (1 + u) (u + v) v

open ThreefoldDerived in
#require_theorem DKInequality.ThreefoldDerived.section_fiber_euler :
  ∀ (σ : LineSection threefoldSurfaceLine)
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    homEuler ℂ (sectionObj σ) (fiber σ b) = -1
end

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.exists_abelian_fourfold_roof :
  ∃ (B : AbelianFourfoldModel) (q : B.W.scheme ⟶ B.Y.scheme),
    IsModification B.p ∧ IsModification q ∧ B.p ≫ B.X.toBase = B.W.toBase ∧
    q ≫ B.Y.toBase = B.W.toBase ∧ q ≫ B.π = B.μ ≫ B.bZ ∧
    B.D.comap q = B.E.comap B.μ * B.F ∧ B.F.IsEffectiveCartier

section
open KaehlerDifferential
open scoped Pointwise

#require_theorem DKInequality.ProjectiveFourfold.row_chart_range :
  ∀ {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    (x : Fin 4 → R) (a v z w : A)
    (_hx : algebraMap R A ∘ x = ![a, a*v, z, w])
    (b : Module.Basis (Fin 4) R Ω[R⁄k]) (_hb : ⇑b = D k R ∘ x)
    (d : Module.Basis (Fin 4) A Ω[A⁄k]) (_hd : ⇑d = D k A ∘ ![a, v, z, w]),
    LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := A) 4) =
      (Ideal.span {a} : Ideal A) • (⊤ : Submodule A (⋀[A]^4 Ω[A⁄k]))

#require_theorem DKInequality.ProjectiveFourfold.image_chart_range :
  ∀ {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    (x : Fin 4 → R) (a z w v : A)
    (_hx : algebraMap R A ∘ x = ![a, a*z, a*w, v])
    (b : Module.Basis (Fin 4) R Ω[R⁄k]) (_hb : ⇑b = D k R ∘ x)
    (d : Module.Basis (Fin 4) A Ω[A⁄k]) (_hd : ⇑d = D k A ∘ ![a, z, w, v]),
    LinearMap.range (affineTopDifferentialMap (k := k) (R := R) (A := A) 4) =
      (Ideal.span {a} : Ideal A) ^ 2 • (⊤ : Submodule A (⋀[A]^4 Ω[A⁄k]))

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.universal_row_range :
  ∀ (k : Type) [Field k],
    LinearMap.range (affineTopDifferentialMap (k := k) (R := RowModel k)
      (A := SimultaneousChartRing k) 4) =
      (Ideal.span {flagScale k} : Ideal (SimultaneousChartRing k)) •
        (⊤ : Submodule _ (⋀[SimultaneousChartRing k]^4 Ω[SimultaneousChartRing k⁄k]))

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.universal_image_range :
  ∀ (k : Type) [Field k],
    letI : Algebra (LocalFourfold.ImageChartRing k) (SimultaneousChartRing k) :=
      (flagImageMap k).toRingHom.toAlgebra
    letI :=
      IsScalarTower.of_algebraMap_eq (R := k) (S := LocalFourfold.ImageChartRing k) (A := SimultaneousChartRing k) fun a ↦ ((flagImageMap k).commutes a).symm
    LinearMap.range (affineTopDifferentialMap (k := k) (R := LocalFourfold.ImageChartRing k)
      (A := SimultaneousChartRing k) 4) =
      (Ideal.span {flagScale k} : Ideal (SimultaneousChartRing k)) ^ 2 •
        (⊤ : Submodule _ (⋀[SimultaneousChartRing k]^4 Ω[SimultaneousChartRing k⁄k]))

#require_standard_axioms DKInequality.ProjectiveFourfold.canonical_image_on_chart
#require_standard_axioms DKInequality.ProjectiveFourfold.canonical_image_on_open
end

section FourfoldDiagram
open ProjectiveFourfold

variable (B : AbelianFourfoldModel)

example : B.X.scheme =
    (rowIncidenceToBase fourfoldAbelianBase.toOver.hom B.f ⁻¹ᵁ B.V).toScheme := rfl
example : B.Y.scheme = (componentCenterIdeal fourfoldAbelianBase.toOver.hom B.f B.V).blowup := rfl
example : B.W.scheme = componentCommonRoof fourfoldAbelianBase.toOver.hom B.f B.V := rfl
example : B.p = componentCommonRoofToRow fourfoldAbelianBase.toOver.hom B.f B.V := rfl
example : B.F = (componentStrictCenterIdeal fourfoldAbelianBase.toOver.hom B.f B.V).comap B.μ := rfl

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.prime_difference_of_images :
  ∀ (B : AbelianFourfoldModel), B.CanonicalImages → ∀ [IsIntegral B.F.subscheme],
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.prime_difference_of_connected_center :
  ∀ (B : AbelianFourfoldModel), B.CanonicalImages → ∀ [ConnectedSpace B.J.subscheme],
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.prime_difference_of_image_center_connected :
  ∀ (B : AbelianFourfoldModel), B.CanonicalImages → ∀ [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme],
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF

#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.products_of_images
#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.canonical_images :
  ∀ (B : AbelianFourfoldModel), B.CanonicalImages

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.incidence_canonical_images :
  ∀ (B : AbelianFourfoldModel),
    HasCanonicalImage B.U B.X B.bX B.bX_over B.E ∧
    HasCanonicalImage B.U B.Z B.bZ B.bZ_over (B.E ^ 2)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.blowup_canonical_image :
  ∀ (B : AbelianFourfoldModel), HasCanonicalImage B.Y B.Z B.π rfl B.D

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.strict_blowup_canonical_image :
  ∀ (B : AbelianFourfoldModel), HasCanonicalImage B.W B.U B.μ rfl B.F

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.F_smoothDimension :
  ∀ (B : AbelianFourfoldModel), SmoothOfRelativeDimension 3 (B.F.subschemeι ≫ B.W.toBase)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.F_nonempty :
  ∀ (B : AbelianFourfoldModel), Nonempty B.F.subscheme

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.F_reduced :
  ∀ (B : AbelianFourfoldModel), IsReduced B.F.subscheme

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.strict_inequalities :
  ∀ (B : AbelianFourfoldModel),
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (hq : q ≫ B.Y.toBase = B.W.toBase),
      IsModification B.p ∧ IsModification q ∧ q ≫ B.π = B.μ ≫ B.bZ ∧
      (∃ (F : Scheme.CartierDivisor B.W.scheme) (hF : F.IsEffective),
        hF.sectionsIdealSheaf = B.F ∧
        Nonempty ((Scheme.Modules.pullback q).obj B.Y.canonicalSheaf ≅
          (Scheme.Modules.pullback B.p).obj B.X.canonicalSheaf ⊗ F.sheaf) ∧
        ¬ Nonempty ((Scheme.Modules.pullback q).obj B.Y.canonicalSheaf ≅
          (Scheme.Modules.pullback B.p).obj B.X.canonicalSheaf)) ∧
      ∀ m : ℕ,
        let Xm := projectiveProductVariety B.X m (projectiveProductGeometry B.X m)
        let Ym := projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)
        let Wm := projectiveProductVariety B.W m (projectiveProductGeometry B.W m)
        let pm := projectiveProductVarietyMap B.p B.p_over m
        let qm := projectiveProductVarietyMap q hq m
        IsModification pm ∧ IsModification qm ∧
        ∃ (F : Scheme.CartierDivisor Wm.scheme) (hF : F.IsEffective),
          hF.sectionsIdealSheaf = B.F.comap (pullback.fst B.W.toBase (projectiveSpaceMap ℂ m)) ∧
          Nonempty ((Scheme.Modules.pullback qm).obj Ym.canonicalSheaf ≅
            (Scheme.Modules.pullback pm).obj Xm.canonicalSheaf ⊗ F.sheaf) ∧
          ¬ Nonempty ((Scheme.Modules.pullback qm).obj Ym.canonicalSheaf ≅
            (Scheme.Modules.pullback pm).obj Xm.canonicalSheaf)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.prime_difference :
  ∀ (B : AbelianFourfoldModel),
    ∀ [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme],
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF

#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.canonical_comparison
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.products_of_connected_center

end FourfoldDiagram

section
noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

open ThreefoldDerived in
#require_theorem DKInequality.ThreefoldDerived.supported_hom :
  ∀ (σ : LineSection threefoldSurfaceLine) (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)],
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    Module.finrank ℂ (fiber σ b ⟶ fiber σ b) = 1 ∧
    Module.finrank ℂ (sectionObj σ ⟶ sectionObj σ) = 1 ∧
    Subsingleton (sectionObj σ ⟶ fiber σ b) ∧
    Subsingleton (fiber σ b ⟶ sectionObj σ) ∧
    Subsingleton (fiber σ b ⟶ structureObj σ)

#require_standard_axioms DKInequality.ThreefoldDerived.comparison
end

#require_standard_axioms DKInequality.PaperFourfoldProducts
#require_standard_axioms DKInequality.PaperHigherDimensional
#require_standard_axioms DKInequality.PaperThreefold

section VerifiedSourceObjects
open ProjectiveFourfold ThreefoldDerived
noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexPlane_cartesian :
  ∀ (B : AbelianFourfoldModel),
    IsPullback B.vertexPlane (projectiveSpaceMap ℂ 2) B.rowToBase B.vertexPoint

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexPlane_end :
  ∀ (B : AbelianFourfoldModel),
    letI := schemeGroundFieldLinear B.X.toBase
    Module.finrank ℂ (B.vertexPlaneObject ⟶ B.vertexPlaneObject) = 1

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexPlane_exceptional :
  ∀ (B : AbelianFourfoldModel),
    letI := schemeGroundFieldLinear B.X.toBase
    IsExceptional ℂ B.vertexPlaneObject

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.source_exceptional :
  ∀ (B : AbelianFourfoldModel), HasComplexExceptional B.X

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.no_embedding_of_target_no_exceptional :
  ∀ (B : AbelianFourfoldModel), ¬ HasComplexExceptional B.Y → ¬ HasComplexDerivedEmbedding B.X B.Y

#require_theorem DKInequality.ThreefoldDerived.fiber_self_euler :
  ∀ (σ : LineSection threefoldSurfaceLine)
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    homEuler ℂ (fiber σ b) (fiber σ b) = 0

#require_theorem DKInequality.ThreefoldDerived.fiber_mixed_euler :
  ∀ (σ : LineSection threefoldSurfaceLine)
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    [IsIntegral (threefoldSurface σ)],
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    homEuler ℂ (fiber σ b) (structureObj σ) = 1 ∧
    homEuler ℂ (fiber σ b) (sectionObj σ) = 1

#require_theorem DKInequality.ThreefoldDerived.source_euler :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
    letI := schemeGroundFieldLinear (threefoldExampleSourceToComplex σ)
    homEuler ℂ (fiber σ b) (fiber σ b) = 0 ∧
    homEuler ℂ (sectionObj σ) (sectionObj σ) = 0 ∧
    homEuler ℂ (structureObj σ) (fiber σ b) = 1 ∧
    homEuler ℂ (fiber σ b) (structureObj σ) = 1 ∧
    homEuler ℂ (sectionObj σ) (fiber σ b) = -1 ∧
    homEuler ℂ (fiber σ b) (sectionObj σ) = 1
end VerifiedSourceObjects

section ProjectiveProductObjects
open ProjectiveFourfold

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_exceptional :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    HasComplexExceptional (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_no_embedding :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m)) →
    ¬ HasComplexDerivedEmbedding (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.products_of_target_no_exceptional :
  ∀ (B : AbelianFourfoldModel)
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme],
    (∀ m, ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) →
    PaperFourfoldProducts

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.higher_of_target_no_exceptional :
  ∀ (B : AbelianFourfoldModel)
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme],
    (∀ m, ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))) →
    PaperHigherDimensional

#require_theorem DKInequality.ProjectiveFourfold.ruling_square_zero :
  ∀ {T : Scheme.{0}} [IsIntegral T] (p : T ⟶ Proj (projectiveGrading ℂ 1))
    [Surjective p] (E : FiniteLocallyFreeSheaf T),
    let H := (InvertibleSheaf.toFiniteLocallyFree T).obj
      ((InvertibleSheaf.pullback p).obj (projectiveOOne ℂ 1)).dual
    bundleClass E - 2 • bundleClass (E ⊗ H) + bundleClass (E ⊗ (H ⊗ H)) = 0

#require_theorem DKInequality.ProjectiveFourfold.ruling_normal_even :
  ∀ {T : Scheme.{0}} [IsIntegral T] (p : T ⟶ Proj (projectiveGrading ℂ 1))
    [Surjective p] (D : FiniteLocallyFreeSheaf T),
    let H := (InvertibleSheaf.toFiniteLocallyFree T).obj
      ((InvertibleSheaf.pullback p).obj (projectiveOOne ℂ 1)).dual
    ∃ v : BundleK₀ T, bundleClass (𝟙_ (FiniteLocallyFreeSheaf T)) -
      bundleClass (H ⊗ H) - bundleClass D + bundleClass (D ⊗ (H ⊗ H)) = 2 • v

#require_standard_axioms DKInequality.ProjectiveFourfold.ruling_normal_divisible
#require_standard_axioms DKInequality.projectiveSpaceProductCohomologyIso
#require_standard_axioms DKInequality.projectiveSpaceProductUnitCohomologyIso
end ProjectiveProductObjects

section TargetVertex
open ProjectiveFourfold

#require_theorem DKInequality.ThreefoldDerived.sectionFiniteness :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (_b : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)),
    ThreefoldDerived.SectionFiniteness σ

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexSurface_fiber :
  ∀ B : AbelianFourfoldModel, IsPullback B.vertexSurfaceι (B.ruling ≫ projectiveSpaceMap ℂ 1)
    (B.π ≫ B.imageToBase) B.vertexPoint

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexSurfaceFiberIso_hom_ι :
  ∀ B : AbelianFourfoldModel,
    B.vertexSurfaceFiberIso.hom ≫ B.targetToBase.fiberι B.vertexBasePoint = B.vertexSurfaceι

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexSurface_integral :
  ∀ B : AbelianFourfoldModel, IsIntegral B.vertexSurface

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexSurface_dimension :
  ∀ B : AbelianFourfoldModel, SmoothOfRelativeDimension 2 (B.ruling ≫ projectiveSpaceMap ℂ 1)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexSurfaceProduct_fiber :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    IsPullback (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m)
      (pullback.fst (B.vertexSurfaceι ≫ B.Y.toBase) (projectiveSpaceMap ℂ m) ≫
        B.ruling ≫ projectiveSpaceMap ℂ 1)
      (pullback.fst B.Y.toBase (projectiveSpaceMap ℂ m) ≫ B.targetToBase) B.vertexPoint

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.centerLine_effective :
  ∀ B : AbelianFourfoldModel, B.centerLine.ker.IsEffectiveCartier

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.centerLine_conormal_class :
  ∀ B : AbelianFourfoldModel,
    LineBundleClass.pullback B.centerLine (LineBundleClass.mk B.centerLine_effective.toInvertibleSheaf) =
      LineBundleClass.mk (projectiveOOne ℂ 1) ^ 2

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.surfaceConormal_class :
  ∀ B : AbelianFourfoldModel, LineBundleClass.mk B.surfaceConormal =
    LineBundleClass.mk (rulingLine B.ruling) ^ 2

example (B : AbelianFourfoldModel) : B.flagEulerClass =
    bundleClass (𝟙_ (FiniteLocallyFreeSheaf B.vertexSurface)) -
      bundleClass B.surfaceNormal - bundleClass B.exceptionalNormalFactor +
      bundleClass (B.exceptionalNormalFactor ⊗ B.surfaceNormal) := rfl

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.flagEulerClass_even :
  ∀ B : AbelianFourfoldModel, ∃ v : BundleK₀ B.vertexSurface, B.flagEulerClass = 2 • v

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.flagEuler_divisible :
  ∀ (B : AbelianFourfoldModel) (χ : BundleK₀ B.vertexSurface →+ ℤ),
    (2 : ℤ) ∣ χ B.flagEulerClass

#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.surfaceConormalIso
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.divisorConormalIso
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.surfaceNormalIso
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexSurfaceProduct_even
end TargetVertex

section VertexEuler
open ProjectiveFourfold

#require_theorem DKInequality.bundlePullback_class :
  ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] (E : FiniteLocallyFreeSheaf X),
    bundlePullback f (bundleClass E) = bundleClass ((FiniteLocallyFreeSheaf.pullback f).obj E)

#require_theorem DKInequality.bundleProduct_class :
  ∀ {X : Scheme.{0}} (E A : FiniteLocallyFreeSheaf X),
    bundleProduct X (bundleClass E) (bundleClass A) = bundleClass (E ⊗ A)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.surfaceProduct_krullDim :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    topologicalKrullDim (B.vertexSurfaceProduct m) = ↑(2 + m : ℕ)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.surfaceProductEuler_class :
  ∀ (B : AbelianFourfoldModel) (m : ℕ) (E : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m)),
    letI : (B.vertexSurfaceProduct m).Over (Spec (.of ℂ)) :=
      ⟨B.surfaceProjection m ≫ B.vertexSurfaceι ≫ B.Y.toBase⟩
    B.surfaceProductEuler m (bundleClass E) =
      Scheme.Modules.eulerCharBelow ℂ (B.vertexSurfaceProduct m) E.obj (2 + m + 1)

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertexProduct_chi_even :
  ∀ (B : AbelianFourfoldModel) (m : ℕ) (w : BundleK₀ (B.vertexSurfaceProduct m)),
    (2 : ℤ) ∣ B.surfaceProductEuler m
      (bundleProduct _ w (bundlePullback (B.surfaceProjection m) B.flagEulerClass))
end VertexEuler

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.all_vertex_products :
  ∀ (B : AbelianFourfoldModel) (m : ℕ) (x : fourfoldAbelianBase.toScheme)
    (_hx : x ∈ (vertexIdeal B.f).support) (_hy : x ∈ Set.range (B.productTargetToBase m)),
    ∃ (z : (vertexIdeal B.f).subscheme) (hz : (vertexIdeal B.f).subschemeι z ∈ B.V),
      let C := B.markVertex z hz
      C.vertexBasePoint = x ∧
      Set.range (projectiveSpaceProductMap B.Y.toBase C.vertexSurfaceι m) =
        B.productTargetToBase m ⁻¹' {x} ∧
      SmoothOfRelativeDimension (2 + m) (C.surfaceProductToComplex m) ∧
      IsIntegral (C.vertexSurfaceProduct m) ∧
      ∀ w : BundleK₀ (C.vertexSurfaceProduct m),
        (2 : ℤ) ∣ C.surfaceProductEuler m
          (bundleProduct _ w (bundlePullback (C.surfaceProjection m) C.flagEulerClass))

section SupportedEuler
open DerivedCategory

#require_theorem DKInequality.not_exceptional_of_supported :
  ∀ {X T : Scheme} (i : T ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] [HasDerivedCategory X.Modules]
    (k : Type*) [Field k] [Linear k X.Modules] [CompactSpace X],
    (∀ E F : T.Modules, E.IsFinitePresentation → F.IsFinitePresentation →
      DivisiblePair k 2
        ((singleFunctor X.Modules 0).obj ((Scheme.Modules.pushforward i).obj E))
        ((singleFunctor X.Modules 0).obj ((Scheme.Modules.pushforward i).obj F))) →
    ∀ Q : CoherentDerived X,
      (∀ n x, Nontrivial (((homologyFunctor _ n).obj Q.obj).presheaf.stalk x) →
        x ∈ Set.range i) → ¬ IsExceptional k Q

example (k : Type*) [Field k] (d : ℤ) {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] (A B : C) :
    DivisiblePair k d A B ↔
      ((∀ n : ℤ, FiniteDimensional k (A ⟶ B⟦n⟧)) ∧
        {n : ℤ | ¬ Subsingleton (A ⟶ B⟦n⟧)}.Finite) ∧ d ∣ homEuler k A B := Iff.rfl

#require_standard_axioms DKInequality.not_exceptional_of_even_homology
#require_standard_axioms DKInequality.divisiblePair_of_support

end SupportedEuler

section Nonvertex
open ProjectiveFourfold

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.nonvertex_product_residue_fiber :
  ∀ (B : AbelianFourfoldModel) (m : ℕ) (x : fourfoldAbelianBase.toScheme),
    x ∉ (vertexIdeal B.f).support → x ∈ Set.range (B.productTargetToBase m) →
    let f := B.productTargetToBase m
    IsIntegral (f.fiber x) ∧ (SmoothOfRelativeDimension m (f.fiberToSpecResidueField x) ∨
      SmoothOfRelativeDimension (1 + m) (f.fiberToSpecResidueField x))

#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.nonvertex_closed_fiber
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.pointProductNormalIso
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.curveProductNormalIso
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.curveProductDivisorConormalIso
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.divisorProduct_effective

end Nonvertex

section TargetObstruction
open ProjectiveFourfold

#require_theorem DKInequality.exteriorEuler_zero_of_free :
  ∀ {X : Scheme.{0}} {r : ℕ}, r ≠ 0 → ∀ E : FiniteLocallyFreeSheaf X,
    (E ≅ FiniteLocallyFreeSheaf.free X (Fin r)) → exteriorEuler r E = 0

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.pointProduct_exteriorEuler :
  ∀ (B : AbelianFourfoldModel) (m : ℕ) {K : Type} [Field K]
    (y : Spec (.of K) ⟶ B.Y.scheme) [IsClosedImmersion y],
    exteriorEuler 4 (normalOfFreeConormal (B.pointProductConormalIso m y)) = 0

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.curveProduct_exteriorEuler :
  ∀ (B : AbelianFourfoldModel) (m : ℕ) {K : Type} [Field K]
    (c : Spec (.of K) ⟶ B.I.subscheme) [IsClosedImmersion c],
    exteriorEuler 2 (normalOfFreeConormal (B.curveProductConormalIso m c)) = 0

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_no_embedding_of_self_intersection :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m) →
    B.ProductSelfIntersection m →
    ¬ HasComplexDerivedEmbedding (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))

#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_target_no_exceptional

end TargetObstruction

section ExceptionalCurve

#require_theorem DKInequality.threefoldExceptional_projectiveLine_zpow :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint s) [SmoothOfRelativeDimension 2 s] [IsIntegral S],
    ∃ e : projectiveLine k ≅ threefoldExceptional o,
      e.hom ≫ threefoldExceptionalProjection o =
        TauCeti.SymmetricAlgebra.projToSpec k (Fin 2 → k) ∧
      ∀ a : ℤ, LineBundleClass.eulerDegree k
        (LineBundleClass.pullback e.hom (LineBundleClass.pullback (threefoldExceptionalι o)
          (LineBundleClass.mk (threefoldExceptionalIdealLine o) ^ a))) = a

#require_theorem DKInequality.threefoldExceptional_coefficient_unique :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint s) [SmoothOfRelativeDimension 2 s] [IsIntegral S]
    (D D' : LineBundleClass S) (a a' : ℤ),
    LineBundleClass.pullback (threefoldBaseBlowupMap o) D *
      (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ ^ a =
    LineBundleClass.pullback (threefoldBaseBlowupMap o) D' *
      (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ ^ a' → a = a'

#require_standard_axioms DKInequality.threefoldExceptional_projectiveLine_conormal
#require_standard_axioms DKInequality.threefoldExceptional_pullback_trivial
#require_standard_axioms DKInequality.threefoldExceptionalTwist_projectiveLine

end ExceptionalCurve

#require_theorem DKInequality.threefoldExceptional_self_intersection :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint s) [SmoothOfRelativeDimension 2 s] [IsIntegral S],
    threefoldExceptionalIntersection o (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ = -1

#require_theorem DKInequality.threefoldExceptional_intersection_general :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint s) [SmoothOfRelativeDimension 2 s] [IsIntegral S]
    (D : LineBundleClass S) (a : ℤ),
    threefoldExceptionalIntersection o
      (LineBundleClass.pullback (threefoldBaseBlowupMap o) D *
        (LineBundleClass.mk (threefoldExceptionalIdealLine o))⁻¹ ^ a) = -a

#require_theorem DKInequality.threefoldExceptionalTwist_euler :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {s : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint s) [SmoothOfRelativeDimension 2 s] [IsIntegral S] (m : ℕ),
    letI : (threefoldExceptional o).Over (Spec (.of k)) := ⟨threefoldExceptionalProjection o⟩
    Scheme.Modules.eulerCharBelow k (threefoldExceptional o)
      (threefoldExceptionalTwist o m).obj 2 = (m : ℤ) + 1

#require_standard_axioms DKInequality.threefoldExceptional_intersection_pullback
#require_standard_axioms DKInequality.threefoldExceptionalTwist_degree

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.products_of_self_intersection :
  ∀ (B : AbelianFourfoldModel)
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme],
    (∀ m, ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m)) →
    (∀ m, B.ProductSelfIntersection m) → PaperFourfoldProducts

open ProjectiveFourfold in
#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.higher_of_self_intersection :
  ∀ (B : AbelianFourfoldModel)
    [ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom B.f).subscheme],
    (∀ m, ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m)) →
    (∀ m, B.ProductSelfIntersection m) → PaperHigherDimensional

section ResolutionEuler
noncomputable local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    Linear ℂ X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

#require_theorem DKInequality.smooth_localProjectiveBound :
  ∀ {X : Scheme.{0}} (k : Type) [Field k] [X.Over (Spec (.of k))] [Nonempty X]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] (M : X.Modules),
    LocalProjectiveBound M d

#require_theorem DKInequality.coherent_homFinite :
  ∀ {X : Scheme.{0}} (k : Type) [Field k] [X.Over (Spec (.of k))]
    [HasDerivedCategory X.Modules] [X.IsProjectiveOver k] [Infinite k] [Nonempty X]
    (d : ℕ) (_hd : 0 < d) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
    letI : Linear k X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of k))
    ∀ Q R : CoherentDerived X, HomFinite k Q R

noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

#require_theorem DKInequality.no_exceptional_at_point :
  ∀ {n : ℕ} (Y : SmoothProjectiveComplex n) {T : Scheme.{0}} (i : T ⟶ Y.scheme)
    [IsClosedImmersion i] [IsIntegral T], 0 < n →
    SmoothOfRelativeDimension 0 (i ≫ Y.toBase) →
    ∀ Q : CoherentDerived Y.scheme,
      (∀ l x, Nontrivial (((DerivedCategory.homologyFunctor _ l).obj Q.obj).presheaf.stalk x) →
        x ∈ Set.range i) → ¬ IsExceptional ℂ Q

#require_theorem DKInequality.point_ambientEuler_zero :
  ∀ {n : ℕ} (Y : SmoothProjectiveComplex n) {T : Scheme.{0}} (i : T ⟶ Y.scheme)
    [IsClosedImmersion i] [IsIntegral T], 0 < n →
    SmoothOfRelativeDimension 0 (i ≫ Y.toBase) →
    ∀ E F : T.Modules, E.IsFinitePresentation → F.IsFinitePresentation →
      ambientEuler Y i E F = 0

#require_standard_axioms DKInequality.sheafEuler_disjoint
#require_standard_axioms DKInequality.bundle_sheafEuler
#require_standard_axioms DKInequality.pushforwardEulerIn_of_bundles
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.point_product_zero
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_no_embedding_of_bundle_formula

end ResolutionEuler

#require_theorem DKInequality.threefoldElementaryBundle_determinant :
  ∀ {k : Type u} [Field k] {S : Scheme.{u}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) (L : InvertibleSheaf (threefoldExceptional o))
    (a b : Γ(L.obj, ⊤)) (hab : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    [SmoothOfRelativeDimension 2 p] [IsIntegral S],
    LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant (threefoldBlownUpBase o) 2).obj
      (threefoldElementaryBundle o L a b hab)) =
      LineBundleClass.mk (threefoldExceptionalIdealLine o)

#require_theorem DKInequality.threefoldElementaryBundle_koszulEuler :
  ∀ {k : Type} [Field k] [Infinite k] {S : Scheme.{0}} {p : S ⟶ Spec (.of k)}
    (o : ThreefoldRationalPoint p) [SmoothOfRelativeDimension 2 p] [IsIntegral S]
    (hS : @Scheme.IsProjectiveOver k _ S ⟨p⟩) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    threefoldBlowupBundleEuler o hS (rankTwoKoszulClass
      (threefoldElementaryBundle o (threefoldExceptionalTwist o m) a b hab)) = (m : ℤ)

#require_standard_axioms DKInequality.threefoldElementaryKernel_shortExact
#require_standard_axioms DKInequality.threefoldElementaryBundle_twist_unique
#require_standard_axioms DKInequality.threefoldElementaryKernel_euler_sub
#require_standard_axioms DKInequality.ProjectiveFourfold.center_connected_iff_projection
#require_standard_axioms DKInequality.ProjectiveFourfold.abelian_center_connected_of_puncture

section BundleObstruction
open ProjectiveFourfold AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

#require_theorem DKInequality.bundle_sheafEuler :
  ∀ {n : ℕ} (Y : SmoothProjectiveComplex n) (E : FiniteLocallyFreeSheaf Y.scheme)
    (M : Y.scheme.Modules) [M.IsFinitePresentation],
    sheafEuler Y E.obj M = eulerCharBelow ℂ Y.scheme (E.dual.obj ⊗ M) (n+1)

#require_theorem DKInequality.point_times_projectiveSpace :
  ∀ {d : ℕ} (X : SmoothProjectiveComplex d) (m : ℕ), 0 < d →
    ∀ (y : Spec (.of ℂ) ⟶ X.scheme) [IsClosedImmersion y], y ≫ X.toBase = 𝟙 _ →
    PushforwardEulerIn (projectiveProductVariety X m (projectiveProductGeometry X m))
      (projectiveSpaceProductMap X.toBase y m) {0}

#require_theorem DKInequality.AbelianTop.exists_sixfold_nonzero :
  ∃ M : fourfoldAbelianBase.toScheme.Modules,
    M.IsQuasicoherent ∧ M.IsFiniteType ∧ Nontrivial (Cohomology M 6)

#require_standard_axioms DKInequality.AbelianTop.exists_sixfold_positive_finrank
#require_standard_axioms DKInequality.AbelianTop.Nonvanishing.succ

#require_theorem DKInequality.ProjectiveFourfold.abelian_center_connected :
  ∀ f : SectionMatrix fourfoldHyperplane,
    ConnectedSpace (centerIdeal fourfoldAbelianBase.toOver.hom f).subscheme

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.prime_discrepancy :
  ∀ B : AbelianFourfoldModel,
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_no_embedding_of_bundle_formula :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m) → B.BundleSelfIntersection m →
    ¬ HasComplexDerivedEmbedding
      (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.products_of_bundle_formula :
  ∀ (B : AbelianFourfoldModel),
    (∀ m, ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m)) → (∀ m, B.BundleSelfIntersection m) →
    PaperFourfoldProducts

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.higher_of_bundle_formula :
  ∀ (B : AbelianFourfoldModel),
    (∀ m, ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m)) → (∀ m, B.BundleSelfIntersection m) →
    PaperHigherDimensional

end BundleObstruction

section FiberEuler
open ProjectiveFourfold

#require_theorem DKInequality.cartier_self_intersection :
  ∀ {n d : ℕ} (Y : SmoothProjectiveComplex n) (D : SmoothProjectiveComplex d)
    (i : D.scheme ⟶ Y.scheme) [IsClosedImmersion i],
    0 < n → 0 < d → i ≫ Y.toBase = D.toBase → i.ker.IsEffectiveCartier →
    ∀ (L : FiniteLocallyFreeSheaf D.scheme), (i.conormal.obj ≅ L.obj) →
      ∀ (E F : D.scheme.Modules) [E.IsFinitePresentation] [F.IsFinitePresentation],
        ambientEuler Y i E F = sheafEuler D E F - sheafEuler D (L.obj ⊗ E) F

#require_standard_axioms DKInequality.cartierKernel_isFiniteLocallyFree
#require_standard_axioms DKInequality.CartierRestriction.restrict_shortExact
#require_standard_axioms DKInequality.EulerRestriction.flag
#require_standard_axioms DKInequality.ambientEuler_excision
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.curveProduct_excision_chart

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.vertex_ambientEuler :
  ∀ (B : AbelianFourfoldModel) (m : ℕ)
    (E F : FiniteLocallyFreeSheaf (B.vertexSurfaceProduct m)),
    ambientEuler (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
        (projectiveSpaceProductMap B.Y.toBase B.vertexSurfaceι m) E.obj F.obj =
      B.surfaceProductEuler m (bundleProduct _ (bundleClass (E.dual ⊗ F))
        (bundlePullback (B.surfaceProjection m) B.flagEulerClass))

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.curve_ambientEuler :
  ∀ (B : AbelianFourfoldModel) (m : ℕ)
    (c : Spec (.of ℂ) ⟶ B.I.subscheme) [IsClosedImmersion c],
    c ≫ B.I.subschemeι ≫ B.Z.toBase = 𝟙 _ →
    ∀ E F : FiniteLocallyFreeSheaf (B.curveProduct m c),
      ambientEuler (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
        (B.curveProductι m c) E.obj F.obj = 0

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.productSelfIntersection :
  ∀ (B : AbelianFourfoldModel) (m : ℕ), B.ProductSelfIntersection m

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_no_embedding_of_support :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m) →
    ¬ HasComplexDerivedEmbedding
      (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.products_of_support :
  ∀ (B : AbelianFourfoldModel),
    (∀ m, ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m)) →
    PaperFourfoldProducts

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.higher_of_support :
  ∀ (B : AbelianFourfoldModel),
    (∀ m, ExceptionalFiberSupport (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))
      (B.productTargetToBase m)) →
    PaperHigherDimensional

end FiberEuler

section Counterexamples
open ProjectiveFourfold

#require_standard_axioms DKInequality.of_finite_supported_sheaf
#require_standard_axioms DKInequality.of_finite_supported_object
#require_standard_axioms DKInequality.exceptionalTwist_split
#require_standard_axioms DKInequality.exists_support_multisection
#require_standard_axioms DKInequality.infinite_image_retraction
#require_standard_axioms DKInequality.exists_elliptic_nonsplit_extension
#require_standard_axioms DKInequality.TwistTrace.splitMono_of_tensor
#require_standard_axioms DKInequality.exceptional_elliptic_image_finite
#require_standard_axioms DKInequality.ProjectiveFourfold.AbelianFourfoldModel.product_finite_fiber_euler

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.target_product_no_exceptional :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    ¬ HasComplexExceptional (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.target_product_no_embedding :
  ∀ (B : AbelianFourfoldModel) (m : ℕ),
    ¬ HasComplexDerivedEmbedding
      (projectiveProductVariety B.X m (projectiveProductGeometry B.X m))
      (projectiveProductVariety B.Y m (projectiveProductGeometry B.Y m))

#require_theorem DKInequality.paperFourfoldProducts : DKInequality.PaperFourfoldProducts
#require_theorem DKInequality.paperHigherDimensional : DKInequality.PaperHigherDimensional

#require_theorem DKInequality.ProjectiveFourfold.AbelianFourfoldModel.fourfold_counterexample :
  ∀ B : AbelianFourfoldModel,
    ∃ (q : B.W.scheme ⟶ B.Y.scheme) (F : Scheme.CartierDivisor B.W.scheme)
      (hF : F.IsEffective), q ≫ B.π = B.μ ≫ B.bZ ∧ hF.sectionsIdealSheaf = B.F ∧
      CanonicalDifferenceAlong B.X B.Y B.W B.p q 1 F hF ∧
      HasComplexExceptional B.X ∧ ¬ HasComplexExceptional B.Y ∧
      ¬ HasComplexDerivedEmbedding B.X B.Y

end Counterexamples

section ThreefoldModularChecks

open ThreefoldModular
noncomputable local instance (X : Scheme.{0}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules
noncomputable local instance (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    Linear ℂ X.Modules := schemeGroundFieldLinear (X ↘ Spec (.of ℂ))

#require_theorem DKInequality.ThreefoldModular.obstruction :
  ∀ {c m : ZMod 3} {q w v : ThreefoldModular.Class},
    m = 1 → ThreefoldModular.rank q = 0 →
    euler c m q q = 0 → euler c m w w = 0 →
    euler c m v q + euler c m q v = 2 →
    euler c m w q + euler c m q w = 0 → euler c m w q = -1 → False

#require_theorem DKInequality.ThreefoldModular.no_embedding :
  ∀ {c m : ZMod 3} (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (_ : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (Y : SmoothProjectiveComplex 3), m = 1 →
    ∀ cl : CoherentDerived Y.scheme → ThreefoldModular.Class,
    (∀ U V, euler c m (cl U) (cl V) = (homEuler ℂ U V : ZMod 3)) →
    (∀ U, ThreefoldModular.rank (cl U) ≠ 0 → 3 ≤ Module.finrank ℂ (U ⟶ U⟦(1 : ℤ)⟧)) →
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) Y

#require_standard_axioms DKInequality.ThreefoldModular.paperThreefold_of_target
#require_standard_axioms DKInequality.InfinitesimalTwist.le_self_ext
#require_standard_axioms DKInequality.InfinitesimalTwist.bundle_le_self_ext

#require_standard_axioms DKInequality.InfinitesimalTwist.Lifts.split_pull
#require_standard_axioms DKInequality.InfinitesimalTwist.curve_split

#require_theorem DKInequality.InfinitesimalTwist.DetectedFamily.le_self_ext :
  ∀ {Y : SmoothProjectiveComplex 3} {d : ℕ},
    InfinitesimalTwist.DetectedFamily Y d → ∀ (P : CoherentDerived Y.scheme) (n : ℤ),
    Nontrivial (((DerivedCategory.homologyFunctor _ n).obj P.obj).presheaf.stalk
      (genericPoint Y.scheme)) → d ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧)

#require_theorem DKInequality.InfinitesimalTwist.no_embedding_of_curves :
  ∀ (σ : LineSection threefoldSurfaceLine)
    [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (_ : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
    (Y : SmoothProjectiveComplex 3), InfinitesimalTwist.DetectedFamily Y 3 →
    ∀ (c : ZMod 3) (cl : CoherentDerived Y.scheme → ThreefoldModular.Class),
      (∀ U R, euler c 1 (cl U) (cl R) = (homEuler ℂ U R : ZMod 3)) →
      (∀ U, ThreefoldModular.rank (cl U) ≠ 0 →
        ∃ n, Nontrivial (((DerivedCategory.homologyFunctor _ n).obj U.obj).presheaf.stalk
          (genericPoint Y.scheme))) →
      ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) Y

#require_standard_axioms DKInequality.InfinitesimalTwist.exists_abelian_family
#require_standard_axioms DKInequality.NegativeProduct.vanishing
#require_standard_axioms DKInequality.InfinitesimalTwist.surface_ideal_vanishing
#require_standard_axioms DKInequality.threefoldTarget_isSplitMono_of_pullback
#require_standard_axioms DKInequality.TwistTrace.splitMono_of_tensor_smooth
#require_standard_axioms DKInequality.InfinitesimalTwist.target_independent_family

#require_theorem DKInequality.InfinitesimalTwist.target_self_ext :
  ∀ (σ : LineSection threefoldSurfaceLine), σ ≠ 0 →
    ∀ [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
      (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
      (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
        (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
      let T := threefoldTargetVariety σ o m a b hV hab
      ∀ (P : CoherentDerived T.scheme) (n : ℤ),
        Nontrivial (((DerivedCategory.homologyFunctor _ n).obj P.obj).presheaf.stalk
          (genericPoint T.scheme)) → 3 ≤ Module.finrank ℂ (P ⟶ P⟦(1 : ℤ)⟧)

#require_theorem DKInequality.InfinitesimalTwist.fiber_image_generic_zero :
  ∀ (σ : LineSection threefoldSurfaceLine), σ ≠ 0 →
    ∀ [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
      (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ) (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hV : Scheme.Modules.isFiniteLocallyFree _
        (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
      (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
        (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
      let T := threefoldTargetVariety σ o m a b hV hab
      ∀ (z : ThreefoldRationalPoint (threefoldSurfaceToComplex σ))
        (G : CoherentDerived (threefoldSourceVariety σ).scheme ⥤ CoherentDerived T.scheme)
        [G.Additive] [G.Linear ℂ] [G.CommShift ℤ], G.FullyFaithful → ∀ n : ℤ,
        Subsingleton (((DerivedCategory.homologyFunctor _ n).obj
          (G.obj (ThreefoldDerived.fiber σ z)).obj).presheaf.stalk (genericPoint T.scheme))

#require_standard_axioms DKInequality.BundleExpression.represents_coherent
#require_standard_axioms DKInequality.ThreefoldModular.derived_coordinates
#require_standard_axioms DKInequality.ThreefoldModular.paperThreefold_of_bundle_pairing

#require_theorem DKInequality.ThreefoldModular.no_embedding_of_bundle_pairing :
  ∀ (σ : LineSection threefoldSurfaceLine), σ ≠ 0 →
    ∀ [IsIntegral (threefoldSurface σ)] [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
      (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ), (m : ZMod 3) = 1 →
    ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
      (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
        (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
      let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
      let T := threefoldTargetVariety σ o m a b hV hab
      ∀ (c : ZMod 3) (f : FiniteLocallyFreeSheaf T.scheme → ThreefoldModular.Class),
        (∀ E F, euler c (m : ZMod 3) (f E) (f F) = (sheafEuler T E.obj F.obj : ZMod 3)) →
        (∀ E, ThreefoldModular.rank (f E) = (E.rank (genericPoint T.scheme) : ZMod 3)) →
        ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) T

#require_theorem DKInequality.sheafEuler_bundle_point :
  ∀ {n : ℕ} (Y : SmoothProjectiveComplex n) (E : FiniteLocallyFreeSheaf Y.scheme)
    (i : Spec (.of ℂ) ⟶ Y.scheme), i ≫ Y.toBase = 𝟙 _ →
    sheafEuler Y E.obj ((Scheme.Modules.pushforward i).obj (𝟙_ (Spec (.of ℂ)).Modules)) =
      (E.rank (genericPoint Y.scheme) : ℤ)

#require_theorem DKInequality.exists_point_homEuler_zero :
  ∀ (Y : SmoothProjectiveComplex 3) (Q : CoherentDerived Y.scheme),
    (∀ n : ℤ, Subsingleton (((DerivedCategory.homologyFunctor _ n).obj Q.obj).presheaf.stalk
      (genericPoint Y.scheme))) →
    ∃ i : Spec (.of ℂ) ⟶ Y.scheme, i ≫ Y.toBase = 𝟙 _ ∧
      homEuler ℂ Q.obj ((DerivedCategory.singleFunctor _ 0).obj
        ((Scheme.Modules.pushforward i).obj (𝟙_ (Spec (.of ℂ)).Modules))) = 0


#require_standard_axioms DKInequality.AffineLine.induced_resolution
#require_standard_axioms DKInequality.AffineLine.sheaf_resolution
#require_standard_axioms DKInequality.CoherentLocalization.of_projective_chart
#require_standard_axioms DKInequality.CoherentLocalization.of_surface_open
#require_standard_axioms DKInequality.CoherentLocalization.of_projective_line
#require_standard_axioms DKInequality.ProjectiveGeneration.of_blocks
#require_standard_axioms DKInequality.ProjectiveGeneration.section_sequence
#require_standard_axioms DKInequality.ThreefoldProjChart.extension
#require_standard_axioms DKInequality.threefoldTarget_sheafEuler_pullback
#require_standard_axioms DKInequality.threefoldTarget_twist_one_euler
#require_standard_axioms DKInequality.threefoldTarget_twist_neg_one_euler
#require_standard_axioms DKInequality.threefoldSurface_blownUp_euler
#require_standard_axioms DKInequality.SurfaceEuler.point_unit
#require_standard_axioms DKInequality.SurfaceEuler.pairing_of_noetherLefschetz
#require_standard_axioms DKInequality.SurfaceEuler.pairing_bundle_of_noetherLefschetz
#require_standard_axioms DKInequality.threefoldBlowup_generation
#require_standard_axioms DKInequality.threefoldCrossEuler_mod_three

#require_theorem DKInequality.ProjectiveGeneration.target_expressions :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    let Y := threefoldTargetVariety σ o m a b hV hab
    let L := (InvertibleSheaf.toFiniteLocallyFree Y.scheme).obj (threefoldTargetTwist σ o m a b hV 1)
    ∀ Q : CoherentDerived Y.scheme,
      BundleExpression.represents Y (ProjectiveGeneration.generator
        (threefoldTargetProjection o m a b hV) L) Q.obj

#require_theorem DKInequality.ThreefoldModular.no_embedding_of_base :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    ∀ (c : ZMod 3) (f : FiniteLocallyFreeSheaf (threefoldBlownUpBase o) → ThreefoldModular.Surface),
      σ ≠ 0 → (m : ZMod 3) = 1 →
      BasePairing (threefoldBaseEuler o) (⟨_, hV⟩ : FiniteLocallyFreeSheaf (threefoldBlownUpBase o))
        c (m : ZMod 3) f →
      ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (threefoldTargetVariety σ o m a b hV hab)

#require_theorem DKInequality.SurfaceEuler.intersection_of_noetherLefschetz :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)], σ ≠ 0 →
    Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) →
    ∀ a b : LineBundleClass (threefoldSurface σ),
      3 ∣ Chow.classIntersectionNumber ℂ (SurfaceEuler.surface σ).scheme a b

#require_theorem DKInequality.threefoldCrossEuler :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (_hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    ∀ E F : FiniteLocallyFreeSheaf (threefoldBlownUpBase o),
      letI : IsIntegral (threefoldBlownUpBase o) := threefoldBlownUpBase_integral o
      let V : FiniteLocallyFreeSheaf (threefoldBlownUpBase o) := ⟨_, hV⟩
      let r := (E.rank (genericPoint (threefoldBlownUpBase o)) : ℤ)
      let s := (F.rank (genericPoint (threefoldBlownUpBase o)) : ℤ)
      threefoldBaseEuler o ((E.dual ⊗ F).obj ⊗ V.dual.obj) =
        2 * threefoldBaseEuler o (E.dual ⊗ F).obj + threefoldExceptionalCoefficient o E * s -
          r * threefoldExceptionalCoefficient o F - (m : ℤ) * r * s


#require_standard_axioms DKInequality.threefoldBlowupEuler_mod_three
#require_standard_axioms DKInequality.ThreefoldModular.base_pairing
#require_standard_axioms DKInequality.ThreefoldModular.counterexample_of_lineTest

#require_theorem DKInequality.ThreefoldModular.no_embedding_of_noetherLefschetz :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)]
    (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ)
    (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
    (hV : Scheme.Modules.isFiniteLocallyFree _
      (threefoldElementaryKernel o (threefoldExceptionalTwist o m) a b))
    (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
      (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
    σ ≠ 0 → (m : ZMod 3) = 1 →
    Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) →
    ¬ HasComplexDerivedEmbedding (threefoldSourceVariety σ) (threefoldTargetVariety σ o m a b hV hab)

#require_theorem DKInequality.ThreefoldModular.paperThreefold_of_noetherLefschetz :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)], σ ≠ 0 →
    Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) →
    PaperThreefold

#require_theorem DKInequality.ThreefoldModular.paperThreefold_of_lineTest :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)], σ ≠ 0 →
    (∀ L K : InvertibleSheaf (SurfaceEuler.surface σ).scheme,
      let S := SurfaceEuler.surface σ
      let O := 𝟙_ S.scheme.Modules
      (sheafEuler S L.obj K.obj : ZMod 3) =
        (sheafEuler S O K.obj : ZMod 3) + (sheafEuler S O L.obj : ZMod 3) -
          (sheafEuler S O O : ZMod 3)) →
    PaperThreefold


#require_standard_axioms DKInequality.SurfaceEuler.Ambient.cube_invariant
#require_standard_axioms DKInequality.VeryGeneral.thin_of_polynomial
#require_standard_axioms DKInequality.VeryGeneral.paperThreefold_of_very_general_restriction

#require_theorem DKInequality.SurfaceEuler.intersection_restrictions :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)], σ ≠ 0 →
    ∀ x y : LineBundleClass threefoldAbelianBase.toScheme,
      3 ∣ Chow.classIntersectionNumber ℂ (SurfaceEuler.surface σ).scheme
        (LineBundleClass.pullback (threefoldSurfaceInclusion σ) x)
        (LineBundleClass.pullback (threefoldSurfaceInclusion σ) y)

#require_theorem DKInequality.ThreefoldModular.paperThreefold_of_restriction_mod_cubes :
  ∀ (σ : LineSection threefoldSurfaceLine) [IsIntegral (threefoldSurface σ)]
    [SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)], σ ≠ 0 →
    (∀ z : LineBundleClass (threefoldSurface σ),
      ∃ (x : LineBundleClass threefoldAbelianBase.toScheme) (y : LineBundleClass (threefoldSurface σ)),
        z = y ^ 3 * LineBundleClass.pullback (threefoldSurfaceInclusion σ) x) →
    PaperThreefold

section GeneralSections
noncomputable local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

#require_theorem DKInequality.VeryGeneral.exists_surface :
  ∀ Z : ℕ → Set Γ(threefoldSurfaceLine.obj, ⊤),
    (∀ n, (∃ w, w ∉ Z n) ∧
      ∀ w, w ∉ Z n → ∀ u, {t : ℂ | w + t • u ∈ Z n}.Countable) →
    ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
      SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ n, threefoldSurfaceLine.obj.unitHomEquivTop σ ∉ Z n

end GeneralSections

end ThreefoldModularChecks

section PicardChecks
open ProjectiveFourfold
noncomputable local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

example : BrevikNolletCorollaryTwo ↔
  ∀ (X : SmoothProjectiveComplex 3) (n d : ℕ) (f : X.scheme ⟶ Proj (projectiveGrading ℂ n))
    (H : InvertibleSheaf X.scheme), IsClosedImmersion f → f ≫ projectiveSpaceMap ℂ n = X.toBase →
    LineBundleClass.pullback f (LineBundleClass.mk (projectiveOOne ℂ n)) = LineBundleClass.mk H →
    1 < d →
    (∃ s : Γ((X.canonicalLineBundle.tensorProduct (H.tensorPow d)).obj, ⊤), s ≠ 0) →
    ∀ (N : ℕ) (b : Γ((H.tensorPow d).obj, ⊤) ≃ₗ[ℂ] (Fin N → ℂ)),
      ∃ p : ℕ → MvPolynomial (Fin N) ℂ, (∀ i, p i ≠ 0) ∧
        ∀ σ : LineSection (H.tensorPow d), σ ≠ 0 →
          (∀ i, MvPolynomial.eval (b ((H.tensorPow d).obj.unitHomEquivTop σ)) (p i) ≠ 0) →
          Function.Bijective (LineBundleClass.pullback (sectionZeroIdeal (H.tensorPow d) σ).subschemeι) :=
  Iff.rfl

#require_theorem DKInequality.threefold_noetherLefschetz_hypotheses :
    ∃ f : SurfaceEuler.abelian.scheme ⟶ Proj (projectiveGrading ℂ 26),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceMap ℂ 26 = SurfaceEuler.abelian.toBase ∧
      LineBundleClass.pullback f (LineBundleClass.mk (projectiveOOne ℂ 26)) =
        LineBundleClass.mk threefoldHyperplane ∧
      1 < (3 : ℕ) ∧
      ∃ s : Γ((SurfaceEuler.abelian.canonicalLineBundle.tensorProduct
        (threefoldHyperplane.tensorPow 3)).obj, ⊤), s ≠ 0

#require_theorem DKInequality.threefold_family_of_brevikNollet :
  BrevikNolletCorollaryTwo →
    ∃ (σ : LineSection threefoldSurfaceLine) (_ : σ ≠ 0) (_ : IsIntegral (threefoldSurface σ))
      (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ),
        (m : ZMod 3) = 1 →
        ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
          let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          (∃ q, HasPrimeCanonicalDifference X Y W (threefoldFirstResolutionToSource o a b hab) q 2) ∧
            ¬ HasComplexDerivedEmbedding X Y

#require_theorem DKInequality.paperThreefold_of_brevikNollet :
  BrevikNolletCorollaryTwo → PaperThreefold

#require_theorem DKInequality.threefoldNegativePower_vanishing :
  ∀ n : ℕ, 0 < n → ∀ j : ℕ, j < 3 →
    Subsingleton (Scheme.Modules.Cohomology (threefoldHyperplane.tensorPow n).dual.obj j)

#require_standard_axioms DKInequality.threefoldAbelian_canonical_class
#require_standard_axioms DKInequality.threefoldAbelian_canonical_tensor_exists_section
#require_standard_axioms DKInequality.threefoldHyperplane_veryAmple
#require_standard_axioms DKInequality.threefoldSurface_ideal_power_vanishing
#require_standard_axioms DKInequality.threefoldSurface_thickening_negative_vanishing
#require_standard_axioms DKInequality.threefoldSurface_thickening_restrict_bijective
#require_standard_axioms DKInequality.VeryGeneral.exists_generic_surface
#require_standard_axioms DKInequality.VeryGeneral.exists_surface_with_variations
#require_standard_axioms DKInequality.VeryGeneral.compatible_parameters
#require_standard_axioms DKInequality.PicardLifting.log_coboundary

end PicardChecks

section LiftingChecks
open PicardLifting ThreefoldNegativePowers AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

#require_theorem DKInequality.ThreefoldNegativePowers.onPiece_injective :
  ∀ (σ : LineSection threefoldSurfaceLine) (hσ : σ ≠ 0)
    {T : Type} [Fintype T] (s : T → Γ(threefoldSurfaceLine.obj, ⊤)),
    (∀ w, ∃ c : T → ℂ, ∑ t, c t • s t = w) →
    ∀ (m : ℕ) (z : Cohomology (piece (threefoldSurfaceInclusion σ).ker (m+1)) 2),
      (∀ t, cohomologyMap (onPiece (surfaceCartier σ hσ) m (variation σ hσ (s t))) 2 z = 0) → z = 0

#require_theorem DKInequality.PicardLifting.exists_surface_liftingCover :
  ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
    SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
    Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
    LiftingCover (threefoldSurfaceInclusion σ).ker

example {X : Scheme.{0}} (I : X.IdealSheafData) :
    LiftingCover I ↔
      ∃ (J : Type) (_ : Finite J) (V : J → X.affineOpens), (∀ x : X, ∃ j, x ∈ (V j).val) ∧
        ∀ (K : Type) [Finite K] (U : K → X.Opens), (∀ k, IsAffineOpen (U k)) →
          (⨆ k, U k) = ⊤ → (∀ k, ∃ j, U k ≤ (V j).val) →
          ∀ n : ℕ, 0 < n → ∀ t : Transitions U I n,
            ∃ v : Transitions U I (n+1), ∀ a, v.g a - t.g a ∈ (I^n).sections (meet U a) := Iff.rfl

#require_theorem DKInequality.PicardLifting.CanLift.tower :
  ∀ {X : Scheme.{0}} {J : Type} {U : J → X.Opens} {I : X.IdealSheafData}, CanLift U I →
    ∀ t : Transitions U I 1, ∃ v : ∀ n : ℕ, Transitions U I (n+1), v 0 = t ∧
      ∀ n a, (v (n+1)).g a - (v n).g a ∈ (I^(n+1)).sections (meet U a)

#require_theorem DKInequality.threefoldSurface_thickening_twist_bijective :
  ∀ (σ : LineSection threefoldSurfaceLine), σ ≠ 0 → ∀ (n m : ℕ), m < 3*n →
    Function.Bijective (pullbackGlobal ((threefoldSurfaceInclusion σ).ker ^ n).subschemeι
      (M := (threefoldHyperplane.tensorPow m).obj))

#require_standard_axioms DKInequality.threefoldSurface_thickening_lift_minors
#require_standard_axioms DKInequality.threefoldSurface_extend_of_minors
#require_standard_axioms DKInequality.PicardAlgebraization.factorial_of_dim_le_three
#require_standard_axioms DKInequality.PicardLifting.Transitions.lift_of_boundary
#require_standard_axioms DKInequality.PicardLifting.boundary_of_tests
#require_standard_axioms DKInequality.PicardLifting.primitive_of_detected
#require_standard_axioms DKInequality.ThreefoldNegativePowers.multiply_injective

end LiftingChecks

section CounterexampleChecks
open DKInequality.ProjectiveFourfold

#require_theorem DKInequality.threefoldSurface_exists_formal_lifts :
  ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
    SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
    Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
    ∀ (n : ℕ) (hn : 0 < n), Function.Surjective
      (LineBundleClass.pullback (threefoldIntoThickening σ n hn))

#require_theorem DKInequality.threefoldSurface_exists_picard_surjective :
  ∃ σ : LineSection threefoldSurfaceLine, σ ≠ 0 ∧ IsIntegral (threefoldSurface σ) ∧
    SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ) ∧
    Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
    Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ))

#require_standard_axioms DKInequality.PicardAlgebraization.uniform_layer_bound
#require_standard_axioms DKInequality.PicardAlgebraization.layer_iso
#require_standard_axioms DKInequality.PicardAlgebraization.uniform_codimension
#require_standard_axioms DKInequality.threefoldSurface_algebraize_lift
#require_standard_axioms DKInequality.threefoldSurface_generates_eventually
#require_standard_axioms DKInequality.threefoldSurface_algebraize_of_codimension
#require_standard_axioms DKInequality.threefoldSurface_picard_of_formal_lifts

#require_theorem DKInequality.threefold_family :
    ∃ (σ : LineSection threefoldSurfaceLine) (_ : σ ≠ 0) (_ : IsIntegral (threefoldSurface σ))
      (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ),
        (m : ZMod 3) = 1 →
        ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
          let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          (∃ q, HasPrimeCanonicalDifference X Y W (threefoldFirstResolutionToSource o a b hab) q 2) ∧
            ¬ HasComplexDerivedEmbedding X Y

#require_theorem DKInequality.paperThreefold : PaperThreefold

#require_theorem DKInequality.dk_counterexamples :
  ∀ n : ℕ, 3 ≤ n →
    ∃ (X Y W : SmoothProjectiveComplex n) (p : W.scheme ⟶ X.scheme) (q : W.scheme ⟶ Y.scheme),
      HasPrimeCanonicalDifference X Y W p q (if n = 3 then 2 else 1) ∧
      ¬ HasComplexDerivedEmbedding X Y

end CounterexampleChecks

section AvoidingChecks
open DKInequality.ProjectiveFourfold
noncomputable local instance : threefoldAbelianBase.toScheme.Over (Spec (.of ℂ)) :=
  abelianVarietyOver threefoldAbelianBase

#require_theorem DKInequality.threefold_family_avoiding :
  ∀ {N : ℕ}
    (c : Γ(threefoldSurfaceLine.obj, ⊤) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : ℕ → MvPolynomial (Fin N) ℂ) (_ : ∀ i, P i ≠ 0),
    ∃ (σ : LineSection threefoldSurfaceLine) (_ : σ ≠ 0) (_ : IsIntegral (threefoldSurface σ))
      (_ : SmoothOfRelativeDimension 2 (threefoldSurfaceToComplex σ)),
      (∀ i, MvPolynomial.eval (c (threefoldSurfaceLine.obj.unitHomEquivTop σ)) (P i) ≠ 0) ∧
      Function.Surjective (LineBundleClass.pullback (threefoldSurfaceInclusion σ)) ∧
      Nonempty (ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) ∧
      ∀ (o : ThreefoldRationalPoint (threefoldSurfaceToComplex σ)) (m : ℕ),
        (m : ZMod 3) = 1 →
        (∃ a b : Γ((threefoldExceptionalTwist o m).obj, ⊤),
          (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤) ∧
        ∀ (a b : Γ((threefoldExceptionalTwist o m).obj, ⊤))
          (hab : (threefoldExceptionalTwist o m).obj.nonvanishingLocus a ⊔
            (threefoldExceptionalTwist o m).obj.nonvanishingLocus b = ⊤),
          let hV := threefoldElementaryKernel_isFiniteLocallyFree_of_noCommonZero o _ a b hab
          let X := threefoldSourceVariety σ
          let Y := threefoldTargetVariety σ o m a b hV hab
          let W := threefoldResolutionVariety σ o m a b hab
          let p := threefoldFirstResolutionToSource o a b hab
          let u := threefoldFirstResolutionToIntermediate o a b hab
          let K := threefoldCenterIdeal o a b hab
          let J := threefoldTargetCenterIdeal o m a b hV
          ∃ (q : W.scheme ⟶ Y.scheme) (d : W.scheme ≅ J.blowup)
            (F : Scheme.CartierDivisor W.scheme) (hF : F.IsEffective),
            d.hom ≫ J.blowupToBase = q ∧ hF.sectionsIdealSheaf = K.comap u ∧
            CanonicalDifferenceAlong X Y W p q 2 F hF ∧ ¬ HasComplexDerivedEmbedding X Y

end AvoidingChecks
